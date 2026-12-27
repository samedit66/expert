defmodule Engine.CompletionTest do
  use ExUnit.Case, async: true
  use Patch

  import Forge.Test.CodeSigil
  import Forge.Test.CursorSupport
  import Forge.Test.Fixtures
  import Forge.Test.Quiet

  alias Engine.CodeMod.Format.Cache
  alias Engine.Completion
  alias Forge.Ast
  alias Forge.Completion.Candidate
  alias Forge.Document
  alias Forge.Project

  describe "struct_fields/2" do
    test "returns the field completion for current module" do
      source = ~q<
        defmodule Project.Issue do
          defstruct [:message]
          @type t :: %__MODULE__{|}
        end
      >

      [message] = struct_fields(source)
      assert message.name == :message
    end

    test "returns the field completions for aliased module" do
      source = ~q<
        defmodule Project.Issue do
          alias Project.Issue
          defstruct [:message]
          @type t :: %Issue{|}
        end
      >

      [message] = struct_fields(source)
      assert message.name == :message
    end

    test "returns [] when cursor is not in a struct" do
      source = ~q<
        defmodule Project.Issue do
          alias Project.Issue
          defstruct [:message]
          @type t :: %Issue{}|
        end
      >

      assert struct_fields(source) == []
    end

    test "returns the field completions when cursor is in the current module child's arguments" do
      source = ~q<
        defmodule Project do
          defmodule Issue do
            @type t :: %Issue{}
            defstruct [:message]
          end

          def message(%__MODULE__.Issue{|} = issue) do
            issue.message
          end
        end
      >

      [message] = struct_fields(source)
      assert message.name == :message
    end

    test "returns the field completion when cursor is in an alias child's arguments" do
      source = ~q<
        defmodule Project do
          defmodule Issue do
            defstruct [:message]
          end
        end

        defmodule MyModule do
          alias Project

          def message(%Project.Issue{|} = issue) do
            issue.message
          end
        end
      >

      [message] = struct_fields(source)
      assert message.name == :message
    end
  end

  describe "callables/3" do
    setup do
      patch(Cache, :fetch_formatter, fn _project, _path ->
        {:ok, nil, [locals_without_parens: [field: 2]]}
      end)

      project = project()
      path = Path.join([Project.root_path(project), "lib", "macros.ex"])

      {:ok, project: project, path: path}
    end

    test "names the arguments of a signature", %{project: project, path: path} do
      callable = {"value", 2, ~S"value(name, opts \\ [])"}

      assert Completion.callables(project, path, [callable]) == [{["name", "opts"], true}]
    end

    test "names no arguments without a signature", %{project: project, path: path} do
      callable = {"value", 2, nil}

      assert Completion.callables(project, path, [callable]) == [{nil, true}]
    end

    test "names the arguments of a lower arity without the trailing defaults", %{
      project: project,
      path: path
    } do
      callable = {"value", 2, ~S"value(name, opts \\ [], timeout \\ 5000)"}

      assert Completion.callables(project, path, [callable]) == [{["name", "opts"], true}]
    end

    test "names the arguments of a callback by its spec", %{project: project, path: path} do
      spec = "handle_info(msg :: :timeout | term(), state :: term()) :: {:noreply, term()}"

      assert Completion.callables(project, path, [{"handle_info", 2, spec}]) ==
               [{["msg", "state"], true}]
    end

    test "names an unnamed argument of a callback by its type", %{project: project, path: path} do
      spec = "handle_call(request :: term(), from(), [atom()]) :: {:reply, term(), term()}"

      assert Completion.callables(project, path, [{"handle_call", 3, spec}]) ==
               [{["request", "from", "arg3"], true}]
    end

    test "takes no parentheses for a local that the formatter writes without them", %{
      project: project,
      path: path
    } do
      callable = {"field", 2, "field(name, type)"}

      assert Completion.callables(project, path, [callable]) == [{["name", "type"], false}]
    end
  end

  describe "exports/1" do
    test "returns the functions and macros of the hint for each arity" do
      exports = Completion.exports([{"Elixir.Keyword", "pop"}, {"Elixir.Kernel", "defp"}])

      assert [
               %{module: "Kernel", kind: :macro, name: "defp", arity: 1},
               %{module: "Kernel", kind: :macro, name: "defp", arity: 2}
             ] = exports |> Enum.filter(&(&1.name == "defp")) |> Enum.sort_by(& &1.arity)

      assert [%{arity: 2} = pop, %{arity: 3}] =
               exports |> Enum.filter(&(&1.name == "pop")) |> Enum.sort_by(& &1.arity)

      assert pop.signature == ~S"pop(keywords, key, default \\ nil)"
      assert pop.summary =~ "Returns"
    end

    test "returns the functions of an Erlang module" do
      assert [%{module: ":lists", kind: :function, name: "keyfind", arity: 3}] =
               Completion.exports([{"lists", "keyfind"}])
    end

    test "returns nothing for a module that does not exist" do
      assert Completion.exports([{"Elixir.Engine.CompletionTest.Missing", ""}]) == []
    end
  end

  describe "module_details/1" do
    test "returns the kind and summary of each module" do
      assert [
               %{kind: :protocol},
               %{kind: :struct},
               %{kind: :behaviour},
               %{kind: :module, summary: "Functions for working with collections" <> _},
               nil
             ] =
               Completion.module_details([
                 "Enumerable",
                 "MapSet",
                 "GenServer",
                 "Enum",
                 "Engine.CompletionTest.Missing"
               ])
    end
  end

  describe "behaviours/1" do
    test "returns the behaviours that a compiled module records" do
      assert Completion.behaviours("Elixir.Logger.App") == ["Application"]
    end
  end

  describe "struct_fields/1" do
    @tag :tmp_dir
    test "returns the fields of a compiled struct with the types of its t type", %{
      tmp_dir: tmp_dir
    } do
      # the types are read from the debug info of a beam on the code path
      options = Code.compiler_options()
      Code.compiler_options(debug_info: true)
      on_exit(fn -> Code.compiler_options(options) end)

      [{module, beam}] =
        quiet(:stderr, fn ->
          Code.compile_string(~q<
            defmodule Project.Ticket do
              defstruct [:title, :assignee]
              @type t :: %__MODULE__{title: String.t(), assignee: Project.User.t() | nil}
            end
          >)
        end)

      File.write!(Path.join(tmp_dir, "#{module}.beam"), beam)
      true = Code.append_path(tmp_dir)
      on_exit(fn -> Code.delete_path(tmp_dir) end)

      assert Enum.sort_by(Completion.struct_fields("Elixir.Project.Ticket"), & &1.name) == [
               %Candidate.StructField{
                 name: "assignee",
                 origin: "Project.Ticket",
                 call?: true,
                 type_spec: "Project.User.t() | nil"
               },
               %Candidate.StructField{
                 name: "title",
                 origin: "Project.Ticket",
                 call?: true,
                 type_spec: "String.t()"
               }
             ]
    end

    test "returns no fields for a module without a struct" do
      assert Completion.struct_fields("Elixir.Enum") == []
    end
  end

  test "prints atoms by their names" do
    assert Completion.print_atoms(["asc", "/", "a b", "Elixir.String"]) ==
             [":asc", ":/", ~S(:"a b"), "String"]
  end

  defp struct_fields(source) do
    {position, document} = pop_cursor(source, as: :document)
    text = Document.to_string(document)

    quiet(:stderr, fn ->
      Code.compile_string(text)
    end)

    analysis =
      document
      |> Ast.analyze()
      |> Ast.reanalyze_to(position)

    Completion.struct_fields(analysis, position)
  end
end
