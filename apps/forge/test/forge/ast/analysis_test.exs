defmodule Forge.Ast.AnalysisTest do
  use ExUnit.Case, async: true

  import Forge.Test.CursorSupport

  alias Forge.Ast.Analysis

  defmodule Setup do
    defmacro helpers do
      quote do
        import Enum, only: [map: 2]

        alias Forge.Ast.AnalysisTest.Target.Layouts
      end
    end
  end

  defmodule EnumUse do
    defmacro __using__(_opts) do
      quote do
        import Enum, only: [map: 2]
      end
    end
  end

  defmodule Drops do
    defmacro options(_options), do: :ok

    defmacro keywords(options) do
      if Keyword.keyword?(options), do: :ok, else: raise(ArgumentError, "expected keywords")
    end

    defmacro block(_options, do: _block), do: :ok
  end

  describe "cursor_env/2" do
    test "reads the imports and aliases that a macro adds" do
      env =
        cursor_env("""
        defmodule Example do
          require #{inspect(Setup)}
          #{inspect(Setup)}.helpers()
          map([], & &1)|
        end
        """)

      assert {Enum, "map", 2} in env.imports
      assert env.aliases[[:Layouts]] == Forge.Ast.AnalysisTest.Target.Layouts
    end

    test "applies an import that follows a macro" do
      env =
        cursor_env("""
        defmodule Example do
          use #{inspect(EnumUse)}
          import Enum, only: [filter: 2]
          |
        end
        """)

      assert {Enum, "filter", 2} in env.imports
      refute {Enum, "map", 2} in env.imports
    end

    test "reads the parameters and the variables bound before the cursor" do
      env =
        cursor_env("""
        defmodule Example do
          def run(first, %{key: second}) do
            if third = first do
              |
              fourth = third
            end
          end
        end
        """)

      assert env.variables == ["first", "second", "third"]
    end

    test "leaves out the variables of the clauses and blocks before the cursor" do
      env =
        cursor_env("""
        defmodule Example do
          def run(first) do
            if first do
              second = 1
            end

            case first do
              {:ok, third} -> third
              fourth -> |
            end
          end
        end
        """)

      assert env.variables == ["first", "fourth"]
    end

    test "reads the function around the cursor and the definitions before it" do
      env =
        cursor_env("""
        defmodule Example do
          defmacro build(name), do: name
          defp hidden(first, second), do: {first, second}

          def run(first) do
            |
          end

          def later, do: :ok
        end
        """)

      assert env.function == {"run", 1}

      assert Enum.sort(env.definitions) == [
               {:function, "hidden", 2},
               {:function, "run", 1},
               {:macro, "build", 1}
             ]
    end

    test "reads no function in the body of a module" do
      env =
        cursor_env("""
        defmodule Example do
          def run(first), do: first
          |
        end
        """)

      assert env.function == nil
    end

    test "reads the variables around a macro that drops its block" do
      env =
        cursor_env("""
        defmodule Example do
          require #{inspect(Drops)}

          def run(first) do
            #{inspect(Drops)}.block first do
              |
            end
          end
        end
        """)

      assert env.variables == ["first"]
    end

    test "reads only the code before the cursor" do
      env =
        cursor_env("""
        defmodule Example do
          |
          use #{inspect(EnumUse)}
        end
        """)

      refute {Enum, "map", 2} in env.imports
    end

    test "reads only the enclosing function" do
      env =
        cursor_env("""
        defmodule Example do
          def foo do
            use #{inspect(EnumUse)}
          end

          def bar do
            |
          end
        end
        """)

      refute {Enum, "map", 2} in env.imports
    end

    test "reads the environment at a macro that drops the cursor" do
      env =
        cursor_env("""
        defmodule Example do
          require #{inspect(Setup)}
          require #{inspect(Drops)}
          alias #{inspect(Drops)}
          #{inspect(Setup)}.helpers()

          def run do
            Drops.options(name: [nested: |])
          end
        end
        """)

      assert {Enum, "map", 2} in env.imports
      assert env.aliases[[:Drops]] == Drops
    end

    test "reads the environment at a macro that raises on the cursor" do
      env =
        cursor_env("""
        defmodule Example do
          require #{inspect(Setup)}
          require #{inspect(Drops)}
          #{inspect(Setup)}.helpers()

          def run do
            #{inspect(Drops)}.keywords(|)
          end
        end
        """)

      assert {Enum, "map", 2} in env.imports
    end

    test "reads the environment at a macro that drops the block of the cursor" do
      env =
        cursor_env("""
        defmodule Example do
          require #{inspect(Drops)}

          def run do
            import Enum, only: [map: 2]

            #{inspect(Drops)}.block [] do
              import Enum, only: [filter: 2]
              filter(|)
            end
          end
        end
        """)

      assert {Enum, "map", 2} in env.imports
    end

    test "reads a document with syntax errors" do
      env =
        cursor_env("""
        defmodule Example do
          use #{inspect(EnumUse)}
          map([], |
        end
        """)

      assert {Enum, "map", 2} in env.imports
    end
  end

  defp cursor_env(source) do
    {position, document} = pop_cursor(source, as: :document)
    Analysis.cursor_env(document, position)
  end
end
