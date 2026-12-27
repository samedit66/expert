defmodule Engine.Completion do
  import Forge.Logging

  alias Engine.CodeMod.Format.Cache
  alias Engine.Module.Loader
  alias Engine.Modules
  alias Forge.Ast
  alias Forge.Ast.Analysis
  alias Forge.Completion.Candidate
  alias Forge.Document.Position
  alias Forge.Project

  def callables(%Project{} = project, path, callables) do
    locals_without_parens = locals_without_parens(project, path)

    for {name, arity, signature} <- callables do
      parens? = not local_without_parens?(String.to_atom(name), arity, locals_without_parens)
      {argument_names(signature, arity, locals_without_parens), parens?}
    end
  end

  def print_atoms(names), do: Enum.map(names, &(&1 |> String.to_atom() |> inspect()))

  defp argument_names(signature, arity, locals_without_parens) when is_binary(signature) do
    with {:ok, quoted, _comments} <- Ast.from(signature),
         {:ok, arguments} <- call_arguments(quoted) do
      arguments
      |> for_arity(arity)
      |> Enum.map(&Sourceror.to_string(&1, locals_without_parens: locals_without_parens))
    else
      _error -> nil
    end
  end

  defp argument_names(nil, _arity, _locals_without_parens), do: nil

  # A callback's signature is its spec: `name(arg :: type, type) :: return when ...`
  defp call_arguments({:when, _, [call, _guards]}), do: call_arguments(call)

  defp call_arguments({:"::", _, [{_name, _, arguments}, _return]}) when is_list(arguments) do
    {:ok,
     arguments
     |> Enum.with_index(1)
     |> Enum.map(fn
       {{:"::", _, [name, _type]}, _index} -> name
       {{name, _, context} = variable, _index} when is_atom(name) and is_atom(context) -> variable
       {{type, _, []}, _index} when is_atom(type) -> {type, [], nil}
       {_type, index} -> {:"arg#{index}", [], nil}
     end)}
  end

  defp call_arguments({_name, _, arguments}) when is_list(arguments), do: {:ok, arguments}
  defp call_arguments(_quoted), do: :error

  # Elixir fills in defaults from the left, so a lower arity keeps the first
  # defaults and leaves out the rest.
  defp for_arity(arguments, arity) do
    defaults_kept = arity - Enum.count(arguments, &(not match?({:\\, _, _}, &1)))

    {arguments, _kept} =
      Enum.flat_map_reduce(arguments, defaults_kept, fn
        {:\\, _, [argument, _default]}, kept when kept > 0 -> {[argument], kept - 1}
        {:\\, _, _}, kept -> {[], kept}
        argument, kept -> {[argument], kept}
      end)

    arguments
  end

  defp locals_without_parens(%Project{} = project, path) do
    fetch_result =
      timed_log("formatter for file", fn ->
        Cache.fetch_formatter(project, path)
      end)

    case fetch_result do
      {:ok, _formatter, opts} ->
        Keyword.fetch!(opts, :locals_without_parens)

      :error ->
        []
    end
  end

  defp local_without_parens?(fun, arity, locals_without_parens) do
    arity > 0 and
      Enum.any?(locals_without_parens, fn
        {^fun, :*} -> true
        {^fun, ^arity} -> true
        _ -> false
      end)
  end

  def struct_fields(%Analysis{} = analysis, %Position{} = position) do
    container_struct_module =
      analysis
      |> Forge.Ast.cursor_path(position)
      |> container_struct_module()

    with {:ok, struct_module} <-
           Engine.Analyzer.expand_alias(container_struct_module, analysis, position),
         true <- Loader.ensure_loaded?(struct_module),
         true <- function_exported?(struct_module, :__struct__, 0) do
      struct_module
      |> struct()
      |> Map.from_struct()
      |> Map.keys()
      |> Enum.map(&Candidate.StructField.new(&1, struct_module))
    else
      _ -> []
    end
  end

  def struct_fields(module) when is_binary(module) do
    with {:ok, module} <- Modules.from_string(module),
         true <- Loader.ensure_loaded?(module),
         true <- function_exported?(module, :__struct__, 0) do
      types = field_types(module)

      for {field, _default} <- Map.from_struct(module.__struct__()) do
        %Candidate.StructField{
          name: Atom.to_string(field),
          origin: inspect(module),
          call?: true,
          type_spec: types[field]
        }
      end
    else
      _ -> []
    end
  end

  # The fields' types are those of the module's `t` type, when it is a struct.
  defp field_types(module) do
    with {:ok, types} <- Code.Typespec.fetch_types(module),
         {:type, {:t, _body, []} = type} <- Enum.find(types, &match?({:type, {:t, _, []}}, &1)),
         {:"::", _, [_name, {:%, _, [_module, {:%{}, _, fields}]}]} <-
           Code.Typespec.type_to_quoted(type) do
      for {field, type} <- fields, is_atom(field), into: %{}, do: {field, Macro.to_string(type)}
    else
      _ -> %{}
    end
  end

  @doc """
  Returns the kind and the summary of each compiled module, `nil` for a name that isn't one.
  """
  def module_details(names) do
    for name <- names do
      module = Module.concat([name])

      if Loader.ensure_loaded?(module),
        do: %{kind: module_kind(module), summary: module |> docs_chunk() |> elem(0)}
    end
  end

  defp module_kind(module) do
    cond do
      function_exported?(module, :__protocol__, 1) -> :protocol
      function_exported?(module, :__struct__, 0) -> :struct
      function_exported?(module, :behaviour_info, 1) -> :behaviour
      true -> :module
    end
  end

  @doc """
  Returns the public functions and macros of compiled modules whose names start with a hint.
  """
  def exports(requests) do
    for {name, hint} <- requests,
        {:ok, module} <- [Modules.from_string(name)],
        Loader.ensure_loaded?(module),
        {_summary, docs} = docs_chunk(module),
        {kind, function, arity} <- module_exports(module),
        String.starts_with?(function, hint) do
      docs
      |> Map.get({function, arity}, %{signature: nil, summary: nil, deprecated: nil})
      |> Map.merge(%{module: inspect(module), kind: kind, name: function, arity: arity})
    end
  end

  defp module_exports(module) do
    case Modules.exports(module) do
      {:ok, %{functions: functions, macros: macros}} ->
        for({name, arity} <- functions, do: {:function, name, arity}) ++
          for({name, arity} <- macros, do: {:macro, name, arity})

      :error ->
        for {name, arity} <- module.module_info(:exports),
            do: {:function, Atom.to_string(name), arity}
    end
  end

  def behaviours(name) do
    with {:ok, module} <- Modules.from_string(name),
         true <- Loader.ensure_loaded?(module) do
      for {:behaviour, behaviours} <- module.module_info(:attributes),
          behaviour <- behaviours,
          do: inspect(behaviour)
    else
      _ -> []
    end
  end

  defp docs_chunk(module) do
    with {_module, beam, _path} <- :code.get_object_code(module),
         {:ok, {:docs_v1, _, _, _, module_doc, _, entries}} <- Modules.fetch_docs(beam) do
      {summary(module_doc), function_docs(entries)}
    else
      _ -> {nil, %{}}
    end
  end

  defp function_docs(entries) do
    for {{kind, name, arity}, _anno, signature, doc, metadata} <- entries,
        kind in [:function, :macro],
        defaults = Map.get(metadata, :defaults, 0),
        callable_arity <- (arity - defaults)..arity//1,
        into: %{} do
      {{Atom.to_string(name), callable_arity},
       %{
         signature: List.first(signature),
         summary: summary(doc),
         deprecated: metadata[:deprecated]
       }}
    end
  end

  defp summary(%{"en" => doc}), do: doc |> String.split("\n\n", parts: 2) |> hd() |> String.trim()
  defp summary(_doc), do: nil

  defp container_struct_module(cursor_path) do
    Enum.find_value(cursor_path, fn
      # current module struct: `%__MODULE__{|}`
      {:%, _, [{:__MODULE__, _, _} | _]} -> [:__MODULE__]
      # struct leading by current module: `%__MODULE__.Struct{|}`
      {:%, _, [{:__aliases__, _, [{:__MODULE__, _, _} | tail]} | _]} -> [:__MODULE__ | tail]
      # Struct leading by alias or just a aliased Struct: `%Struct{|}`, `%Project.Struct{|}`
      {:%, _, [{:__aliases__, _, aliases} | _]} -> aliases
      _ -> nil
    end)
  end
end
