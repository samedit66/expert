defmodule Expert.CodeIntelligence.Completion.Candidates do
  alias Expert.EngineApi
  alias Expert.Search.Store
  alias Expert.Search.Subject
  alias Forge.Ast
  alias Forge.Ast.Env
  alias Forge.CodeIntelligence.Docs
  alias Forge.Completion.Candidate
  alias Forge.Formats
  alias Forge.Search.Indexer.Entry

  defstruct [:env, :cursor_env]

  @empty_cursor_env %{
    module: nil,
    function: nil,
    aliases: %{},
    imports: [],
    variables: [],
    definitions: []
  }

  @definition_head ~r/(^|\s)(def|defmacro)\s+([_\p{Ll}][\p{L}\p{N}_]*[?!]?)?$/u
  @typespec_contexts [:spec, :type, :callback, :macrocallback]
  @bitstring_options ~w(big binary bits bitstring bytes float integer little native signed size unit unsigned utf8 utf16 utf32)
  @builtin_types [
    any: [],
    arity: [],
    as_boolean: ["t"],
    atom: [],
    binary: [],
    bitstring: [],
    boolean: [],
    byte: [],
    char: [],
    charlist: [],
    dynamic: [],
    float: [],
    fun: [],
    function: [],
    identifier: [],
    integer: [],
    iodata: [],
    iolist: [],
    keyword: [],
    keyword: ["t"],
    list: [],
    list: ["t"],
    map: [],
    maybe_improper_list: [],
    maybe_improper_list: ["type1", "type2"],
    mfa: [],
    module: [],
    neg_integer: [],
    no_return: [],
    node: [],
    non_neg_integer: [],
    nonempty_binary: [],
    nonempty_bitstring: [],
    nonempty_charlist: [],
    nonempty_improper_list: ["type1", "type2"],
    nonempty_list: [],
    nonempty_list: ["t"],
    nonempty_maybe_improper_list: [],
    nonempty_maybe_improper_list: ["type1", "type2"],
    none: [],
    number: [],
    pid: [],
    port: [],
    pos_integer: [],
    reference: [],
    struct: [],
    term: [],
    timeout: [],
    tuple: []
  ]

  @spec for_env(Env.t()) :: [struct()]
  def for_env(%Env{} = env) do
    cursor_env =
      EngineApi.cursor_env(env.project, env.document, env.position) || @empty_cursor_env

    context = %__MODULE__{env: env, cursor_env: cursor_env}
    cursor_context = Code.Fragment.cursor_context(env.prefix)

    cond do
      Env.in_context?(env, :struct_reference) ->
        expand(cursor_context, context)

      Env.in_context?(env, :bitstring) ->
        bitstring_options(context, cursor_context)

      Regex.match?(@definition_head, env.prefix) ->
        hint =
          case Regex.run(@definition_head, env.prefix) do
            [_match, _space, _define, hint] -> hint
            _no_hint -> ""
          end

        callbacks(context, hint)

      Enum.any?(@typespec_contexts, &Env.in_context?(env, &1)) ->
        typespecs(context, cursor_context)

      true ->
        expand(cursor_context, context)
    end
  end

  defp expand({:alias, typed}, context), do: modules(context, List.to_string(typed))

  defp expand({:alias, {:local_or_var, ~c"__MODULE__"}, typed}, context),
    do: modules(context, "__MODULE__." <> List.to_string(typed))

  defp expand({:unquoted_atom, typed}, context),
    do: erlang_modules(context, List.to_string(typed))

  defp expand({:module_attribute, hint}, context), do: attributes(context, List.to_string(hint))

  defp expand({:struct, typed}, context) when is_list(typed),
    do: modules(context, List.to_string(typed))

  defp expand({:struct, {:alias, {:local_or_var, ~c"__MODULE__"}, typed}}, context),
    do: modules(context, "__MODULE__." <> List.to_string(typed))

  defp expand({:struct, {:local_or_var, typed}}, context),
    do: local_callables(context, List.to_string(typed), [])

  defp expand({:struct, {:dot, path, hint}}, context) do
    case module(path, context) do
      {:ok, module} -> modules(context, module <> "." <> List.to_string(hint))
      :error -> []
    end
  end

  defp expand({:dot, {:var, variable}, hint}, context),
    do: fields(context, List.to_atom(variable), List.to_string(hint))

  defp expand({:dot, path, hint}, context) do
    hint = List.to_string(hint)

    case module(path, context) do
      {:ok, ":" <> _ = module} ->
        callables(context, [{module, hint, []}])

      {:ok, module} when hint == "" ->
        modules(context, module <> ".") ++ callables(context, [{module, hint, []}])

      {:ok, module} ->
        callables(context, [{module, hint, []}])

      :error ->
        []
    end
  end

  defp expand({:dot_arity, path, hint}, context) do
    case module(path, context) do
      {:ok, module} -> callables(context, [{module, List.to_string(hint), exact: true}])
      :error -> []
    end
  end

  defp expand({:local_or_var, hint}, context) do
    hint = List.to_string(hint)

    cond do
      # `%__|` completes to `%__MODULE__{}`
      Env.in_context?(context.env, :struct_reference) ->
        local_callables(context, hint, [])

      context.cursor_env.function ->
        variables(context, hint) ++ local_callables(context, hint, [])

      true ->
        variables(context, hint) ++ local_callables(context, hint, []) ++ callbacks(context, hint)
    end
  end

  # `:capture_arg` is missing from the `cursor_context` spec, so Dialyzer
  # rejects a clause that only matches it
  defp expand({kind, typed}, _context)
       when kind in [:capture_arg, :block_keyword_or_binary_operator] do
    case List.to_string(typed) do
      "&" <> _ = capture -> [%Candidate.Variable{name: capture}]
      _keyword_or_operator -> []
    end
  end

  defp expand({:local_arity, hint}, context),
    do: local_callables(context, List.to_string(hint), exact: true)

  defp expand({:local_call, form}, context)
       when form in [~c"alias", ~c"import", ~c"require", ~c"use"],
       do: modules(context, "")

  defp expand({:operator, ~c"^"}, context), do: variables(context, "")
  defp expand({:operator, ~c"&"}, context), do: expression(context)

  defp expand({:operator, operator}, context),
    do: local_callables(context, List.to_string(operator), [])

  defp expand({:operator_arity, operator}, context),
    do: local_callables(context, List.to_string(operator), exact: true)

  defp expand(:expr, context), do: expression(context)
  defp expand({:local_call, _name}, context), do: expression(context)
  defp expand({:operator_call, _operator}, context), do: expression(context)
  defp expand({:dot_call, _path, _name}, context), do: expression(context)
  defp expand({:anonymous_call, _call}, context), do: expression(context)
  defp expand(_cursor_context, _context), do: []

  defp expression(context), do: variables(context, "") ++ local_callables(context, "", [])

  # `typed` is written as in code, such as `Enum`, `Project.Str` or `__MODULE__.Sub`.
  # The module before the last dot is complete, the last segment is the hint.
  defp modules(context, typed) do
    {parent, hint} =
      case String.split(typed, ".") do
        [hint] -> {[], hint}
        segments -> segments |> Enum.split(-1) |> then(fn {parent, [hint]} -> {parent, hint} end)
      end

    prefix =
      case parent do
        [] -> ""
        ["__MODULE__" | rest] -> current_module(context, rest) <> "."
        segments -> expand_alias(context, segments) <> "."
      end

    nested =
      for name <- module_names(context, prefix <> hint),
          segment = name |> String.replace_prefix(prefix, "") |> String.split(".") |> hd(),
          uniq: true,
          do: {segment, prefix <> segment}

    aliased = if prefix == "", do: aliased(context, hint), else: []

    module_candidates(context, Enum.uniq_by(aliased ++ nested, &elem(&1, 1)))
  end

  defp module_names(context, prefix) do
    compiled =
      for "Elixir." <> name <- EngineApi.module_names(context.env.project, "Elixir." <> prefix),
          do: name

    defined = for entry <- entries(context, prefix, :module), do: Subject.key(entry.subject)
    Enum.uniq(compiled ++ defined)
  end

  defp aliased(context, hint) do
    for {[as], module} <- context.cursor_env.aliases,
        name = Atom.to_string(as),
        String.starts_with?(name, hint),
        do: {name, Formats.module(module)}
  end

  defp module_candidates(context, modules) do
    names = for {_name, full_name} <- modules, do: full_name

    context.env.project
    |> EngineApi.module_details(names)
    |> Enum.zip_with(modules, fn details, {name, full_name} ->
      kind =
        case details do
          %{kind: :protocol} -> Candidate.Protocol
          %{kind: :struct} -> Candidate.Struct
          %{kind: :behaviour} -> Candidate.Behaviour
          %{kind: :module} -> Candidate.Module
          nil -> if struct?(context, full_name), do: Candidate.Struct, else: Candidate.Module
        end

      struct(kind, name: name, full_name: full_name, summary: details[:summary], metadata: %{})
    end)
  end

  defp struct?(context, module),
    do: Enum.any?(entries(context, module, :struct), &(Subject.key(&1.subject) == module))

  defp erlang_modules(context, hint) do
    for name <- EngineApi.module_names(context.env.project, hint),
        not String.starts_with?(name, "Elixir."),
        module = Subject.module(name),
        do: %Candidate.Module{name: module, full_name: module, metadata: %{}}
  end

  # Special forms are always available, imports never cover them.
  defp local_callables(context, hint, opts) do
    imported =
      for {module, imports} <- Enum.group_by(context.cursor_env.imports, &elem(&1, 0)) do
        names = MapSet.new(imports, fn {_module, name, arity} -> {name, arity} end)
        {Formats.module(module), hint, Keyword.put(opts, :only, names)}
      end

    # Code the parser can't recover gives no environment to read the imports from
    imported = if imported == [], do: [{"Kernel", hint, opts}], else: imported

    current =
      if context.cursor_env.module && context.cursor_env.function,
        do: [{current_module(context, []), hint, Keyword.put(opts, :local, true)}],
        else: []

    callables(context, [{"Kernel.SpecialForms", hint, opts} | imported] ++ current)
  end

  # Every module's callables are gathered first, so the engine reads them and
  # names their arguments in one call each.
  defp callables(context, requests) do
    exports =
      context.env.project
      |> EngineApi.exports(for {module, hint, _opts} <- requests, do: {engine_name(module), hint})
      |> Enum.group_by(& &1.module)

    requests
    |> Enum.flat_map(fn {module, hint, opts} ->
      exported = Map.get(exports, module, [])
      documented = Map.new(exported, &{{&1.name, &1.arity}, &1})

      callables =
        defined_callables(context, module, hint, opts) ++
          exported ++ if(opts[:local], do: context.cursor_env.definitions, else: [])

      for callable <-
            Enum.uniq_by(Enum.map(callables, &callable(&1, module)), &{&1.name, &1.arity}),
          wanted?(callable.name, callable.arity, hint, opts) do
        docs = Map.get(documented, {callable.name, callable.arity}, %{})
        Map.merge(callable, Map.take(docs, [:signature, :summary, :deprecated]))
      end
    end)
    |> with_arguments(context)
  end

  defp callable({kind, name, arity}, module),
    do: callable(%{kind: kind, name: name, arity: arity, visibility: :public}, module)

  defp callable(callable, module) do
    Map.merge(
      %{
        module: module,
        visibility: :public,
        arguments: nil,
        signature: nil,
        summary: nil,
        deprecated: nil
      },
      callable
    )
  end

  defp with_arguments([], _context), do: []

  defp with_arguments(callables, context) do
    signatures =
      for callable <- callables, do: {callable.name, callable.arity, callable.signature}

    context.env.project
    |> EngineApi.callables(context.env.document.path, signatures)
    |> Enum.zip_with(callables, fn {argument_names, parens?}, callable ->
      kind = if callable.kind == :macro, do: Candidate.Macro, else: Candidate.Function

      struct(kind,
        name: callable.name,
        arity: callable.arity,
        argument_names:
          callable.arguments || argument_names || Enum.map(1..callable.arity//1, &"arg#{&1}"),
        origin: callable.module,
        type: callable.kind,
        visibility: callable.visibility,
        summary: callable.summary,
        metadata: if(callable.deprecated, do: %{deprecated: callable.deprecated}, else: %{}),
        parens?: parens?
      )
    end)
  end

  defp defined_callables(context, module, hint, opts) do
    for %Entry{type: {kind, visibility}} = entry <- entries(context, module <> "." <> hint, :_),
        kind in [:function, :macro],
        visibility in [:public, :delegate] or (visibility == :private and opts[:local]),
        {name, arity} <- name_and_arity(entry.subject, module),
        do: %{
          kind: kind,
          name: name,
          arity: arity,
          arguments: entry.metadata[:arguments],
          visibility: visibility
        }
  end

  defp wanted?(name, arity, hint, opts) do
    matches? = if opts[:exact], do: name == hint, else: String.starts_with?(name, hint)
    matches? and (is_nil(opts[:only]) or MapSet.member?(opts[:only], {name, arity}))
  end

  defp name_and_arity(subject, module) do
    with "." <> rest <- String.replace_prefix(Subject.key(subject), module, ""),
         [name, arity] <- String.split(rest, "/"),
         false <- String.contains?(name, "."),
         {arity, ""} <- Integer.parse(arity) do
      [{name, arity}]
    else
      _ -> []
    end
  end

  defp variables(context, hint) do
    for name <- context.cursor_env.variables,
        String.starts_with?(name, hint),
        do: %Candidate.Variable{name: name}
  end

  defp attributes(%{cursor_env: %{module: nil}}, _hint), do: []

  defp attributes(context, hint) do
    reserved = Map.keys(Module.reserved_attributes())
    set = for {name, _value} <- set_attributes(context), name not in reserved, do: name
    available = if context.cursor_env.function, do: set, else: set ++ reserved

    for name <- Enum.uniq(available),
        name = Atom.to_string(name),
        String.starts_with?(name, hint),
        do: %Candidate.ModuleAttribute{name: "@" <> name}
  end

  # The attributes that the module around the cursor sets before it.
  defp set_attributes(context) do
    body =
      context.env.analysis
      |> Ast.cursor_path(context.env.position)
      |> Enum.find_value(fn
        {:defmodule, _, [_name, [{{:__block__, _, [:do]}, body}]]} -> body
        {:defmodule, _, [_name, [{:do, body}]]} -> body
        _node -> nil
      end)

    {_body, attributes} =
      Macro.prewalk(body, [], fn
        {:@, _, [{name, _, [value]}]} = node, set when is_atom(name) ->
          {node, [{name, value} | set]}

        {:defmodule, _, _}, set ->
          {nil, set}

        node, set ->
          {node, set}
      end)

    Enum.reverse(attributes)
  end

  defp bitstring_options(context, cursor_context) do
    hint =
      case cursor_context do
        {:local_or_var, hint} -> List.to_string(hint)
        _other -> ""
      end

    options =
      for option <- @bitstring_options,
          String.starts_with?(option, hint),
          do: %Candidate.BitstringOption{name: option, type: :option}

    options ++ variables(context, hint)
  end

  defp typespecs(context, {:local_or_var, hint}) do
    hint = List.to_string(hint)

    builtin =
      for {name, arguments} <- @builtin_types,
          name = Atom.to_string(name),
          String.starts_with?(name, hint),
          do: type_candidate(name, arguments, nil, nil, nil, %{builtin: true})

    case current_module(context, []) do
      "" -> builtin
      module -> builtin ++ module_types(context, module, hint)
    end
  end

  defp typespecs(context, {:dot, path, hint}) do
    case module(path, context) do
      {:ok, module} -> module_types(context, module, List.to_string(hint))
      :error -> []
    end
  end

  defp typespecs(context, cursor_context), do: expand(cursor_context, context)

  defp module_types(context, module, hint) do
    types =
      for {_name, entries} <- docs(context, module).types,
          %Docs.Entry{} = entry <- entries,
          name = Atom.to_string(entry.name),
          String.starts_with?(name, hint),
          do: entry

    signatures =
      for entry <- types,
          do: {Atom.to_string(entry.name), entry.arity, List.first(entry.signature ++ entry.defs)}

    context.env.project
    |> EngineApi.callables(context.env.document.path, signatures)
    |> Enum.zip_with(types, fn {argument_names, _parens?}, entry ->
      type_candidate(
        Atom.to_string(entry.name),
        argument_names || [],
        module,
        Enum.join(entry.defs, "\n"),
        doc(entry.doc),
        %{}
      )
    end)
  end

  defp type_candidate(name, argument_names, origin, spec, doc, metadata) do
    %Candidate.Typespec{
      name: name,
      arity: length(argument_names),
      argument_names: argument_names,
      origin: origin,
      signature: "#{name}(#{Enum.join(argument_names, ", ")})",
      spec: spec,
      doc: doc,
      metadata: metadata,
      type: :type_spec
    }
  end

  defp callbacks(context, hint) do
    callbacks =
      for behaviour <- behaviours(context),
          {_name, entries} <- docs(context, behaviour).callbacks,
          %Docs.Entry{} = entry <- entries,
          name = Atom.to_string(entry.name),
          String.starts_with?(name, hint),
          do: {behaviour, entry}

    signatures =
      for {_behaviour, entry} <- callbacks,
          do: {Atom.to_string(entry.name), entry.arity, List.first(entry.signature ++ entry.defs)}

    context.env.project
    |> EngineApi.callables(context.env.document.path, signatures)
    |> Enum.zip_with(callbacks, fn {argument_names, _parens?}, {behaviour, entry} ->
      %Candidate.Callback{
        name: Atom.to_string(entry.name),
        arity: entry.arity,
        argument_names: argument_names || Enum.map(1..entry.arity//1, &"arg#{&1}"),
        origin: behaviour,
        summary: doc(entry.doc),
        spec: Enum.join(entry.defs, "\n"),
        metadata: %{},
        type: :callback
      }
    end)
  end

  # A module's behaviours are the `@behaviour` attributes written in the
  # document and those its compiled module records.
  defp behaviours(%{cursor_env: %{module: nil}}), do: []

  defp behaviours(context) do
    written =
      for {:behaviour, module} <- set_attributes(context),
          {:ok, name} <- [written_module(context, module)],
          do: name

    compiled =
      EngineApi.behaviours(context.env.project, engine_name(current_module(context, [])))

    Enum.uniq(written ++ compiled)
  end

  defp written_module(context, {:__MODULE__, _, _}),
    do: module_or_error(current_module(context, []))

  defp written_module(context, {:__aliases__, _, [{:__MODULE__, _, _} | segments]}),
    do: module_or_error(current_module(context, segments))

  defp written_module(context, {:__aliases__, _, [first | _] = segments}) when is_atom(first),
    do: {:ok, expand_alias(context, Enum.map(segments, &to_string/1))}

  defp written_module(_context, {:__block__, _, [module]}) when is_atom(module),
    do: {:ok, Formats.module(module)}

  defp written_module(_context, _quoted), do: :error

  # The cursor path holds only the code before the cursor, so the last match
  # of the variable is its binding.
  defp fields(context, variable, hint) do
    {_quoted, bound} =
      context.env.analysis
      |> Ast.cursor_path(context.env.position)
      |> List.last()
      |> Macro.prewalk(nil, fn
        {:=, _, [{^variable, _, ctx}, value]} = node, _bound when is_atom(ctx) -> {node, value}
        {:=, _, [value, {^variable, _, ctx}]} = node, _bound when is_atom(ctx) -> {node, value}
        node, bound -> {node, bound}
      end)

    bound = if Atom.to_string(variable) in context.cursor_env.variables, do: bound

    candidates =
      case bound do
        {:%, _, [module, {:%{}, _, _}]} ->
          case written_module(context, module) do
            {:ok, module} -> EngineApi.struct_fields(context.env.project, engine_name(module))
            :error -> []
          end

        {:%{}, _, fields} ->
          for {{:__block__, _, [field]}, _value} <- fields,
              is_atom(field),
              do: %Candidate.MapField{name: Atom.to_string(field), call?: true}

        _other ->
          []
      end

    Enum.filter(candidates, &String.starts_with?(&1.name, hint))
  end

  defp docs(context, module) do
    case EngineApi.docs(context.env.project, engine_name(module)) do
      {:ok, %Docs{} = docs} -> docs
      _error -> %Docs{}
    end
  end

  defp doc(doc) when is_binary(doc), do: doc
  defp doc(_doc), do: nil

  defp entries(context, prefix, type) do
    constraints = [type: type, subtype: :definition]

    result =
      if prefix == "",
        do: Store.all(context.env.project, constraints),
        else: Store.prefix(context.env.project, prefix, constraints)

    case result do
      {:ok, entries} -> entries
      _error -> []
    end
  end

  # Module names are written as `inspect/1` writes them: `Enum` and `:lists`.
  defp current_module(%{cursor_env: %{module: nil}}, _rest), do: ""

  defp current_module(%{cursor_env: %{module: module}}, rest),
    do: Enum.join([Formats.module(module) | rest], ".")

  defp expand_alias(context, [first | rest] = segments) do
    Enum.find_value(context.cursor_env.aliases, Enum.join(segments, "."), fn {as, module} ->
      if Enum.map(as, &Atom.to_string/1) == [first],
        do: Enum.join([Formats.module(module) | rest], ".")
    end)
  end

  defp module({:alias, typed}, context),
    do: {:ok, expand_alias(context, typed |> List.to_string() |> String.split("."))}

  defp module({:alias, {:local_or_var, ~c"__MODULE__"}, typed}, context),
    do: module_or_error(current_module(context, typed |> List.to_string() |> String.split(".")))

  defp module({:var, ~c"__MODULE__"}, context), do: module_or_error(current_module(context, []))
  defp module({:unquoted_atom, typed}, _context), do: {:ok, Subject.module(List.to_string(typed))}
  defp module(_path, _context), do: :error

  defp module_or_error(""), do: :error
  defp module_or_error(module), do: {:ok, module}

  defp engine_name(":" <> erlang), do: erlang
  defp engine_name(elixir), do: "Elixir." <> elixir
end
