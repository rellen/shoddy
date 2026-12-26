defmodule Shoddy.Parse do
  @moduledoc """
  Functions that convert text, such as user input, into a value.

  Each function returns a result: `{:ok, value}` for correct text, and
  `{:error, reason}` for other text. Thus the functions of `Shoddy.Result`
  can continue the pipeline.

  Each function examines the full text. It does not accept text that starts
  with a correct value and continues with other characters. It also does not
  trim the text. To accept spaces at the two ends, call `String.trim/1` first.

  Each function accepts a value of each type as the text. For a value that is
  not a string, it returns `{:error, :not_a_string}`. A forged request can
  send a list or a map in the place of a string, and a data layer can return
  a struct. The function checks its options first, so a wrong option raises
  also for such a value.

  The module contains these functions:

  - `integer/2` converts text into an integer. It can also check a range.
  - `float/2` converts text into a float. It can also check a range.
  - `integer!/2` and `float!/2` do the same work, but they raise an exception
    for incorrect text.
  - `boolean/2` converts text into `true` or `false`.
  - `one_of/2` converts text into one atom from a list that you give, or into
    the value of a key of a keyword list. It does not make a new atom.
  - `uri/2` converts text into a `URI` with a scheme and a host. It can also
    check the scheme.
  """

  @doc """
  Converts text into an integer.

  The text must contain only the integer. A sign `+` or `-` can come first.
  This function returns `{:error, :not_an_integer}` for other text. For
  example, `Integer.parse("12abc")` returns `{12, "abc"}`, but this function
  returns an error for the same text.

  ## Options

    * `:min` - The lowest integer to accept. For a lower integer, this
      function returns `{:error, :too_small}`. The default is `nil`, which
      sets no limit.

    * `:max` - The highest integer to accept. For a higher integer, this
      function returns `{:error, :too_large}`. The default is `nil`, which
      sets no limit.

  This function raises `ArgumentError` for these options:

  - An unknown option.
  - A limit that is not an integer or `nil`.
  - A `:min` that is higher than `:max`.

  ## Examples

      iex> Shoddy.Parse.integer("42")
      {:ok, 42}

      iex> Shoddy.Parse.integer("-7")
      {:ok, -7}

      iex> Shoddy.Parse.integer("12abc")
      {:error, :not_an_integer}

      iex> Shoddy.Parse.integer("")
      {:error, :not_an_integer}

      iex> Shoddy.Parse.integer(["42"])
      {:error, :not_a_string}

  The function does not trim the text:

      iex> Shoddy.Parse.integer(" 42")
      {:error, :not_an_integer}

  The options `:min` and `:max` set a range:

      iex> Shoddy.Parse.integer("0", min: 1)
      {:error, :too_small}

      iex> Shoddy.Parse.integer("101", min: 1, max: 100)
      {:error, :too_large}

      iex> Shoddy.Parse.integer("100", min: 1, max: 100)
      {:ok, 100}

  Use the function in a pipeline of results:

      iex> %{"page" => "3"}
      ...> |> Map.get("page", "1")
      ...> |> Shoddy.Parse.integer(min: 1)
      ...> |> Shoddy.Result.unwrap(1)
      3
  """
  @spec integer(term(), keyword()) ::
          {:ok, integer()} | {:error, :not_a_string | :not_an_integer | :too_small | :too_large}
  def integer(text, opts \\ []) when is_list(opts) do
    {min, max} = limits!(opts, :integer)

    case parse_integer(text) do
      {value, ""} -> check_range(value, min, max)
      :not_a_string -> {:error, :not_a_string}
      _other -> {:error, :not_an_integer}
    end
  end

  defp parse_integer(text) when is_binary(text), do: Integer.parse(text)
  defp parse_integer(_other), do: :not_a_string

  defp limits!(opts, kind) do
    opts = Keyword.validate!(opts, min: nil, max: nil)
    min = limit!(opts, :min, kind)
    max = limit!(opts, :max, kind)

    if min && max && min > max do
      raise ArgumentError, "the option :min (#{min}) is higher than the option :max (#{max})"
    end

    {min, max}
  end

  defp limit!(opts, name, kind) do
    case Keyword.fetch!(opts, name) do
      nil ->
        nil

      limit when kind == :integer and is_integer(limit) ->
        limit

      limit when kind == :number and is_number(limit) ->
        limit

      other ->
        Shoddy.Option.invalid!(name, "#{describe(kind)} or nil", other)
    end
  end

  defp describe(:integer), do: "an integer"
  defp describe(:number), do: "a number"

  defp check_range(value, min, _max) when is_number(min) and value < min, do: {:error, :too_small}
  defp check_range(value, _min, max) when is_number(max) and value > max, do: {:error, :too_large}
  defp check_range(value, _min, _max), do: {:ok, value}

  @doc """
  Converts text into a float.

  The text must contain only the number. The function accepts a sign, a
  fractional part and an exponent, as `Float.parse/1` does. Text without a
  decimal point, such as `"3"`, gives a float too. This function returns
  `{:error, :not_a_float}` for other text.

  A float has a limited range. A number that is too large for a float also
  gives `{:error, :not_a_float}`. Examples are `"1e400"` and a text of 309
  digits. A number that is too close to zero, such as `"1e-400"`, gives
  `0.0`, as `Float.parse/1` does.

  ## Options

    * `:min` - The lowest number to accept. For a lower number, this
      function returns `{:error, :too_small}`. The default is `nil`.

    * `:max` - The highest number to accept. For a higher number, this
      function returns `{:error, :too_large}`. The default is `nil`.

  The limits can be integers or floats. This function raises
  `ArgumentError` for these options:

  - An unknown option.
  - A limit that is not a number or `nil`.
  - A `:min` that is higher than `:max`.

  ## Examples

      iex> Shoddy.Parse.float("1.5")
      {:ok, 1.5}

      iex> Shoddy.Parse.float("3")
      {:ok, 3.0}

      iex> Shoddy.Parse.float("2.5e3")
      {:ok, 2500.0}

      iex> Shoddy.Parse.float("1.5 kg")
      {:error, :not_a_float}

      iex> Shoddy.Parse.float(%{"value" => "1.5"})
      {:error, :not_a_string}

      iex> Shoddy.Parse.float("0.5", min: 1)
      {:error, :too_small}
  """
  @spec float(term(), keyword()) :: {:ok, float()} | {:error, :not_a_string | :not_a_float | :too_small | :too_large}
  def float(text, opts \\ []) when is_list(opts) do
    {min, max} = limits!(opts, :number)

    case parse_float(text) do
      {value, ""} -> check_range(value, min, max)
      :not_a_string -> {:error, :not_a_string}
      _other -> {:error, :not_a_float}
    end
  end

  defp parse_float(text) when not is_binary(text), do: :not_a_string

  defp parse_float(text) do
    Float.parse(text)
  rescue
    ArgumentError -> :error
  end

  @doc """
  Converts text into an integer, and raises for incorrect text.

  The function accepts the same text and the same options as `integer/2`.
  For an error, it raises `ArgumentError`, and the message gives the text
  and the reason.

  Use this function for text that must be correct, such as text in a test
  or in a file of the program. For user input, use `integer/2`.

  ## Examples

      iex> Shoddy.Parse.integer!("42")
      42

      iex> Shoddy.Parse.integer!("12px")
      ** (ArgumentError) cannot parse "12px" as an integer: :not_an_integer

      iex> Shoddy.Parse.integer!("0", min: 1)
      ** (ArgumentError) cannot parse "0" as an integer: :too_small
  """
  @spec integer!(term(), keyword()) :: integer()
  def integer!(text, opts \\ []) when is_list(opts) do
    text |> integer(opts) |> value!(text, "an integer")
  end

  @doc """
  Converts text into a float, and raises for incorrect text.

  The function accepts the same text and the same options as `float/2`.
  For an error, it raises `ArgumentError`, and the message gives the text
  and the reason.

  Use this function for text that must be correct, such as text in a test
  or in a file of the program. For user input, use `float/2`.

  ## Examples

      iex> Shoddy.Parse.float!("1.5")
      1.5

      iex> Shoddy.Parse.float!("12px")
      ** (ArgumentError) cannot parse "12px" as a float: :not_a_float
  """
  @spec float!(term(), keyword()) :: float()
  def float!(text, opts \\ []) when is_list(opts) do
    text |> float(opts) |> value!(text, "a float")
  end

  defp value!({:ok, value}, _text, _kind), do: value

  defp value!({:error, reason}, text, kind) do
    raise ArgumentError, "cannot parse #{inspect(text)} as #{kind}: #{inspect(reason)}"
  end

  @doc """
  Converts text into a boolean.

  By default, this function accepts only `"true"` and `"false"`. These are
  the values that a checkbox of Phoenix sends, and the values that JSON
  uses. The comparison is case-sensitive. For other text, this function
  returns `{:error, :not_a_boolean}`.

  ## Options

    * `:true_values` - The list of texts that give `true`. The default is
      `["true"]`.

    * `:false_values` - The list of texts that give `false`. The default is
      `["false"]`.

  This function raises `ArgumentError` for these options:

  - An unknown option.
  - A value that is not a list of strings.
  - A text that is in the two lists.

  ## Examples

      iex> Shoddy.Parse.boolean("true")
      {:ok, true}

      iex> Shoddy.Parse.boolean("false")
      {:ok, false}

      iex> Shoddy.Parse.boolean("yes")
      {:error, :not_a_boolean}

      iex> Shoddy.Parse.boolean(true)
      {:error, :not_a_string}

  Give the lists for other texts, such as the value of an environment
  variable:

      iex> Shoddy.Parse.boolean("1", true_values: ["1", "true"], false_values: ["0", "false"])
      {:ok, true}
  """
  @spec boolean(term(), keyword()) :: {:ok, boolean()} | {:error, :not_a_string | :not_a_boolean}
  def boolean(text, opts \\ []) when is_list(opts) do
    opts = Keyword.validate!(opts, true_values: ["true"], false_values: ["false"])
    true_values = texts!(opts, :true_values)
    false_values = texts!(opts, :false_values)

    if common = Enum.find(true_values, &(&1 in false_values)) do
      raise ArgumentError, "the text #{inspect(common)} is in :true_values and in :false_values"
    end

    cond do
      not is_binary(text) -> {:error, :not_a_string}
      text in true_values -> {:ok, true}
      text in false_values -> {:ok, false}
      true -> {:error, :not_a_boolean}
    end
  end

  defp texts!(opts, name) do
    case Keyword.fetch!(opts, name) do
      texts when is_list(texts) ->
        if Enum.all?(texts, &is_binary/1), do: texts, else: raise_texts!(name, texts)

      other ->
        raise_texts!(name, other)
    end
  end

  @spec raise_texts!(atom(), term()) :: no_return()
  defp raise_texts!(name, value), do: Shoddy.Option.invalid!(name, "a list of strings", value)

  @doc """
  Converts text into one atom from a list of allowed atoms.

  The text must be equal to the name of an atom in `allowed`, as
  `Atom.to_string/1` returns it. The comparison is case-sensitive. For other
  text, this function returns `{:error, :not_allowed}`.

  This function never makes a new atom. The runtime never removes an atom,
  and the number of atoms has a limit. Thus `String.to_atom/1` on user input
  lets a user fill the table of atoms. `String.to_existing_atom/1` also
  accepts the name of each atom that exists in the system, not only the
  atoms that the code expects.

  `allowed` can also be a keyword list. The function then compares the text
  with the name of each key, and it returns the value of that key. Thus each
  text can select another value, such as a module. If a key occurs more than
  one time, the function returns the value of the first entry.

  This function raises `ArgumentError` if `allowed` is not a list of atoms
  and not a keyword list.

  ## Examples

      iex> Shoddy.Parse.one_of("desc", [:asc, :desc])
      {:ok, :desc}

      iex> Shoddy.Parse.one_of("sideways", [:asc, :desc])
      {:error, :not_allowed}

      iex> Shoddy.Parse.one_of("DESC", [:asc, :desc])
      {:error, :not_allowed}

      iex> Shoddy.Parse.one_of(:desc, [:asc, :desc])
      {:error, :not_a_string}

  Give a keyword list to select another value for each text:

      iex> Shoddy.Parse.one_of("s3", local: MyApp.LocalStorage, s3: MyApp.S3Storage)
      {:ok, MyApp.S3Storage}

  Use the function in a pipeline of results, with a default:

      iex> %{"sort" => "name"}
      ...> |> Map.get("sort", "")
      ...> |> Shoddy.Parse.one_of([:name, :email, :inserted_at])
      ...> |> Shoddy.Result.unwrap(:inserted_at)
      :name
  """
  @spec one_of(term(), [atom()] | keyword()) :: {:ok, any()} | {:error, :not_a_string | :not_allowed}
  def one_of(text, allowed) when is_list(allowed) do
    pairs = allowed_pairs!(allowed)

    if is_binary(text), do: find_allowed(pairs, text), else: {:error, :not_a_string}
  end

  defp find_allowed(pairs, text) do
    Enum.find_value(pairs, {:error, :not_allowed}, fn {atom, value} ->
      if Atom.to_string(atom) == text, do: {:ok, value}
    end)
  end

  defp allowed_pairs!(allowed) do
    cond do
      Enum.all?(allowed, &is_atom/1) ->
        Enum.map(allowed, &{&1, &1})

      Keyword.keyword?(allowed) ->
        allowed

      true ->
        raise ArgumentError, "the allowed list must be a list of atoms or a keyword list, got: #{inspect(allowed)}"
    end
  end

  @doc """
  Converts text into a `URI` with a scheme and a host.

  The function parses the text with `URI.new/1`. It returns these errors:

  - `{:error, :not_a_uri}` for text that is not valid UTF-8, or that
    `URI.new/1` does not accept, for example text with a space.
  - `{:error, :no_scheme}` for text without a scheme, such as `"localhost"`.
  - `{:error, :no_host}` for text without a host, such as `"localhost:5432"`
    or `"file:///tmp"`. In `"localhost:5432"`, the scheme is `"localhost"`.
  - `{:error, :scheme_not_allowed}` for a scheme that is not in the option
    `:schemes`.

  `URI.new/1` changes the scheme to lower case. Thus the scheme of the
  result is always in lower case.

  ## Options

    * `:schemes` - The list of the permitted schemes. The function compares
      each scheme in lower case. The default is `nil`, which permits each
      scheme.

  This function raises `ArgumentError` for an unknown option, and for a
  `:schemes` that is not a list of strings or `nil`.

  ## Examples

      iex> {:ok, uri} = Shoddy.Parse.uri("https://example.com/docs")
      iex> {uri.scheme, uri.host, uri.path}
      {"https", "example.com", "/docs"}

      iex> Shoddy.Parse.uri("localhost")
      {:error, :no_scheme}

      iex> Shoddy.Parse.uri("localhost:5432")
      {:error, :no_host}

      iex> Shoddy.Parse.uri("https://example.com/a b")
      {:error, :not_a_uri}

      iex> Shoddy.Parse.uri("mysql://db.example.com/app", schemes: ["postgres", "postgresql"])
      {:error, :scheme_not_allowed}
  """
  @spec uri(term(), keyword()) ::
          {:ok, URI.t()} | {:error, :not_a_string | :not_a_uri | :no_scheme | :no_host | :scheme_not_allowed}
  def uri(text, opts \\ []) when is_list(opts) do
    schemes = opts |> Keyword.validate!(schemes: nil) |> Keyword.fetch!(:schemes) |> schemes!()

    with {:ok, text} <- string(text),
         {:ok, uri} <- new_uri(text) do
      check_uri(uri, schemes)
    end
  end

  defp schemes!(nil), do: nil

  defp schemes!(schemes) when is_list(schemes) do
    if Enum.all?(schemes, &is_binary/1),
      do: Enum.map(schemes, &String.downcase/1),
      else: Shoddy.Option.invalid!(:schemes, "a list of strings or nil", schemes)
  end

  defp schemes!(other), do: Shoddy.Option.invalid!(:schemes, "a list of strings or nil", other)

  defp string(text) when is_binary(text), do: {:ok, text}
  defp string(_other), do: {:error, :not_a_string}

  # URI.new/1 raises for text that is not valid UTF-8. For other incorrect
  # text, it returns the part that is not correct. This function does not
  # return that part, because a URL can contain a password.
  defp new_uri(text) do
    case String.valid?(text) && URI.new(text) do
      {:ok, uri} -> {:ok, uri}
      _incorrect -> {:error, :not_a_uri}
    end
  end

  defp check_uri(%URI{scheme: nil}, _schemes), do: {:error, :no_scheme}
  defp check_uri(%URI{host: host}, _schemes) when host in [nil, ""], do: {:error, :no_host}

  defp check_uri(%URI{scheme: scheme} = uri, schemes) do
    if is_nil(schemes) or scheme in schemes, do: {:ok, uri}, else: {:error, :scheme_not_allowed}
  end
end
