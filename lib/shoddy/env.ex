defmodule Shoddy.Env do
  @moduledoc """
  Functions that read a value from an environment variable, and convert it.

  Use these functions in `config/runtime.exs`. A release reads that file
  when it starts, so the configuration comes from the environment of the
  system:

      config :my_app, MyAppWeb.Endpoint,
        http: [port: Shoddy.Env.integer("PORT", default: 4000, min: 1, max: 65_535)]

      config :my_app, :signups?, Shoddy.Env.boolean("SIGNUPS", default: true)

      config :my_app, :hosts, Shoddy.Env.list("HOSTS", default: ["localhost"])

      config :my_app, MyAppWeb.Endpoint,
        secret_key_base: Shoddy.Env.string("SECRET_KEY_BASE", min_bytes: 64)

      config :my_app, MyApp.Repo,
        url: Shoddy.Env.uri("DATABASE_URL", schemes: ["ecto", "postgres"])

  Each function raises an exception for a value that is not correct. The
  application then does not start with a wrong configuration, and the
  message tells the name of the variable.

  Each function removes the whitespace at the start and at the end of the
  value before it converts the value. Thus `" 8080\\n"` gives `8080`.

  A blank value is empty or contains only whitespace. For `list/2`, a
  value without a list element, such as `","`, is also blank. A function
  returns the default for a blank value, as for an absent variable.

  Each function checks its options also if the variable is absent. Thus a
  wrong option raises an exception in each environment, not only where the
  variable is set.

  ## Options

  Each function accepts the option `:default`. The function returns it if
  the variable is absent or blank. The function does not examine the
  default. If you do not give the option, the function raises
  `ArgumentError`:

  - For an absent variable, the message tells that the variable is not set.
  - For a blank value, the message tells the value. Thus an operator can
    see that the variable is set.

  Each function also accepts the option `:hint`. A hint is a text that
  tells an operator how to correct the variable. The function adds the
  hint on a new line at the end of the message for an absent, a blank or
  a wrong value. The function does not add the hint to the message for a
  wrong option. The default is `nil`, which adds no hint.

      config :my_app, MyAppWeb.Endpoint,
        secret_key_base:
          Shoddy.Env.string("SECRET_KEY_BASE",
            min_bytes: 64,
            hint: "Generate a value with: mix phx.gen.secret"
          )

  The hint does not make a message safe for a secret. The message for a
  wrong value can contain the value, as each function tells.
  """

  alias Shoddy.Parse
  alias Shoddy.Strings

  @doc """
  Reads an integer from an environment variable.

  The value must contain only the integer, as for `Shoddy.Parse.integer/2`.
  The function removes the whitespace at the start and at the end first.

  ## Options

    * `:default` - The value for an absent or blank variable. Without this
      option, the function raises an exception for such a variable.

    * `:min` and `:max` - The range of the integer, as for
      `Shoddy.Parse.integer/2`.

    * `:hint` - A text for the end of the message of an exception for the
      variable. The default is `nil`, which adds no hint.

  This function raises `ArgumentError` for a value that is not an integer
  or is not in the range, for an unknown option, and for a `:hint` that is
  not a string or `nil`.

  ## Examples

      iex> System.put_env("SHODDY_DOC_PORT", "8080")
      iex> Shoddy.Env.integer("SHODDY_DOC_PORT", default: 4000)
      8080

      iex> System.delete_env("SHODDY_DOC_PORT")
      iex> Shoddy.Env.integer("SHODDY_DOC_PORT", default: 4000)
      4000

      iex> System.put_env("SHODDY_DOC_PORT", "eighty")
      iex> Shoddy.Env.integer("SHODDY_DOC_PORT", default: 4000)
      ** (ArgumentError) invalid value for the environment variable "SHODDY_DOC_PORT": "eighty" (:not_an_integer)
  """
  @spec integer(String.t(), keyword()) :: integer() | default when default: any()
  def integer(name, opts \\ []) when is_binary(name) and is_list(opts) do
    opts = Keyword.validate!(opts, [:default, :min, :max, hint: nil])
    read(name, opts, &Parse.integer(&1, Keyword.take(opts, [:min, :max])))
  end

  @doc """
  Reads a boolean from an environment variable.

  The value must be in the lists of `Shoddy.Parse.boolean/2`. By default,
  these lists contain only `"true"` and `"false"`.

  ## Options

    * `:default` - The value for an absent or blank variable. Without this
      option, the function raises an exception for such a variable.

    * `:true_values` and `:false_values` - The texts that give `true` and
      `false`, as for `Shoddy.Parse.boolean/2`.

    * `:digits` - If `true`, the function also accepts `"1"` for `true` and
      `"0"` for `false`. It adds these texts to the two lists. The default is
      `false`.

    * `:hint` - A text for the end of the message of an exception for the
      variable. The default is `nil`, which adds no hint.

  This function raises `ArgumentError` for a value that is not in the
  lists, for an unknown option, and for a `:hint` that is not a string or
  `nil`. It also raises `ArgumentError` for a `:digits` that is not a
  boolean, and for a text that is in the two lists after it adds the
  digits.

  ## Examples

      iex> System.put_env("SHODDY_DOC_DEBUG", "1")
      iex> Shoddy.Env.boolean("SHODDY_DOC_DEBUG", default: false, digits: true)
      true

      iex> System.put_env("SHODDY_DOC_DEBUG", "on")
      iex> Shoddy.Env.boolean("SHODDY_DOC_DEBUG", true_values: ["on"], false_values: ["off"])
      true

      iex> System.put_env("SHODDY_DOC_DEBUG", "")
      iex> Shoddy.Env.boolean("SHODDY_DOC_DEBUG", default: false)
      false
  """
  @spec boolean(String.t(), keyword()) :: boolean() | default when default: any()
  def boolean(name, opts \\ []) when is_binary(name) and is_list(opts) do
    opts = Keyword.validate!(opts, [:default, true_values: ["true"], false_values: ["false"], digits: false, hint: nil])

    lists =
      case Keyword.fetch!(opts, :digits) do
        false -> Keyword.take(opts, [:true_values, :false_values])
        true -> [true_values: add_digit(opts, :true_values, "1"), false_values: add_digit(opts, :false_values, "0")]
        other -> Shoddy.Option.invalid!(:digits, "a boolean", other)
      end

    read(name, opts, &Parse.boolean(&1, lists))
  end

  # Parse.boolean/2 checks each list. This function returns a value that is
  # not a list with no change, so that Parse.boolean/2 raises its usual error.
  defp add_digit(opts, name, digit) do
    case Keyword.fetch!(opts, name) do
      texts when is_list(texts) -> texts ++ [digit]
      other -> other
    end
  end

  @doc """
  Reads a string from an environment variable.

  The function removes the whitespace at the start and at the end, and it
  returns the rest of the value. For example, a secret from a file often
  ends with a newline, and the function removes that newline.

  `System.get_env/1` and `System.fetch_env!/1` return a blank value with no
  change. A check such as `System.get_env("SECRET") || raise "..."` thus
  accepts `""`. This function treats a blank value as an absent value.

  ## Options

    * `:default` - The value for an absent or blank variable. Without this
      option, the function raises an exception for such a variable.

    * `:min_bytes` - The lowest number of bytes of the trimmed value. For a
      shorter value, the function raises `ArgumentError`. The default is
      `nil`, which sets no limit.

    * `:hint` - A text for the end of the message of an exception for the
      variable. The default is `nil`, which adds no hint.

  The message for a value that is too short does not contain the value. A
  string variable often holds a secret, and a message can go into a log.

  This function raises `ArgumentError` for an unknown option, for a
  `:min_bytes` that is not a non-negative integer or `nil`, and for a
  `:hint` that is not a string or `nil`.

  ## Examples

      iex> System.put_env("SHODDY_DOC_HOST", " example.com\\n")
      iex> Shoddy.Env.string("SHODDY_DOC_HOST")
      "example.com"

      iex> System.put_env("SHODDY_DOC_HOST", "")
      iex> Shoddy.Env.string("SHODDY_DOC_HOST", default: "localhost")
      "localhost"

      iex> System.put_env("SHODDY_DOC_SECRET", "short")
      iex> Shoddy.Env.string("SHODDY_DOC_SECRET", min_bytes: 64)
      ** (ArgumentError) the environment variable "SHODDY_DOC_SECRET" has 5 bytes, but it must have at least 64 bytes
  """
  @spec string(String.t(), keyword()) :: String.t() | default when default: any()
  def string(name, opts \\ []) when is_binary(name) and is_list(opts) do
    opts = Keyword.validate!(opts, [:default, min_bytes: nil, hint: nil])
    min_bytes = opts |> Keyword.fetch!(:min_bytes) |> min_bytes!()

    read(name, opts, fn
      "" -> :absent
      text -> {:ok, check_size!(text, name, min_bytes, opts)}
    end)
  end

  defp min_bytes!(min_bytes) when is_nil(min_bytes) or (is_integer(min_bytes) and min_bytes >= 0), do: min_bytes

  defp min_bytes!(other), do: Shoddy.Option.invalid!(:min_bytes, "a non-negative integer or nil", other)

  # This function raises the error itself. The message of value! contains
  # the value, and the value of a string variable can be a secret.
  defp check_size!(text, name, min_bytes, opts) when is_integer(min_bytes) and byte_size(text) < min_bytes do
    raise ArgumentError,
          message(
            "the environment variable #{inspect(name)} has #{byte_size(text)} bytes, " <>
              "but it must have at least #{min_bytes} bytes",
            Keyword.fetch!(opts, :hint)
          )
  end

  defp check_size!(text, _name, _min_bytes, _opts), do: text

  # The function `details` returns a text for the end of the first line of
  # the message for an invalid value. The function calls it only for such a
  # value. The option :hint comes after that text, on a new line.
  defp read(name, opts, parse, details \\ fn -> "" end) do
    hint = opts |> Keyword.fetch!(:hint) |> hint!()
    convert(System.get_env(name), name, opts, hint, parse, details)
  end

  # This function is public only for the laws in `test/laws`. Lynx cannot
  # translate `System.get_env/1`, so the caller reads the variable.
  @doc false
  @spec convert(
          String.t() | nil,
          String.t(),
          keyword(),
          String.t() | nil,
          (String.t() -> {:ok, any()} | {:error, any()} | :absent),
          (-> String.t())
        ) :: any()
  def convert(raw, name, opts, hint, parse, details) do
    text = String.trim(raw || "")

    case parse.(text) do
      _result when is_nil(raw) ->
        default!(opts, fn -> "the environment variable #{inspect(name)} is not set" end, hint)

      result when text == "" or result == :absent ->
        default!(opts, fn -> "the environment variable #{inspect(name)} has no value: #{inspect(raw)}" end, hint)

      result ->
        value!(result, name, raw, details, hint)
    end
  end

  defp hint!(hint) when is_nil(hint) or is_binary(hint), do: hint

  defp hint!(other), do: Shoddy.Option.invalid!(:hint, "a string or nil", other)

  defp default!(opts, message, hint) do
    case Keyword.fetch(opts, :default) do
      {:ok, default} -> default
      :error -> raise ArgumentError, message(message.(), hint)
    end
  end

  defp value!({:ok, value}, _name, _raw, _details, _hint), do: value

  defp value!({:error, reason}, name, raw, details, hint) do
    raise ArgumentError,
          message(
            "invalid value for the environment variable #{inspect(name)}: #{inspect(raw)} (#{inspect(reason)})" <>
              details.(),
            hint
          )
  end

  defp message(text, nil), do: text
  defp message(text, hint), do: text <> "\n" <> hint

  @doc """
  Reads one value from a fixed list of values.

  The function compares the trimmed value with the name of each atom in
  `allowed`, as `Shoddy.Parse.one_of/2` does. The comparison is
  case-sensitive, and the function never makes a new atom.

  `allowed` can be a list of atoms or a keyword list. For a list of atoms,
  the function returns the atom. For a keyword list, the function compares
  the value with the name of each key, and it returns the value of that key.

  The message for a value that is not allowed gives the allowed names. Thus
  an operator can correct the value from the message alone.

  ## Options

    * `:default` - The value for an absent or blank variable. Without this
      option, the function raises an exception for such a variable.

    * `:hint` - A text for the end of the message of an exception for the
      variable. The default is `nil`, which adds no hint.

  This function raises `ArgumentError` for a value that is not allowed, for
  an unknown option, and for a `:hint` that is not a string or `nil`. It
  also raises `ArgumentError` if `allowed` is not a list of atoms and not
  a keyword list, also if the variable is absent.

  ## Examples

      iex> System.put_env("SHODDY_DOC_LOG_FORMAT", "json")
      iex> Shoddy.Env.one_of("SHODDY_DOC_LOG_FORMAT", [:text, :json], default: :text)
      :json

      iex> System.put_env("SHODDY_DOC_STORAGE", "s3")
      iex> Shoddy.Env.one_of("SHODDY_DOC_STORAGE", local: MyApp.LocalStorage, s3: MyApp.S3Storage)
      MyApp.S3Storage

      iex> System.put_env("SHODDY_DOC_LOG_FORMAT", "xml")
      iex> Shoddy.Env.one_of("SHODDY_DOC_LOG_FORMAT", [:text, :json], default: :text)
      ** (ArgumentError) invalid value for the environment variable "SHODDY_DOC_LOG_FORMAT": "xml" (:not_allowed), expected one of: "text", "json"
  """
  @spec one_of(String.t(), [atom()] | keyword(), keyword()) :: any()
  def one_of(name, allowed, opts \\ []) when is_binary(name) and is_list(allowed) and is_list(opts) do
    opts = Keyword.validate!(opts, [:default, hint: nil])
    read(name, opts, &Parse.one_of(&1, allowed), fn -> ", expected one of: " <> allowed_names(allowed) end)
  end

  # Parse.one_of/2 checks the list before this function runs, so each element
  # is an atom or a pair of an atom and a value.
  defp allowed_names(allowed) do
    Enum.map_join(allowed, ", ", fn
      {key, _value} -> inspect(Atom.to_string(key))
      atom -> inspect(Atom.to_string(atom))
    end)
  end

  @doc """
  Reads a list of strings from an environment variable.

  The function splits the value at the separator, trims each value, and
  removes each empty value, as `Shoddy.Strings.split_trim/2` does.

  ## Options

    * `:default` - The value for an absent or blank variable. Without this
      option, the function raises an exception for such a variable.

    * `:separator` - The string between two values. The default is `","`.

    * `:hint` - A text for the end of the message of an exception for the
      variable. The default is `nil`, which adds no hint.

  This function raises `ArgumentError` for an unknown option, for a
  `:hint` that is not a string or `nil`, and for a separator that
  `Shoddy.Strings.split_trim/2` does not accept. A separator must be a
  string or a list of strings.

  ## Examples

      iex> System.put_env("SHODDY_DOC_HOSTS", "a.example.com, b.example.com")
      iex> Shoddy.Env.list("SHODDY_DOC_HOSTS")
      ["a.example.com", "b.example.com"]

      iex> System.delete_env("SHODDY_DOC_HOSTS")
      iex> Shoddy.Env.list("SHODDY_DOC_HOSTS", default: ["localhost"])
      ["localhost"]
  """
  @spec list(String.t(), keyword()) :: [String.t()] | default when default: any()
  def list(name, opts \\ []) when is_binary(name) and is_list(opts) do
    opts = Keyword.validate!(opts, [:default, separator: ",", hint: nil])
    separator = opts |> Keyword.fetch!(:separator) |> separator!()

    read(name, opts, fn text ->
      case Strings.split_trim(text, separator) do
        [] -> :absent
        values -> {:ok, values}
      end
    end)
  end

  defp separator!(separator) when is_binary(separator) or is_list(separator), do: separator

  defp separator!(other), do: Shoddy.Option.invalid!(:separator, "a string or a list of strings", other)

  @doc """
  Reads a URL with a scheme and a host from an environment variable.

  The function checks the trimmed value with `Shoddy.Parse.uri/2`, and it
  returns the trimmed value as a string. Thus the result can go directly
  into the configuration, for example as the `:url` of an Ecto repository.

  The message for a wrong value does not contain the value. A URL often
  contains a password, and a message can go into a log. The message tells
  the reason, such as `:no_scheme`, and the permitted schemes.

  ## Options

    * `:default` - The value for an absent or blank variable. Without this
      option, the function raises an exception for such a variable.

    * `:schemes` - The list of the permitted schemes, as for
      `Shoddy.Parse.uri/2`. The default is `nil`, which permits each scheme.

    * `:hint` - A text for the end of the message of an exception for the
      variable. The default is `nil`, which adds no hint.

  This function raises `ArgumentError` for a value without a scheme or a
  host, and for a scheme that is not permitted. It also raises
  `ArgumentError` for an unknown option, for a `:schemes` that is not a
  list of strings or `nil`, and for a `:hint` that is not a string or `nil`.

  ## Examples

      iex> System.put_env("SHODDY_DOC_DATABASE_URL", "ecto://user:secret@db.example.com/app\\n")
      iex> Shoddy.Env.uri("SHODDY_DOC_DATABASE_URL", schemes: ["ecto", "postgres"])
      "ecto://user:secret@db.example.com/app"

      iex> System.put_env("SHODDY_DOC_DATABASE_URL", "db.example.com")
      iex> Shoddy.Env.uri("SHODDY_DOC_DATABASE_URL")
      ** (ArgumentError) invalid value for the environment variable "SHODDY_DOC_DATABASE_URL" (:no_scheme)

      iex> System.put_env("SHODDY_DOC_DATABASE_URL", "mysql://user:secret@db.example.com/app")
      iex> Shoddy.Env.uri("SHODDY_DOC_DATABASE_URL", schemes: ["ecto", "postgres"])
      ** (ArgumentError) invalid value for the environment variable "SHODDY_DOC_DATABASE_URL" (:scheme_not_allowed), expected one of: "ecto", "postgres"
  """
  @spec uri(String.t(), keyword()) :: String.t() | default when default: any()
  def uri(name, opts \\ []) when is_binary(name) and is_list(opts) do
    opts = Keyword.validate!(opts, [:default, schemes: nil, hint: nil])
    schemes = Keyword.fetch!(opts, :schemes)
    # Parse.uri/2 checks its options first. This call thus raises for a wrong
    # option also if the variable is absent.
    Parse.uri("", schemes: schemes)

    read(name, opts, fn
      "" -> :absent
      text -> {:ok, check_uri!(text, name, schemes, opts)}
    end)
  end

  # This function raises the error itself. The message of value! contains
  # the value, and a URL can contain a password.
  defp check_uri!(text, name, schemes, opts) do
    case Parse.uri(text, schemes: schemes) do
      {:ok, _uri} ->
        text

      {:error, reason} ->
        raise ArgumentError,
              message(
                "invalid value for the environment variable #{inspect(name)} (#{inspect(reason)})" <>
                  schemes_details(reason, schemes),
                Keyword.fetch!(opts, :hint)
              )
    end
  end

  defp schemes_details(:scheme_not_allowed, schemes),
    do: ", expected one of: " <> Enum.map_join(schemes, ", ", &inspect/1)

  defp schemes_details(_reason, _schemes), do: ""
end
