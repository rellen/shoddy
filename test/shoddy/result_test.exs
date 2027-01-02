defmodule Shoddy.ResultTest do
  use ExUnit.Case, async: true

  import Shoddy.Result

  doctest Shoddy.Result

  # Guards

  describe "is_ok/1" do
    test "matches {:ok, value}" do
      assert is_ok({:ok, 42})
    end

    test "matches a bare :ok" do
      assert is_ok(:ok)
    end

    test "does not match {:error, reason}" do
      refute is_ok({:error, :fail})
    end

    test "does not match a bare :error" do
      refute is_ok(:error)
    end

    test "does not match a value that is not a result" do
      refute is_ok(:something)
      refute is_ok(42)
      refute is_ok({:ok, 1, 2})
    end

    test "operates in a guard clause" do
      result = fn
        x when is_ok(x) -> :matched_ok
        _ -> :no_match
      end

      assert result.({:ok, 1}) == :matched_ok
      assert result.(:ok) == :matched_ok
      assert result.({:error, :fail}) == :no_match
    end
  end

  describe "is_error/1" do
    test "matches {:error, reason}" do
      assert is_error({:error, :not_found})
    end

    test "matches a bare :error" do
      assert is_error(:error)
    end

    test "does not match {:ok, value}" do
      refute is_error({:ok, 42})
    end

    test "does not match a bare :ok" do
      refute is_error(:ok)
    end

    test "does not match a value that is not a result" do
      refute is_error(:something)
      refute is_error(42)
      refute is_error({:error, 1, 2})
    end

    test "operates in a guard clause" do
      result = fn
        x when is_error(x) -> :matched_error
        _ -> :no_match
      end

      assert result.({:error, :fail}) == :matched_error
      assert result.(:error) == :matched_error
      assert result.({:ok, 1}) == :no_match
    end
  end

  # Predicates

  describe "ok?/1" do
    test "returns true for {:ok, value}" do
      assert ok?({:ok, 42})
    end

    test "returns true for a bare :ok" do
      assert ok?(:ok)
    end

    test "returns false for {:error, reason}" do
      refute ok?({:error, :fail})
    end

    test "returns false for a bare :error" do
      refute ok?(:error)
    end

    test "returns false for a value that is not a result" do
      refute ok?(:something)
      refute ok?(42)
    end
  end

  describe "error?/1" do
    test "returns true for {:error, reason}" do
      assert error?({:error, :not_found})
    end

    test "returns true for a bare :error" do
      assert error?(:error)
    end

    test "returns false for {:ok, value}" do
      refute error?({:ok, 42})
    end

    test "returns false for a bare :ok" do
      refute error?(:ok)
    end

    test "returns false for a value that is not a result" do
      refute error?(:something)
      refute error?(42)
    end
  end

  # Core operations

  describe "map_ok/2" do
    test "transforms the value in an ok tuple" do
      assert map_ok({:ok, 3}, &(&1 * 2)) == {:ok, 6}
    end

    test "returns an error with no change" do
      assert map_ok({:error, :fail}, &(&1 * 2)) == {:error, :fail}
    end

    test "transforms a nil value" do
      assert map_ok({:ok, nil}, &is_nil/1) == {:ok, true}
    end

    test "returns a bare :ok with no change" do
      assert map_ok(:ok, &(&1 * 2)) == :ok
    end

    test "returns a bare :error with no change" do
      assert map_ok(:error, &(&1 * 2)) == :error
    end

    test "operates in a pipeline" do
      result =
        {:ok, "hello"}
        |> map_ok(&String.upcase/1)
        |> map_ok(&String.reverse/1)

      assert result == {:ok, "OLLEH"}
    end

    test "stops the pipeline at the first error" do
      result =
        {:error, :fail}
        |> map_ok(&(&1 + 1))
        |> map_ok(&(&1 * 2))

      assert result == {:error, :fail}
    end
  end

  describe "map_error/2" do
    test "transforms the reason in an error tuple" do
      assert map_error({:error, :not_found}, &to_string/1) == {:error, "not_found"}
    end

    test "returns an ok result with no change" do
      assert map_error({:ok, 42}, &to_string/1) == {:ok, 42}
    end

    test "returns a bare :error with no change" do
      assert map_error(:error, &to_string/1) == :error
    end

    test "returns a bare :ok with no change" do
      assert map_error(:ok, &to_string/1) == :ok
    end
  end

  describe "then_ok/2" do
    test "chains operations that succeed" do
      assert then_ok({:ok, 1}, fn x -> {:ok, x + 1} end) == {:ok, 2}
    end

    test "returns the error from the function" do
      assert then_ok({:ok, 1}, fn _ -> {:error, :boom} end) == {:error, :boom}
    end

    test "returns an error with no change and does not call the function" do
      assert then_ok({:error, :fail}, fn _ -> raise "then_ok must not call this function" end) ==
               {:error, :fail}
    end

    test "returns a bare :ok with no change" do
      assert then_ok(:ok, fn _ -> {:ok, 42} end) == :ok
    end

    test "returns a bare :error with no change" do
      assert then_ok(:error, fn _ -> raise "then_ok must not call this function" end) == :error
    end

    test "does not enforce the return type of the function" do
      # The function must return a result tuple, but Shoddy.Result does not
      # enforce that.
      assert then_ok({:ok, 1}, fn x -> x + 1 end) == 2
    end

    test "chains two operations that can fail" do
      result =
        {:ok, "42"}
        |> then_ok(fn s ->
          case Integer.parse(s) do
            {n, ""} -> {:ok, n}
            _ -> {:error, :bad_integer}
          end
        end)
        |> then_ok(fn n ->
          if n > 0, do: {:ok, n * 2}, else: {:error, :not_positive}
        end)

      assert result == {:ok, 84}
    end
  end

  describe "after_ok/2" do
    test "calls the function after :ok and after an ok tuple" do
      assert after_ok(:ok, fn -> {:ok, :next} end) == {:ok, :next}
      assert after_ok({:ok, :ignored}, fn -> :ok end) == :ok
      assert after_ok({:ok, 1}, fn -> {:error, :later} end) == {:error, :later}
    end

    test "returns an error with no change, and does not call the function" do
      fail = fn -> flunk("the function must not run") end
      assert after_ok({:error, :bad}, fail) == {:error, :bad}
      assert after_ok(:error, fail) == :error
    end

    test "raises FunctionClauseError for a value that is not a result or a function of the wrong arity" do
      for args <- [[42, fn -> :ok end], [:ok, fn _ -> :ok end], [{:ok, 1}, nil]] do
        error = assert_raise FunctionClauseError, fn -> apply(&after_ok/2, args) end
        assert {error.module, error.function} == {Shoddy.Result, :after_ok}
      end
    end
  end

  describe "then_keep/2" do
    test "returns the value before the step for each ok result of the step" do
      for step_result <- [:ok, {:ok, :other}] do
        assert then_keep({:ok, :order}, fn :order -> step_result end) == {:ok, :order}
      end
    end

    test "returns the error of the step with no change" do
      assert then_keep({:ok, 1}, fn _ -> {:error, :full} end) == {:error, :full}
      assert then_keep({:ok, 1}, fn _ -> :error end) == :error
    end

    test "returns :ok and each error with no change, and does not call the function" do
      fail = fn _value -> flunk("the function must not run") end

      for result <- [:ok, :error, {:error, :bad}] do
        assert then_keep(result, fail) == result
      end
    end

    test "raises ArgumentError for a return value of the step that is not a result" do
      assert_raise ArgumentError, ~r/expected a result, got: :done/, fn -> then_keep({:ok, 1}, fn _ -> :done end) end
    end

    for {name, args} <- [
          {"a value that is not a result", [42, &Function.identity/1]},
          {"a step that is not a function", [{:ok, 1}, 42]},
          {"a step that is a function of arity 0", [{:ok, 1}, &DateTime.utc_now/0]}
        ] do
      test "raises FunctionClauseError for #{name}" do
        error = assert_raise FunctionClauseError, fn -> apply(&then_keep/2, unquote(Macro.escape(args))) end
        assert {error.module, error.function} == {Shoddy.Result, :then_keep}
      end
    end
  end

  describe "recover/2" do
    test "calls the function with an error tuple as it is" do
      assert recover({:error, :miss}, fn error -> {:ok, error} end) == {:ok, {:error, :miss}}
    end

    test "calls the function with a bare :error as it is" do
      assert recover(:error, fn error -> {:ok, error} end) == {:ok, :error}
    end

    test "keeps the shape of an error that the function returns with no change" do
      pass_through = fn
        {:error, :miss} -> {:ok, :default}
        error -> error
      end

      assert recover(:error, pass_through) == :error
      assert recover({:error, :other}, pass_through) == {:error, :other}
    end

    test "returns the result of the function with no change" do
      assert recover({:error, :miss}, fn _error -> {:error, :other} end) == {:error, :other}
      assert recover({:error, :miss}, fn _error -> :ok end) == :ok
    end

    test "returns an ok result with no change and does not call the function" do
      on_error = fn _error -> send(self(), :called) end

      assert recover({:ok, 1}, on_error) == {:ok, 1}
      assert recover(:ok, on_error) == :ok
      refute_received :called
    end

    test "raises FunctionClauseError for a function that is not of arity 1" do
      assert_raise FunctionClauseError, fn -> apply(&recover/2, [{:error, :miss}, fn -> {:ok, 1} end]) end
    end
  end

  describe "unwrap!/1" do
    test "extracts the value from an ok tuple" do
      assert unwrap!({:ok, 42}) == 42
    end

    test "extracts nil from {:ok, nil}" do
      assert unwrap!({:ok, nil}) == nil
    end

    test "returns nil for a bare :ok" do
      assert unwrap!(:ok) == nil
    end

    test "raises ArgumentError for an error tuple" do
      assert_raise ArgumentError, ~r/unwrap! called on error result: :fail/, fn ->
        unwrap!({:error, :fail})
      end
    end

    test "raises ArgumentError for a bare :error" do
      assert_raise ArgumentError, ~r/unwrap! called on error result: nil/, fn ->
        unwrap!(:error)
      end
    end
  end

  describe "unwrap!/2" do
    test "returns the value of an ok result and does not call the function" do
      fail = fn _reason -> flunk("the function must not run") end

      assert unwrap!({:ok, 42}, "message") == 42
      assert unwrap!({:ok, nil}, fail) == nil
      assert unwrap!(:ok, "message") == nil
      assert unwrap!(:ok, fail) == nil
    end

    test "raises ArgumentError with the string, a colon and the inspected reason" do
      assert_raise ArgumentError, ~s[cannot load: {:enoent, "a.txt"}], fn ->
        unwrap!({:error, {:enoent, "a.txt"}}, "cannot load")
      end

      assert_raise ArgumentError, "cannot load: nil", fn -> unwrap!(:error, "cannot load") end
    end

    test "gives the message of an exception that is the reason" do
      assert_raise ArgumentError, "cannot load: boom", fn ->
        unwrap!({:error, RuntimeError.exception("boom")}, "cannot load")
      end
    end

    test "raises ArgumentError with the return value of the function" do
      assert_raise ArgumentError, "no file a.txt", fn ->
        unwrap!({:error, "a.txt"}, &"no file #{&1}")
      end

      assert_raise ArgumentError, "reason: nil", fn -> unwrap!(:error, &"reason: #{inspect(&1)}") end
    end

    test "raises ArgumentError if the function does not return a string" do
      assert_raise ArgumentError, ~r/must return a string, got: :oops/, fn ->
        unwrap!({:error, :fail}, fn _reason -> :oops end)
      end
    end

    for {name, args} <- [
          {"an ok tuple and an atom as the message", [{:ok, 1}, :message]},
          {"a bare :ok and an atom as the message", [:ok, :message]},
          {"an error tuple and a message function of arity 0", [{:error, :fail}, &DateTime.utc_now/0]},
          {"an error tuple and nil as the message", [{:error, :fail}, nil]},
          {"a value that is not a result", [42, "x"]}
        ] do
      test "raises FunctionClauseError for #{name}" do
        error = assert_raise FunctionClauseError, fn -> apply(&unwrap!/2, unquote(Macro.escape(args))) end
        assert {error.module, error.function} == {Shoddy.Result, :unwrap!}
      end
    end
  end

  describe "unwrap/2" do
    test "extracts the value from an ok tuple" do
      assert unwrap({:ok, 42}, 0) == 42
    end

    test "returns the default for an error tuple" do
      assert unwrap({:error, :fail}, 0) == 0
    end

    test "returns nil for {:ok, nil}, and not the default" do
      assert unwrap({:ok, nil}, :default) == nil
    end

    test "returns nil for a bare :ok" do
      assert unwrap(:ok, 0) == nil
    end

    test "returns the default for a bare :error" do
      assert unwrap(:error, 0) == 0
    end
  end

  # Conversion helpers

  describe "flatten/1" do
    test "flattens an ok tuple that contains an ok tuple" do
      assert flatten({:ok, {:ok, 42}}) == {:ok, 42}
    end

    test "flattens an ok tuple that contains an error tuple" do
      assert flatten({:ok, {:error, :fail}}) == {:error, :fail}
    end

    test "flattens an ok tuple that contains a bare :ok" do
      assert flatten({:ok, :ok}) == :ok
    end

    test "flattens an ok tuple that contains a bare :error" do
      assert flatten({:ok, :error}) == :error
    end

    test "flattens one level only" do
      assert flatten({:ok, {:ok, {:ok, 42}}}) == {:ok, {:ok, 42}}
    end

    test "does not change an ok tuple that contains no result" do
      assert flatten({:ok, 42}) == {:ok, 42}
    end

    test "does not change an error" do
      assert flatten({:error, :fail}) == {:error, :fail}
    end

    test "returns a bare :ok with no change" do
      assert flatten(:ok) == :ok
    end

    test "returns a bare :error with no change" do
      assert flatten(:error) == :error
    end

    test "returns a value that is not a result with no change" do
      assert flatten(42) == 42
      assert flatten(:something) == :something
    end
  end

  describe "normalize/1" do
    test "keeps the value and the third element of an ok tuple" do
      assert normalize({:ok, :record, [:notification]}) == {:ok, {:record, [:notification]}}
      assert normalize({:ok, nil, nil}) == {:ok, {nil, nil}}
    end

    test "puts the two parts of a reason into one tuple" do
      assert normalize({:error, :email, "is not valid"}) == {:error, {:email, "is not valid"}}
    end

    test "returns each of the four forms of a result with no change" do
      for result <- [:ok, {:ok, 1}, :error, {:error, :bad}] do
        assert normalize(result) == result
      end
    end

    test "raises ArgumentError for another value" do
      for value <- [42, nil, {:ok}, {:ok, 1, 2, 3}, {:other, 1, 2}, {:error, 1, 2, 3}] do
        assert_raise ArgumentError, ~r/expected a result or a tuple of three elements, got: /, fn ->
          apply(&normalize/1, [value])
        end
      end
    end
  end

  describe "from_nil/2" do
    test "puts a value that is not nil into an ok tuple" do
      assert from_nil(42, :not_found) == {:ok, 42}
    end

    test "converts nil into an error tuple" do
      assert from_nil(nil, :not_found) == {:error, :not_found}
    end

    test "accepts false as a value that is not nil" do
      assert from_nil(false, :not_found) == {:ok, false}
    end

    test "accepts nil as the error reason" do
      assert from_nil(nil, nil) == {:error, nil}
    end

    test "operates together with Map.get" do
      assert Map.new(a: 1) |> Map.get(:b) |> from_nil(:missing) == {:error, :missing}
      assert Map.get(%{a: 1}, :a) |> from_nil(:missing) == {:ok, 1}
    end
  end

  describe "ensure/3" do
    test "returns an ok tuple if the predicate returns a truthy value" do
      assert ensure(36, &(&1 >= 18), :too_young) == {:ok, 36}
      assert ensure(36, fn _ -> :yes end, :too_young) == {:ok, 36}
    end

    test "returns an error tuple if the predicate returns nil or false" do
      assert ensure(12, &(&1 >= 18), :too_young) == {:error, :too_young}
      assert ensure(12, fn _ -> nil end, :too_young) == {:error, :too_young}
    end

    test "accepts a predicate of arity 0" do
      assert ensure(:delete, fn -> true end, :forbidden) == {:ok, :delete}
      assert ensure(:delete, fn -> false end, :forbidden) == {:error, :forbidden}
    end

    test "accepts nil and a result as the value" do
      assert ensure(nil, &is_nil/1, :present) == {:ok, nil}
      assert ensure({:error, :x}, fn _ -> true end, :unused) == {:ok, {:error, :x}}
    end

    test "raises FunctionClauseError for a predicate of another arity" do
      assert_raise FunctionClauseError, fn -> apply(&ensure/3, [1, fn _, _ -> true end, :r]) end
    end
  end

  describe "find_error/3" do
    test "returns :ok if no element is bad, also for an empty enumerable" do
      assert find_error([1, 2], &(&1 < 0), & &1) == :ok
      assert find_error([], fn _ -> true end, & &1) == :ok
    end

    test "returns the reason of the first bad element" do
      assert find_error([1, -2, -3], &(&1 < 0), &{:negative, &1}) == {:error, {:negative, -2}}
    end

    test "accepts a truthy value from the check and treats nil as good" do
      assert find_error([:a, :b], &(&1 == :b && :yes), & &1) == {:error, :b}
      assert find_error([:a], fn _ -> nil end, & &1) == :ok
    end

    test "finds a bad element that is nil or false" do
      assert find_error([1, nil], &is_nil/1, &{:bad, &1}) == {:error, {:bad, nil}}
      assert find_error([1, false], &(&1 == false), &{:bad, &1}) == {:error, {:bad, false}}
    end

    test "calls the reason function only for the first bad element" do
      parent = self()

      reason = fn element ->
        send(parent, {:reason, element})
        element
      end

      assert find_error([1, -1, -2], &(&1 < 0), reason) == {:error, -1}
      assert_received {:reason, -1}
      refute_received {:reason, -2}
    end

    test "stops at the first bad element of a stream" do
      stream = Stream.iterate(1, &(&1 + 1))
      assert find_error(stream, &(&1 > 3), & &1) == {:error, 4}
    end

    test "accepts a map, and gives each pair to the check" do
      assert find_error(%{a: 1}, fn {_key, value} -> value > 0 end, fn {key, _value} -> key end) == {:error, :a}
    end

    test "raises FunctionClauseError for a function of the wrong arity" do
      for args <- [[[1], fn -> true end, & &1], [[1], & &1, fn -> :r end], [[1], nil, & &1]] do
        error = assert_raise FunctionClauseError, fn -> apply(&find_error/3, args) end
        assert {error.module, error.function} == {Shoddy.Result, :find_error}
      end
    end

    test "raises Protocol.UndefinedError for a first argument that is not enumerable" do
      assert_raise Protocol.UndefinedError, fn -> find_error(42, & &1, & &1) end
    end
  end

  describe "ok_if/2" do
    test "returns :ok for a truthy condition, also 0 and an empty string" do
      for condition <- [true, 0, "", [], :yes] do
        assert ok_if(condition, :reason) == :ok
      end
    end

    test "returns the reason in an error tuple for nil and false" do
      assert ok_if(false, :reason) == {:error, :reason}
      assert ok_if(nil, nil) == {:error, nil}
    end

    test "calls a reason function of arity 0 only for a falsy condition" do
      assert ok_if(false, fn -> :built end) == {:error, :built}
      assert ok_if(true, fn -> flunk("the function must not run") end) == :ok
    end

    test "puts a function of another arity into the error tuple with no call" do
      reason = fn _x -> :never end
      assert ok_if(false, reason) == {:error, reason}
    end
  end

  describe "from_errors/2" do
    test "calls the function and returns its value for an empty list" do
      assert from_errors([], fn -> :built end) == {:ok, :built}
      assert from_errors([], fn -> nil end) == {:ok, nil}
    end

    test "returns the errors and does not call the function for a list that is not empty" do
      assert from_errors([:a, :b], fn -> flunk("the function must not run") end) == {:error, [:a, :b]}
      assert from_errors([nil], fn -> :built end) == {:error, [nil]}
    end

    test "raises FunctionClauseError for a value that is not a list or a function of the wrong arity" do
      for args <- [[nil, fn -> :x end], [%{}, fn -> :x end], [[], fn _ -> :x end], [[], :value]] do
        error = assert_raise FunctionClauseError, fn -> apply(&from_errors/2, args) end
        assert {error.module, error.function} == {Shoddy.Result, :from_errors}
      end
    end
  end

  describe "ignore/1" do
    test "discards the value from an ok tuple" do
      assert ignore({:ok, 42}) == :ok
    end

    test "returns a bare :ok with no change" do
      assert ignore(:ok) == :ok
    end

    test "returns an error tuple with no change" do
      assert ignore({:error, :fail}) == {:error, :fail}
    end

    test "returns a bare :error with no change" do
      assert ignore(:error) == :error
    end
  end

  describe "tap_ok/2" do
    test "calls the function for its side effect and returns the result" do
      assert tap_ok({:ok, 42}, fn val -> send(self(), {:got, val}) end) == {:ok, 42}
      assert_received {:got, 42}
    end

    test "does not call the function for an error" do
      assert tap_ok({:error, :fail}, fn _ -> send(self(), :called) end) == {:error, :fail}
      refute_received :called
    end

    test "returns a bare :ok and does not call the function" do
      assert tap_ok(:ok, fn _ -> send(self(), :called) end) == :ok
      refute_received :called
    end

    test "returns a bare :error and does not call the function" do
      assert tap_ok(:error, fn _ -> send(self(), :called) end) == :error
      refute_received :called
    end
  end

  describe "tap_error/2" do
    test "calls the function for its side effect and returns the result" do
      assert tap_error({:error, :fail}, fn reason -> send(self(), {:err, reason}) end) ==
               {:error, :fail}

      assert_received {:err, :fail}
    end

    test "does not call the function for an ok result" do
      assert tap_error({:ok, 42}, fn _ -> send(self(), :called) end) == {:ok, 42}
      refute_received :called
    end

    test "returns a bare :error and does not call the function" do
      assert tap_error(:error, fn _ -> send(self(), :called) end) == :error
      refute_received :called
    end

    test "returns a bare :ok and does not call the function" do
      assert tap_error(:ok, fn _ -> send(self(), :called) end) == :ok
      refute_received :called
    end
  end

  # Lists of results

  describe "collect/1" do
    test "returns an empty list in an ok tuple for an empty list" do
      assert collect([]) == {:ok, []}
    end

    test "returns the values in the order of the input" do
      assert collect([{:ok, 3}, {:ok, 1}, {:ok, 2}]) == {:ok, [3, 1, 2]}
    end

    test "puts nil into the list for a bare :ok" do
      assert collect([:ok, {:ok, 1}]) == {:ok, [nil, 1]}
    end

    test "returns the first error tuple with no change" do
      assert collect([{:ok, 1}, {:error, :first}, {:error, :second}]) == {:error, :first}
    end

    test "returns a bare :error with no change" do
      assert collect([{:ok, 1}, :error, {:error, :second}]) == :error
    end

    test "does not examine an element after the first error" do
      assert apply(&collect/1, [[{:error, :first}, 42]]) == {:error, :first}
    end

    test "raises FunctionClauseError for an element that is not a result" do
      assert_raise FunctionClauseError, fn -> apply(&collect/1, [[{:ok, 1}, 42]]) end
    end

    test "accepts a stream" do
      assert collect(Stream.map([1, 2], &{:ok, &1})) == {:ok, [1, 2]}
      assert collect(Stream.map([1, 2], &{:error, &1})) == {:error, 1}
    end

    test "accepts a stream that is a function" do
      assert collect(Stream.repeatedly(fn -> {:error, :bad} end)) == {:error, :bad}

      assert collect(
               Stream.unfold(3, fn
                 0 -> nil
                 n -> {{:ok, n}, n - 1}
               end)
             ) == {:ok, [3, 2, 1]}
    end

    test "accepts another struct that implements Enumerable" do
      assert collect(MapSet.new([{:ok, 1}])) == {:ok, [1]}
    end

    test "reads no element of a stream after the first error" do
      results =
        Stream.map([{:ok, 1}, {:error, :bad}, :boom], fn
          :boom -> flunk("the stream computed an element after the first error")
          result -> result
        end)

      assert collect(results) == {:error, :bad}
    end

    test "stops at the first error of an infinite stream" do
      results = Stream.concat([{:ok, 1}, {:error, :bad}], Stream.repeatedly(fn -> {:ok, 0} end))

      assert collect(results) == {:error, :bad}
    end

    test "raises FunctionClauseError for an argument that is not a list, a stream or a struct" do
      assert_raise FunctionClauseError, fn -> apply(&collect/1, [{:ok, 1}]) end
      assert_raise FunctionClauseError, fn -> apply(&collect/1, [42]) end
      assert_raise FunctionClauseError, fn -> apply(&collect/1, [nil]) end
      assert_raise FunctionClauseError, fn -> apply(&collect/1, [fn x -> x end]) end
    end

    test "raises FunctionClauseError for a map" do
      assert_raise FunctionClauseError, fn -> apply(&collect/1, [%{ok: 1}]) end
    end
  end

  describe "collect/2 with the option :on_error" do
    @results [{:ok, 1}, {:error, :first}, :ok, :error, {:ok, 5}]

    test ":halt returns the first error, as the default does" do
      assert collect(@results, on_error: :halt) == {:error, :first}
      assert collect(@results, on_error: :halt) == collect(@results)
    end

    test ":skip returns the values of the ok elements" do
      assert collect(@results, on_error: :skip) == {:ok, [1, nil, 5]}
    end

    test ":skip returns an empty list in an ok tuple if each element is an error" do
      assert collect([:error, {:error, :x}], on_error: :skip) == {:ok, []}
    end

    test ":accumulate returns the reason of each error, and nil for a bare :error" do
      assert collect(@results, on_error: :accumulate) == {:error, [:first, nil]}
    end

    test ":accumulate returns the values if there is no error" do
      assert collect([{:ok, 1}, :ok], on_error: :accumulate) == {:ok, [1, nil]}
    end

    test ":accumulate examines each element, also after an error" do
      assert_raise FunctionClauseError, fn ->
        apply(&collect/2, [[{:error, :first}, 42], [on_error: :accumulate]])
      end
    end

    test "a function receives each error with no change" do
      on_error = fn error ->
        send(self(), {:received, error})
        :skip
      end

      collect(@results, on_error: on_error)

      assert_received {:received, {:error, :first}}
      assert_received {:received, :error}
    end

    test "a function can put a value into the list for an error" do
      assert collect(@results, on_error: fn _error -> {:cont, 0} end) == {:ok, [1, 0, nil, 0, 5]}
    end

    test "a function can skip an error" do
      assert collect(@results, on_error: fn _error -> :skip end) == {:ok, [1, nil, 5]}
    end

    test "a function can stop the list with a different error" do
      assert collect(@results, on_error: fn _error -> {:halt, {:error, :changed}} end) ==
               {:error, :changed}
    end

    test "a function can stop the list with a bare :error" do
      assert collect(@results, on_error: fn _error -> {:halt, :error} end) == :error
    end

    test "the stream does not call a function after it stops the list" do
      on_error = fn error ->
        send(self(), {:received, error})
        {:halt, error}
      end

      collect(@results, on_error: on_error)

      assert_received {:received, {:error, :first}}
      refute_received {:received, :error}
    end

    test "raises ArgumentError if the function stops the list with a value that is not an error" do
      assert_raise ArgumentError, ~r/invalid return value of the :on_error function/, fn ->
        collect(@results, on_error: fn _error -> {:halt, {:ok, 1}} end)
      end
    end

    test "raises ArgumentError if the function returns an unknown value" do
      message =
        "invalid return value of the :on_error function: expected {:cont, value}, " <>
          ":skip or {:halt, error}, got: :ignore"

      assert_raise ArgumentError, message, fn ->
        collect(@results, on_error: fn _error -> :ignore end)
      end
    end

    test "raises ArgumentError for an unknown value of the option" do
      assert_raise ArgumentError, ~r/invalid value for :on_error option/, fn ->
        collect(@results, on_error: :continue)
      end
    end

    test "raises ArgumentError for a function of the wrong arity" do
      assert_raise ArgumentError, ~r/invalid value for :on_error option/, fn ->
        collect(@results, on_error: fn -> :skip end)
      end
    end

    test "raises ArgumentError for an unknown option" do
      assert_raise ArgumentError, fn -> collect(@results, on_errors: :skip) end
    end
  end

  # The moduledoc states that most functions raise FunctionClauseError for an
  # input that is not a result. The tests below examine that rule. Without
  # them, no test fails if a change adds a clause that accepts every input.
  #
  # Each test below calls a function through apply/2. The compiler examines
  # the type of each argument at a direct call. It reports a type violation
  # for an argument that no clause of the function accepts. Each test here
  # must pass such an argument, because each test examines the behaviour at
  # run time. The compiler does not examine the arguments of apply/2, and it
  # thus reports no violation. The capture of the function lets the compiler
  # check that the function exists with that arity.
  describe "the contract for an input that is not a result" do
    test "map_ok/2 raises FunctionClauseError" do
      assert_raise FunctionClauseError, fn -> apply(&map_ok/2, [42, &Function.identity/1]) end
    end

    test "map_error/2 raises FunctionClauseError" do
      assert_raise FunctionClauseError, fn -> apply(&map_error/2, [42, &Function.identity/1]) end
    end

    test "then_ok/2 raises FunctionClauseError" do
      assert_raise FunctionClauseError, fn -> apply(&then_ok/2, [42, &{:ok, &1}]) end
    end

    test "unwrap!/1 raises FunctionClauseError" do
      assert_raise FunctionClauseError, fn -> apply(&unwrap!/1, [42]) end
    end

    test "unwrap/2 raises FunctionClauseError" do
      assert_raise FunctionClauseError, fn -> apply(&unwrap/2, [42, :default]) end
    end

    test "ignore/1 raises FunctionClauseError" do
      assert_raise FunctionClauseError, fn -> apply(&ignore/1, [42]) end
    end

    test "tap_ok/2 raises FunctionClauseError" do
      assert_raise FunctionClauseError, fn -> apply(&tap_ok/2, [42, &Function.identity/1]) end
    end

    test "tap_error/2 raises FunctionClauseError" do
      assert_raise FunctionClauseError, fn -> apply(&tap_error/2, [42, &Function.identity/1]) end
    end

    test "recover/2 raises FunctionClauseError" do
      assert_raise FunctionClauseError, fn -> apply(&recover/2, [42, &{:ok, &1}]) end
    end
  end

  describe "reduce_ok/3" do
    test "gives the new accumulator of each step to the next step" do
      assert reduce_ok([:a, :b, :c], [], fn x, acc -> {:ok, [x | acc]} end) == {:ok, [:c, :b, :a]}
    end

    test "uses nil as the new accumulator for a bare :ok" do
      assert reduce_ok([1], :start, fn _x, _acc -> :ok end) == {:ok, nil}
      assert reduce_ok([1, 2], :start, fn _x, acc -> {:ok, {acc}} end) == {:ok, {{:start}}}

      assert reduce_ok([1, 2], :start, fn
               1, _acc -> :ok
               2, acc -> {:ok, acc}
             end) == {:ok, nil}
    end

    test "returns the error with no change, also a bare :error" do
      assert reduce_ok([1], 0, fn _x, _acc -> {:error, :bad} end) == {:error, :bad}
      assert reduce_ok([1], 0, fn _x, _acc -> :error end) == :error
    end

    test "calls the function for no element after the first error" do
      result =
        reduce_ok([1, 2, 3], 0, fn x, acc ->
          send(self(), {:called, x})
          if x == 2, do: {:error, :two}, else: {:ok, acc + x}
        end)

      assert result == {:error, :two}
      assert_received {:called, 1}
      assert_received {:called, 2}
      refute_received {:called, 3}
    end

    test "stops an infinite stream at the first error" do
      stream = Stream.iterate(1, &(&1 + 1))

      assert reduce_ok(stream, 0, fn x, acc -> if x > 3, do: {:error, acc}, else: {:ok, acc + x} end) ==
               {:error, 6}
    end

    test "accepts a map and a range" do
      assert reduce_ok(%{a: 1}, [], fn pair, acc -> {:ok, [pair | acc]} end) == {:ok, [a: 1]}
      assert reduce_ok(1..4, 0, fn x, acc -> {:ok, acc + x} end) == {:ok, 10}
    end

    test "raises ArgumentError if the function returns a value that is not a result" do
      assert_raise ArgumentError, ~r/expected a result, got: 1/, fn ->
        reduce_ok([1], 0, fn x, acc -> x + acc end)
      end
    end

    test "raises FunctionClauseError for a function of the wrong arity" do
      assert_raise FunctionClauseError, fn -> apply(&reduce_ok/3, [[1], 0, fn x -> {:ok, x} end]) end
    end

    test "raises Protocol.UndefinedError for a value that is not enumerable" do
      assert_raise Protocol.UndefinedError, fn -> apply(&reduce_ok/3, [42, 0, fn x, _ -> {:ok, x} end]) end
    end
  end

  describe "traverse/2" do
    test "returns the values in the order of the input, and nil for a bare :ok" do
      assert traverse([1, 2, 3], &{:ok, &1 * 10}) == {:ok, [10, 20, 30]}
      assert traverse([1, 2], fn _ -> :ok end) == {:ok, [nil, nil]}
      assert traverse([], fn _ -> flunk("the function must not run") end) == {:ok, []}
    end

    test "returns the first error with no change, also a bare :error" do
      assert traverse([1, 2, 3], &if(&1 == 1, do: {:ok, &1}, else: {:error, &1})) == {:error, 2}
      assert traverse([1, 2], fn _ -> :error end) == :error
    end

    test "calls the function for no element after the first error" do
      parent = self()

      fun = fn element ->
        send(parent, {:called, element})
        if element == 2, do: {:error, :bad}, else: {:ok, element}
      end

      assert traverse([1, 2, 3], fun) == {:error, :bad}
      assert_received {:called, 2}
      refute_received {:called, 3}
    end

    test "stops at the first error of an infinite stream" do
      assert traverse(Stream.iterate(1, &(&1 + 1)), &if(&1 < 3, do: {:ok, &1}, else: {:error, &1})) == {:error, 3}
    end

    test "raises ArgumentError for a return value that is not a result" do
      assert_raise ArgumentError, ~r/expected a result, got: 42/, fn -> traverse([1], fn _ -> 42 end) end
    end

    test "raises FunctionClauseError for a function of the wrong arity" do
      error = assert_raise FunctionClauseError, fn -> apply(&traverse/2, [[1], fn -> :ok end]) end
      assert {error.module, error.function} == {Shoddy.Result, :traverse}
    end
  end

  describe "each_ok/2" do
    test "returns :ok if each call returns an ok result" do
      assert each_ok([1, 2], fn _ -> :ok end) == :ok
      assert each_ok([1, 2], &{:ok, &1}) == :ok
      assert each_ok([], fn _ -> flunk("the function must not run") end) == :ok
    end

    test "returns the first error with no change, and stops there" do
      parent = self()

      fun = fn element ->
        send(parent, {:called, element})
        if element == 2, do: {:error, :bad}, else: :ok
      end

      assert each_ok([1, 2, 3], fun) == {:error, :bad}
      assert each_ok([1], fn _ -> :error end) == :error
      refute_received {:called, 3}
    end

    test "raises ArgumentError for a return value that is not a result" do
      assert_raise ArgumentError, ~r/expected a result, got: nil/, fn -> each_ok([1], fn _ -> nil end) end
    end

    test "raises FunctionClauseError for a function of the wrong arity" do
      error = assert_raise FunctionClauseError, fn -> apply(&each_ok/2, [[1], fn -> :ok end]) end
      assert {error.module, error.function} == {Shoddy.Result, :each_ok}
    end
  end

  describe "collect_map/1" do
    test "gives nil for a bare :ok and for a bare :error" do
      assert collect_map(%{a: :ok, b: {:ok, 1}}) == {:ok, %{a: nil, b: 1}}
      assert collect_map(%{a: :error, b: {:ok, 1}}) == {:error, %{a: nil}}
    end

    test "returns each error and no value if any value is an error" do
      assert collect_map(%{"a" => {:error, 1}, "b" => {:error, 2}, "c" => {:ok, 3}}) == {:error, %{"a" => 1, "b" => 2}}
    end

    test "keeps a value that is itself a result" do
      assert collect_map(%{a: {:ok, {:error, :inner}}}) == {:ok, %{a: {:error, :inner}}}
    end

    test "raises FunctionClauseError for a value that is not a result" do
      assert_raise FunctionClauseError, fn -> collect_map(%{a: 1}) end
      assert_raise FunctionClauseError, fn -> collect_map(%{a: {:ok, 1, 2}}) end
    end

    test "raises FunctionClauseError from collect_map/1 itself for a struct or a list" do
      for arg <- [%URI{}, [ok: 1]] do
        error = assert_raise FunctionClauseError, fn -> apply(&collect_map/1, [arg]) end
        assert {error.module, error.function} == {Shoddy.Result, :collect_map}
      end
    end
  end

  describe "attempt/2" do
    test "puts the return value into an ok tuple, also a result" do
      assert attempt(fn -> 42 end, rescue: [ArgumentError]) == {:ok, 42}
      assert attempt(fn -> {:error, :x} end, rescue: [ArgumentError]) == {:ok, {:error, :x}}
    end

    test "returns each listed exception as the reason" do
      assert {:error, %KeyError{key: :a}} =
               attempt(fn -> Keyword.fetch!([], :a) end, rescue: [ArgumentError, KeyError])
    end

    test "does not rescue an exception that is not in the list" do
      assert_raise RuntimeError, fn -> attempt(fn -> raise "x" end, rescue: [ArgumentError]) end
    end

    test "returns a listed Erlang error as its exception" do
      assert {:error, %ArgumentError{}} = attempt(fn -> :erlang.error(:badarg) end, rescue: [ArgumentError])
    end

    test "raises an Erlang error that is not in the list again as the original term" do
      assert catch_error(attempt(fn -> :erlang.error(:badarg) end, rescue: [KeyError])) == :badarg
    end

    test "rescues each Erlang error with ErlangError in the list, as a rescue clause does" do
      table = :ets.new(:shoddy_test, [])
      :ets.delete(table)

      funs = [
        fn -> :ets.lookup(table, :key) end,
        fn -> :erlang.error({:badarg, :detail}) end,
        fn -> :erlang.map_get(:key, Process.get(:shoddy_no_key, %{})) end,
        fn -> :erlang.list_to_atom(List.duplicate(?a, 300)) end,
        fn -> Process.get(:shoddy_no_key, :shoddy_no_module).f() end,
        fn -> Process.get(:shoddy_no_key, fn :a -> :a end).(:b) end,
        fn -> System.cmd("/shoddy/no/program", []) end,
        fn -> :erlang.error(:shoddy_reason) end
      ]

      for fun <- funs do
        expected =
          try do
            fun.()
          rescue
            error in ErlangError -> error
          end

        assert attempt(fun, rescue: [ErlangError]) == {:error, expected}
      end
    end

    test "gives the message of a rescue clause for an Erlang error with no exception module" do
      assert {:error, error} = attempt(fn -> System.cmd("/shoddy/no/program", []) end, rescue: [ErlangError])
      assert Exception.message(error) == "Erlang error: :enoent"
    end

    test "does not rescue an exception that Elixir code raises with ErlangError in the list" do
      assert_raise ArgumentError, fn -> attempt(fn -> raise ArgumentError end, rescue: [ErlangError]) end
    end

    test "rescues an ErlangError exception with ErlangError in the list" do
      assert attempt(fn -> raise ErlangError, original: :x end, rescue: [ErlangError]) ==
               {:error, %ErlangError{original: :x}}
    end

    test "keeps the stacktrace of an exception that it does not rescue" do
      {error, [top | _]} =
        try do
          attempt(fn -> Keyword.fetch!([], :a) end, rescue: [ArgumentError])
        rescue
          error in KeyError -> {error, __STACKTRACE__}
        end

      # A new raise in attempt/2 would put attempt/2 at the top of the stacktrace.
      assert %KeyError{} = error
      refute match?({Shoddy.Result, _function, _arity, _location}, top)
    end

    test "does not catch a throw, and does not catch an exit without catch: [:exit]" do
      assert catch_throw(attempt(fn -> throw(:x) end, rescue: [ArgumentError])) == :x
      assert catch_throw(attempt(fn -> throw(:x) end, catch: [:exit])) == :x
      assert catch_exit(attempt(fn -> exit(:x) end, rescue: [ArgumentError])) == :x
    end

    test "converts an exit with catch: [:exit], also an exit with the reason :normal" do
      assert attempt(fn -> exit(:boom) end, catch: [:exit]) == {:error, {:exit, :boom}}
      assert attempt(fn -> exit(:normal) end, catch: [:exit]) == {:error, {:exit, :normal}}
      assert attempt(fn -> :value end, catch: [:exit]) == {:ok, :value}
    end

    test "converts the exit of a GenServer.call/3 that times out" do
      pid = spawn(fn -> Process.sleep(:infinity) end)
      on_exit(fn -> Process.exit(pid, :kill) end)

      assert {:error, {:exit, {:timeout, {GenServer, :call, [^pid, :status, 10]}}}} =
               attempt(fn -> GenServer.call(pid, :status, 10) end, catch: [:exit])
    end

    test "converts the exit of a GenServer.call/3 to a stopped process" do
      pid = spawn(fn -> :ok end)
      ref = Process.monitor(pid)
      assert_receive {:DOWN, ^ref, :process, ^pid, _reason}

      assert {:error, {:exit, {:noproc, _call}}} = attempt(fn -> GenServer.call(pid, :status) end, catch: [:exit])
    end

    test "lets an exception continue with catch: [:exit] alone" do
      assert_raise RuntimeError, "boom", fn -> attempt(fn -> raise "boom" end, catch: [:exit]) end
    end

    test "converts an exception of :rescue and an exit of :catch in one call" do
      opts = [rescue: [KeyError], catch: [:exit]]

      assert {:error, %KeyError{}} = attempt(fn -> Keyword.fetch!([], :a) end, opts)
      assert attempt(fn -> exit(:down) end, opts) == {:error, {:exit, :down}}
    end

    test "keeps the stacktrace of an exit that it does not catch" do
      {reason, [top | _]} =
        try do
          attempt(fn -> exit(:x) end, rescue: [ArgumentError])
        catch
          :exit, reason -> {reason, __STACKTRACE__}
        end

      assert reason == :x
      refute match?({Shoddy.Result, :attempt, _arity, _location}, top)
    end

    test "raises ArgumentError without a module in :rescue and a class in :catch" do
      for opts <- [[], [rescue: []], [catch: []], [rescue: [], catch: []]] do
        assert_raise ArgumentError, ~r/give a non-empty list in the option :rescue, in the option :catch/, fn ->
          attempt(fn -> 1 end, opts)
        end
      end
    end

    test "raises ArgumentError for a wrong :catch option" do
      for value <- [[:throw], [:error], [:exit, :throw], :exit, nil] do
        assert_raise ArgumentError, ~r/invalid value for :catch option: expected a list that contains only :exit/, fn ->
          attempt(fn -> 1 end, catch: value)
        end
      end
    end

    test "raises ArgumentError for a wrong :rescue option" do
      assert_raise ArgumentError, ~r/invalid value for :rescue option: expected a list of exception modules/, fn ->
        attempt(fn -> 1 end, rescue: ArgumentError)
      end

      assert_raise ArgumentError, ~r/Enum in the option :rescue is not an exception module/, fn ->
        attempt(fn -> 1 end, rescue: [Enum])
      end

      assert_raise ArgumentError, ~r/not an exception module/, fn -> attempt(fn -> 1 end, rescue: ["ArgumentError"]) end
      assert_raise ArgumentError, fn -> attempt(fn -> 1 end, rescue: [ArgumentError], catch: [:x]) end
    end

    test "raises FunctionClauseError from attempt/2 itself for a function of the wrong arity" do
      for args <- [[fn _ -> 1 end, [rescue: [ArgumentError]]], [fn -> 1 end, :rescue]] do
        error = assert_raise FunctionClauseError, fn -> apply(&attempt/2, args) end
        assert {error.module, error.function} == {Shoddy.Result, :attempt}
      end
    end
  end

  describe "unwrap_lazy/2" do
    test "does not call the function for an ok result" do
      assert unwrap_lazy(:ok, fn -> send(self(), :called) end) == nil
      refute_received :called
    end

    test "calls the function one time for an error result" do
      assert unwrap_lazy({:error, :x}, fn -> send(self(), :called) end) == :called
      assert_received :called
      refute_received :called
    end

    test "raises FunctionClauseError for a value that is not a result or a function of the wrong arity" do
      assert_raise FunctionClauseError, fn -> apply(&unwrap_lazy/2, [42, fn -> 0 end]) end
      assert_raise FunctionClauseError, fn -> apply(&unwrap_lazy/2, [:error, fn _reason -> 0 end]) end
    end
  end
end
