defmodule Shoddy.DateTimesTest do
  use ExUnit.Case, async: true

  import Shoddy.DateTimes

  doctest Shoddy.DateTimes

  describe "extend_precision/1" do
    test "extends a DateTime that has no fractional part" do
      assert extend_precision(~U[2024-01-01 00:00:00Z]) == ~U[2024-01-01 00:00:00.000000Z]
    end

    test "extends a NaiveDateTime that has no fractional part" do
      assert extend_precision(~N[2024-01-01 00:00:00]) == ~N[2024-01-01 00:00:00.000000]
    end

    test "extends a Time that has no fractional part" do
      assert extend_precision(~T[12:00:00]) == ~T[12:00:00.000000]
    end

    test "keeps the value of the fractional part" do
      assert extend_precision(~U[2024-01-01 00:00:00.123Z]) == ~U[2024-01-01 00:00:00.123000Z]
    end

    test "returns a value with a precision of 6 with no change" do
      value = ~U[2024-01-01 00:00:00.654321Z]
      assert extend_precision(value) == value
    end

    test "does not change the point in time" do
      value = ~U[2024-01-01 00:00:00Z]
      assert DateTime.compare(extend_precision(value), value) == :eq
    end

    test "makes two equal points in time equal for the operator ==" do
      assert extend_precision(~U[2024-01-01 00:00:00Z]) == ~U[2024-01-01 00:00:00.000000Z]
      refute ~U[2024-01-01 00:00:00Z] == ~U[2024-01-01 00:00:00.000000Z]
    end

    test "keeps the time zone of a DateTime" do
      value = ~U[2024-01-01 00:00:00Z]
      extended = extend_precision(value)
      assert extended.time_zone == value.time_zone
      assert extended.utc_offset == value.utc_offset
    end
  end

  describe "the digits after the precision" do
    test "shows those digits, and agrees with Time.add/3" do
      # Elixir does not force these digits to be zero, so this value is correct.
      value = Time.new!(0, 0, 0, {123_456, 3})
      assert Time.to_iso8601(value) == "00:00:00.123"
      assert Time.to_iso8601(extend_precision(value)) == "00:00:00.123456"
      assert extend_precision(value) == Time.add(value, 0, :microsecond)
    end

    test "does not change the point in time" do
      value = DateTime.new!(~D[2024-01-01], Time.new!(0, 0, 0, {123_456, 3}))
      assert DateTime.compare(extend_precision(value), value) == :eq
    end
  end

  describe "extend_precision/2" do
    test "extends to a precision of 3 for :millisecond" do
      assert extend_precision(~U[2024-01-01 00:00:00Z], :millisecond).microsecond == {0, 3}
    end

    test "extends to a precision of 6 for :microsecond" do
      assert extend_precision(~U[2024-01-01 00:00:00Z], :microsecond).microsecond == {0, 6}
    end

    test "never lowers the precision" do
      value = ~U[2024-01-01 00:00:00.123456Z]
      assert extend_precision(value, :millisecond) == value
    end

    test "raises FunctionClauseError for :second, which can never change a value" do
      assert_raise FunctionClauseError, fn -> apply(&extend_precision/2, [~U[2024-01-01 00:00:00Z], :second]) end
    end

    test "raises FunctionClauseError for a precision that is not known" do
      assert_raise FunctionClauseError, fn -> apply(&extend_precision/2, [~U[2024-01-01 00:00:00Z], :nanosecond]) end
    end

    test "raises FunctionClauseError for a Date, which has no fractional part" do
      assert_raise FunctionClauseError, fn -> apply(&extend_precision/2, [~D[2024-01-01], :microsecond]) end
    end

    test "raises FunctionClauseError for a value that is not a time value" do
      assert_raise FunctionClauseError, fn -> apply(&extend_precision/2, [42, :microsecond]) end
    end
  end

  describe "floor/2" do
    test "rounds a DateTime down to the start of a minute, an hour and a day" do
      value = ~U[2024-03-15 12:34:56.789012Z]

      assert floor(value, :minute) == ~U[2024-03-15 12:34:00.000000Z]
      assert floor(value, :hour) == ~U[2024-03-15 12:00:00.000000Z]
      assert floor(value, :day) == ~U[2024-03-15 00:00:00.000000Z]
    end

    test "rounds a NaiveDateTime down to the start of a minute, an hour and a day" do
      value = ~N[2024-03-15 12:34:56.789]

      assert floor(value, :minute) == ~N[2024-03-15 12:34:00.000]
      assert floor(value, :hour) == ~N[2024-03-15 12:00:00.000]
      assert floor(value, :day) == ~N[2024-03-15 00:00:00.000]
    end

    test "rounds a Time down to the start of a minute and an hour" do
      assert floor(~T[12:34:56], :minute) == ~T[12:34:00]
      assert floor(~T[12:34:56], :hour) == ~T[12:00:00]
    end

    test "keeps the precision of the fractional second" do
      assert floor(~U[2024-03-15 12:34:56.7Z], :hour).microsecond == {0, 1}
      assert floor(~U[2024-03-15 12:34:56Z], :hour).microsecond == {0, 0}
    end

    test "returns a value at the start of the unit with no change" do
      value = ~U[2024-03-15 00:00:00Z]
      assert floor(value, :day) == value
    end

    test "raises FunctionClauseError for a DateTime in a time zone other than UTC" do
      value = %{
        ~U[2024-03-15 12:34:56Z]
        | time_zone: "Europe/Paris",
          zone_abbr: "CET",
          utc_offset: 3600
      }

      assert_raise FunctionClauseError, fn -> floor(value, :hour) end
    end

    test "raises FunctionClauseError for a Time and the unit :day" do
      assert_raise FunctionClauseError, fn -> apply(&floor/2, [~T[12:34:56], :day]) end
    end

    test "raises FunctionClauseError for a unit that is not known" do
      assert_raise FunctionClauseError, fn -> apply(&floor/2, [~U[2024-03-15 12:34:56Z], :second]) end
    end

    test "raises FunctionClauseError for a Date" do
      assert_raise FunctionClauseError, fn -> apply(&floor/2, [~D[2024-03-15], :day]) end
    end
  end

  describe "ceil/2" do
    test "rounds a DateTime up to the start of the next minute, hour and day" do
      value = ~U[2024-03-15 12:34:56.789012Z]

      assert ceil(value, :minute) == ~U[2024-03-15 12:35:00.000000Z]
      assert ceil(value, :hour) == ~U[2024-03-15 13:00:00.000000Z]
      assert ceil(value, :day) == ~U[2024-03-16 00:00:00.000000Z]
    end

    test "rounds a NaiveDateTime up to the start of the next minute, hour and day" do
      value = ~N[2024-03-15 12:34:56.789]

      assert ceil(value, :minute) == ~N[2024-03-15 12:35:00.000]
      assert ceil(value, :hour) == ~N[2024-03-15 13:00:00.000]
      assert ceil(value, :day) == ~N[2024-03-16 00:00:00.000]
    end

    test "goes into the next month and the next year" do
      assert ceil(~U[2024-02-29 23:59:59Z], :day) == ~U[2024-03-01 00:00:00Z]
      assert ceil(~N[2024-12-31 23:59:00.1], :minute) == ~N[2025-01-01 00:00:00.0]
    end

    test "keeps the precision of the fractional second" do
      assert ceil(~U[2024-03-15 12:34:56.7Z], :hour).microsecond == {0, 1}
      assert ceil(~U[2024-03-15 12:34:56Z], :hour).microsecond == {0, 0}
    end

    test "returns a value at the start of the unit with no change" do
      assert ceil(~U[2024-03-15 00:00:00Z], :day) == ~U[2024-03-15 00:00:00Z]
      assert ceil(~U[2024-03-15 13:00:00.000Z], :hour) == ~U[2024-03-15 13:00:00.000Z]
      assert ceil(~N[2024-03-15 12:34:00], :minute) == ~N[2024-03-15 12:34:00]
    end

    test "rounds up a value that is one microsecond after the start of the unit" do
      assert ceil(~U[2024-03-15 00:00:00.000001Z], :day) == ~U[2024-03-16 00:00:00.000000Z]
    end

    test "rounds up a value with a fractional second above zero and a precision of 0" do
      value = %{~U[2024-03-15 12:00:00Z] | microsecond: {500_000, 0}}

      assert ceil(value, :hour) == ~U[2024-03-15 13:00:00Z]
    end

    test "raises FunctionClauseError for a DateTime in a time zone other than UTC" do
      value = %{
        ~U[2024-03-15 12:34:56Z]
        | time_zone: "Europe/Paris",
          zone_abbr: "CET",
          utc_offset: 3600
      }

      assert_raise FunctionClauseError, fn -> ceil(value, :hour) end
    end

    test "raises FunctionClauseError for a Time" do
      assert_raise FunctionClauseError, fn -> apply(&ceil/2, [~T[12:34:56], :hour]) end
      assert_raise FunctionClauseError, fn -> apply(&ceil/2, [~T[23:30:00], :hour]) end
    end

    test "raises FunctionClauseError for a unit that is not known" do
      assert_raise FunctionClauseError, fn -> apply(&ceil/2, [~U[2024-03-15 12:34:56Z], :second]) end
    end

    test "raises FunctionClauseError for a Date" do
      assert_raise FunctionClauseError, fn -> apply(&ceil/2, [~D[2024-03-15], :day]) end
    end
  end

  describe "between?/3" do
    test "includes the first value and excludes the last value" do
      first = ~N[2024-01-01 10:00:00]
      last = ~N[2024-01-01 11:00:00]

      assert between?(first, first, last)
      assert between?(~N[2024-01-01 10:59:59.999999], first, last)
      refute between?(last, first, last)
      refute between?(~N[2024-01-01 09:59:59.999999], first, last)
    end

    test "accepts Date, Time, NaiveDateTime and DateTime" do
      assert between?(~D[2024-01-02], ~D[2024-01-01], ~D[2024-01-03])
      assert between?(~T[10:30:00], ~T[10:00:00], ~T[11:00:00])
      assert between?(~N[2024-01-01 10:30:00], ~N[2024-01-01 10:00:00], ~N[2024-01-01 11:00:00])
      assert between?(~U[2024-01-01 10:30:00Z], ~U[2024-01-01 10:00:00Z], ~U[2024-01-01 11:00:00Z])
    end

    test "compares two dates in time, not by their fields" do
      refute between?(~D[2024-02-01], ~D[2024-01-01], ~D[2024-01-31])
      assert between?(~D[2024-01-31], ~D[2023-12-31], ~D[2024-02-01])
    end

    test "compares the points in time of DateTime values in different time zones" do
      paris = %{
        ~U[2024-01-01 11:00:00Z]
        | hour: 12,
          time_zone: "Europe/Paris",
          zone_abbr: "CET",
          utc_offset: 3600
      }

      assert between?(paris, ~U[2024-01-01 11:00:00Z], ~U[2024-01-01 11:00:01Z])
      refute between?(paris, ~U[2024-01-01 11:00:01Z], ~U[2024-01-01 12:30:00Z])
    end

    test "ignores the precision of the fractional second" do
      assert between?(~U[2024-01-01 10:00:00Z], ~U[2024-01-01 10:00:00.000000Z], ~U[2024-01-01 11:00:00Z])
      refute between?(~U[2024-01-01 11:00:00.000Z], ~U[2024-01-01 10:00:00Z], ~U[2024-01-01 11:00:00Z])
    end

    test "returns false for an empty period and for a period in the wrong order" do
      refute between?(~D[2024-01-01], ~D[2024-01-01], ~D[2024-01-01])
      refute between?(~D[2024-01-02], ~D[2024-01-03], ~D[2024-01-01])
    end

    test "raises FunctionClauseError for values of different types" do
      assert_raise FunctionClauseError, fn ->
        apply(&between?/3, [~N[2024-01-01 10:00:00], ~U[2024-01-01 09:00:00Z], ~U[2024-01-01 11:00:00Z]])
      end

      assert_raise FunctionClauseError, fn ->
        apply(&between?/3, [~D[2024-01-02], ~D[2024-01-01], ~N[2024-01-03 00:00:00]])
      end
    end

    test "raises FunctionClauseError for a value that is not a date or a time" do
      assert_raise FunctionClauseError, fn -> apply(&between?/3, [2, 1, 3]) end
      assert_raise FunctionClauseError, fn -> apply(&between?/3, [%URI{}, %URI{}, %URI{}]) end
    end
  end

  describe "within?/3" do
    test "includes the first value and the last value" do
      first = ~N[2024-01-01 10:00:00]
      last = ~N[2024-01-01 11:00:00]

      assert within?(first, first, last)
      assert within?(~N[2024-01-01 10:30:00], first, last)
      assert within?(last, first, last)
      refute within?(~N[2024-01-01 09:59:59.999999], first, last)
      refute within?(~N[2024-01-01 11:00:00.000001], first, last)
    end

    test "accepts Date, Time, NaiveDateTime and DateTime" do
      assert within?(~D[2024-01-03], ~D[2024-01-01], ~D[2024-01-03])
      assert within?(~T[11:00:00], ~T[10:00:00], ~T[11:00:00])
      assert within?(~N[2024-01-01 11:00:00], ~N[2024-01-01 10:00:00], ~N[2024-01-01 11:00:00])
      assert within?(~U[2024-01-01 11:00:00Z], ~U[2024-01-01 10:00:00Z], ~U[2024-01-01 11:00:00Z])
    end

    test "returns true for a value that is not before the first value, if the last value is nil" do
      assert within?(~D[2026-01-01], ~D[2026-01-01], nil)
      assert within?(~D[2030-01-01], ~D[2026-01-01], nil)
      assert within?(~T[23:59:59], ~T[10:00:00], nil)
      assert within?(~N[2030-01-01 00:00:00], ~N[2026-01-01 00:00:00], nil)
      assert within?(~U[2030-01-01 00:00:00Z], ~U[2026-01-01 00:00:00Z], nil)
    end

    test "returns false for a value before the first value, if the last value is nil" do
      refute within?(~D[2025-12-31], ~D[2026-01-01], nil)
      refute within?(~U[2025-12-31 23:59:59.999999Z], ~U[2026-01-01 00:00:00Z], nil)
    end

    test "compares two dates in time, not by their fields" do
      refute within?(~D[2024-02-01], ~D[2024-01-01], ~D[2024-01-31])
      assert within?(~D[2024-01-31], ~D[2023-12-31], ~D[2024-02-01])
      assert within?(~D[2024-02-01], ~D[2024-01-31], nil)
    end

    test "compares the points in time of DateTime values in different time zones" do
      paris = %{
        ~U[2024-01-01 11:00:00Z]
        | hour: 12,
          time_zone: "Europe/Paris",
          zone_abbr: "CET",
          utc_offset: 3600
      }

      assert within?(paris, ~U[2024-01-01 10:00:00Z], ~U[2024-01-01 11:00:00Z])
      refute within?(paris, ~U[2024-01-01 11:00:01Z], ~U[2024-01-01 12:30:00Z])
      refute within?(paris, ~U[2024-01-01 11:00:01Z], nil)
    end

    test "ignores the precision of the fractional second" do
      assert within?(~U[2024-01-01 10:00:00Z], ~U[2024-01-01 10:00:00.000000Z], ~U[2024-01-01 11:00:00Z])
      assert within?(~U[2024-01-01 11:00:00.000Z], ~U[2024-01-01 10:00:00Z], ~U[2024-01-01 11:00:00Z])
    end

    test "returns true for the one value of a period with an equal first and last value" do
      assert within?(~D[2024-01-01], ~D[2024-01-01], ~D[2024-01-01])
      refute within?(~D[2024-01-02], ~D[2024-01-01], ~D[2024-01-01])
    end

    test "returns false for a period in the wrong order" do
      refute within?(~D[2024-01-02], ~D[2024-01-03], ~D[2024-01-01])
      refute within?(~D[2024-01-03], ~D[2024-01-03], ~D[2024-01-01])
      refute within?(~D[2024-01-01], ~D[2024-01-03], ~D[2024-01-01])
    end

    test "raises FunctionClauseError for values of different types" do
      assert_raise FunctionClauseError, fn ->
        apply(&within?/3, [~N[2024-01-01 10:00:00], ~U[2024-01-01 09:00:00Z], ~U[2024-01-01 11:00:00Z]])
      end

      assert_raise FunctionClauseError, fn ->
        apply(&within?/3, [~D[2024-01-02], ~D[2024-01-01], ~N[2024-01-03 00:00:00]])
      end

      assert_raise FunctionClauseError, fn ->
        apply(&within?/3, [~D[2024-01-02], ~N[2024-01-01 00:00:00], nil])
      end
    end

    test "raises FunctionClauseError for a value that is not a date or a time" do
      assert_raise FunctionClauseError, fn -> apply(&within?/3, [2, 1, 3]) end
      assert_raise FunctionClauseError, fn -> apply(&within?/3, [2, 1, nil]) end
      assert_raise FunctionClauseError, fn -> apply(&within?/3, [%URI{}, %URI{}, %URI{}]) end
      assert_raise FunctionClauseError, fn -> apply(&within?/3, [%URI{}, %URI{}, nil]) end
    end

    test "raises FunctionClauseError for a first value of nil" do
      assert_raise FunctionClauseError, fn -> apply(&within?/3, [~D[2024-01-02], nil, ~D[2024-01-03]]) end
      assert_raise FunctionClauseError, fn -> apply(&within?/3, [~D[2024-01-02], nil, nil]) end
    end
  end

  describe "next_start/2" do
    test "returns the start of the next minute, hour and day" do
      value = ~N[2024-12-31 23:59:59.5]

      assert next_start(value, :minute) == ~N[2025-01-01 00:00:00.0]
      assert next_start(value, :hour) == ~N[2025-01-01 00:00:00.0]
      assert next_start(value, :day) == ~N[2025-01-01 00:00:00.0]
    end

    test "returns the start of the next unit for a value at the start of a unit" do
      assert next_start(~U[2024-03-15 00:00:00Z], :day) == ~U[2024-03-16 00:00:00Z]
      assert next_start(~U[2024-03-15 10:00:00Z], :minute) == ~U[2024-03-15 10:01:00Z]
    end

    test "keeps the precision of the fractional second" do
      assert next_start(~U[2024-03-15 10:00:00.123Z], :hour).microsecond == {0, 3}
    end

    test "raises FunctionClauseError for a DateTime in another time zone, a Time, a Date and an unknown unit" do
      paris = %{~U[2024-03-15 12:00:00Z] | time_zone: "Europe/Paris", zone_abbr: "CET", utc_offset: 3600}

      for args <- [[paris, :hour], [~T[10:00:00], :hour], [~D[2024-03-15], :day], [~U[2024-03-15 10:00:00Z], :second]] do
        error = assert_raise FunctionClauseError, fn -> apply(&next_start/2, args) end
        assert {error.module, error.function} == {Shoddy.DateTimes, :next_start}
      end
    end
  end

  describe "overlap?/2" do
    test "returns true for two periods that share a value, also if one contains the other" do
      assert overlap?({~D[2024-01-01], ~D[2024-01-10]}, {~D[2024-01-03], ~D[2024-01-04]})
      assert overlap?({~D[2024-01-03], ~D[2024-01-04]}, {~D[2024-01-01], ~D[2024-01-10]})
      assert overlap?({~D[2024-01-01], ~D[2024-01-02]}, {~D[2024-01-01], ~D[2024-01-02]})
    end

    test "returns false for two periods that only touch, in the two orders" do
      refute overlap?({~D[2024-01-01], ~D[2024-01-02]}, {~D[2024-01-02], ~D[2024-01-03]})
      refute overlap?({~D[2024-01-02], ~D[2024-01-03]}, {~D[2024-01-01], ~D[2024-01-02]})
    end

    test "returns false for an empty period or a period in the wrong order" do
      refute overlap?({~D[2024-01-02], ~D[2024-01-02]}, {~D[2024-01-01], ~D[2024-01-03]})
      refute overlap?({~D[2024-01-01], ~D[2024-01-03]}, {~D[2024-01-03], ~D[2024-01-01]})
    end

    test "compares DateTime values in different time zones by their points in time" do
      paris = %{~U[2024-01-01 10:00:00Z] | hour: 11, time_zone: "Europe/Paris", zone_abbr: "CET", utc_offset: 3600}

      assert overlap?({~U[2024-01-01 09:00:00Z], ~U[2024-01-01 10:30:00Z]}, {paris, ~U[2024-01-01 12:00:00Z]})
      refute overlap?({~U[2024-01-01 09:00:00Z], ~U[2024-01-01 10:00:00Z]}, {paris, ~U[2024-01-01 12:00:00Z]})
    end

    for {name, args} <- [
          {"two periods of different types",
           [{~D[2024-01-01], ~D[2024-01-02]}, {~N[2024-01-01 00:00:00], ~N[2024-01-02 00:00:00]}]},
          {"a period with values of different types",
           [{~D[2024-01-01], ~N[2024-01-02 00:00:00]}, {~D[2024-01-01], ~D[2024-01-02]}]},
          {"a period that is not a tuple", [[~D[2024-01-01], ~D[2024-01-02]], {~D[2024-01-01], ~D[2024-01-02]}]},
          {"values that are not structs", [{1, 2}, {1, 2}]},
          {"structs that are not a date or a time", [{%URI{}, %URI{}}, {%URI{}, %URI{}}]}
        ] do
      test "raises FunctionClauseError for #{name}" do
        error = assert_raise FunctionClauseError, fn -> apply(&overlap?/2, unquote(Macro.escape(args))) end
        assert {error.module, error.function} == {Shoddy.DateTimes, :overlap?}
      end
    end
  end

  describe "stream/3" do
    test "steps by minutes and days, and keeps the precision" do
      assert stream(~N[2024-01-01 10:00:00.0], ~N[2024-01-01 10:02:00.0], :minute) |> Enum.to_list() ==
               [~N[2024-01-01 10:00:00.0], ~N[2024-01-01 10:01:00.0]]

      assert stream(~U[2024-02-28 00:00:00Z], ~U[2024-03-01 00:00:00Z], :day) |> Enum.to_list() ==
               [~U[2024-02-28 00:00:00Z], ~U[2024-02-29 00:00:00Z]]
    end

    test "stops before a last value that is not at a step" do
      assert stream(~N[2024-01-01 10:00:00], ~N[2024-01-01 11:30:00], :hour) |> Enum.to_list() ==
               [~N[2024-01-01 10:00:00], ~N[2024-01-01 11:00:00]]
    end

    test "returns an empty stream for a period in the wrong order" do
      assert stream(~N[2024-01-02 00:00:00], ~N[2024-01-01 00:00:00], :day) |> Enum.to_list() == []
    end

    test "raises FunctionClauseError from stream/3 itself for wrong values" do
      paris = %{~U[2024-01-01 00:00:00Z] | time_zone: "Europe/Paris", zone_abbr: "CET", utc_offset: 3600}

      for args <- [
            [~N[2024-01-01 00:00:00], ~U[2024-01-02 00:00:00Z], :day],
            [paris, ~U[2024-01-02 00:00:00Z], :day],
            [~D[2024-01-01], ~D[2024-01-02], :day],
            [~N[2024-01-01 00:00:00], ~N[2024-01-02 00:00:00], :second]
          ] do
        error = assert_raise FunctionClauseError, fn -> apply(&stream/3, args) end
        assert {error.module, error.function} == {Shoddy.DateTimes, :stream}
      end
    end
  end

  describe "round/2" do
    test "rounds down before the middle, and up at the middle" do
      assert round(~N[2024-01-01 10:00:29.999999], :minute) == ~N[2024-01-01 10:00:00.000000]
      assert round(~N[2024-01-01 10:00:30.000000], :minute) == ~N[2024-01-01 10:01:00.000000]
      assert round(~N[2024-01-01 11:59:59], :day) == ~N[2024-01-01 00:00:00]
      assert round(~N[2024-01-01 12:00:00], :day) == ~N[2024-01-02 00:00:00]
    end

    test "returns a value at the start of a unit with no change" do
      assert round(~U[2024-01-01 10:00:00Z], :hour) == ~U[2024-01-01 10:00:00Z]
    end

    test "raises FunctionClauseError from round/2 itself for a Time, another time zone or an unknown unit" do
      paris = %{~U[2024-01-01 00:00:00Z] | time_zone: "Europe/Paris", zone_abbr: "CET", utc_offset: 3600}

      for args <- [[~T[10:00:00], :hour], [paris, :hour], [~N[2024-01-01 00:00:00], :second]] do
        error = assert_raise FunctionClauseError, fn -> apply(&round/2, args) end
        assert {error.module, error.function} == {Shoddy.DateTimes, :round}
      end
    end
  end
end
