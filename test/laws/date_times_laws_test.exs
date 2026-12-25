defmodule Shoddy.DateTimesLawsTest do
  # The file laws_test.exs tells how a law operates, and why this module is not
  # async.
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Shoddy.DateTimes

  # The laws cover each valid value of the ISO calendar. A DateTime can have any
  # offset from UTC.
  def valid?(%Date{calendar: Calendar.ISO} = value), do: valid_date?(value)
  def valid?(%Time{calendar: Calendar.ISO} = value), do: valid_time?(value)
  def valid?(%NaiveDateTime{calendar: Calendar.ISO} = value), do: valid_date?(value) and valid_time?(value)

  def valid?(%DateTime{calendar: Calendar.ISO, utc_offset: utc_offset, std_offset: std_offset} = value),
    do: is_integer(utc_offset) and is_integer(std_offset) and valid_date?(value) and valid_time?(value)

  def valid?(_), do: false

  def valid_date?(%{year: year, month: month, day: day}) do
    is_integer(year) and is_integer(month) and is_integer(day) and month >= 1 and month <= 12 and day >= 1 and
      day <= Calendar.ISO.days_in_month(year, month)
  end

  def valid_time?(%{hour: hour, minute: minute, second: second, microsecond: microsecond}),
    do: Calendar.ISO.valid_time?(hour, minute, second, microsecond)

  # Two values are comparable if each one is valid and they have the same type.
  def comparable?(%module{} = left, %module{} = right), do: valid?(left) and valid?(right)
  def comparable?(_, _), do: false

  # The library calls compare/2 by the name of a module. Lynx can only find a
  # function that the program names, and this function names each one.
  def comparison(%Date{}), do: &Date.compare/2
  def comparison(%Time{}), do: &Time.compare/2
  def comparison(%NaiveDateTime{}), do: &NaiveDateTime.compare/2
  def comparison(%DateTime{}), do: &DateTime.compare/2

  def before?(left, right), do: comparison(left).(left, right) == :lt
  def same_point?(left, right), do: comparison(left).(left, right) == :eq

  # These are the values and the units that floor/2 accepts.
  def floorable?(%Time{} = value, unit), do: unit in [:minute, :hour] and valid?(value)
  def floorable?(%NaiveDateTime{} = value, unit), do: unit in [:minute, :hour, :day] and valid?(value)

  def floorable?(%DateTime{time_zone: "Etc/UTC", utc_offset: 0, std_offset: 0} = value, unit),
    do: unit in [:minute, :hour, :day] and valid?(value)

  def floorable?(_, _), do: false

  def start?(value, unit), do: same_point?(DateTimes.floor(value, unit), value)

  def timed?(%Date{}), do: false
  def timed?(value), do: valid?(value)

  def digits(%{microsecond: {_, digits}}), do: digits

  def with_digits(%{microsecond: {value, _}} = time_value, digits), do: %{time_value | microsecond: {value, digits}}

  @tag timeout: 300_000
  laws "DateTimes" do
    postlude("date_times/postlude")
    dynamic(&Calendar.ISO.naive_datetime_to_iso_days/7)

    cutoff(&Time.to_day_fraction/1)
    cutoff(&Calendar.ISO.date_to_string/3)
    cutoff(String.Chars)
    cutoff(&Kernel.inspect/2)
    cutoff(&ArgumentError.exception/1)

    termination_suffix(&Integer.gcd_positive/2, ~LEAN"partial_fixpoint")
    termination_suffix(&DateTimes.floor_fields/2, ~LEAN"partial_fixpoint")

    law(period_includes_first_and_excludes_last(first, last),
      requires: comparable?(first, last) and before?(first, last),
      ensures: DateTimes.between?(first, first, last) and not DateTimes.between?(last, first, last),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned := returned (bound + 1) (by omega)
      simp only [Lynx.apply, «period_includes_first_and_excludes_last:requires/2», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨types, ordered⟩ := returned
      obtain ⟨_, _, _, a, b, rfl, rfl, atFirst, atLast⟩ := Points.comparable types
      simp only [Points.law_before atFirst atLast, Points.truth_holds] at ordered
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ rest, depth = rest + 1 := ⟨depth - 1, by omega⟩
      simp only [Lynx.apply, «period_includes_first_and_excludes_last:ensures/2», Lynx.Term.true,
        Points.between atFirst atFirst atLast, Points.between atLast atFirst atLast, Lynx.Except.ok_bind,
        Points.not_truth, Points.and_truth, Points.truth_holds]
      omega
      """
    )

    law(empty_period_has_no_value(value, first, last),
      requires: comparable?(value, first) and comparable?(value, last) and not before?(first, last),
      ensures: not DateTimes.between?(value, first, last),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned := returned (bound + 1) (by omega)
      simp only [Lynx.apply, «empty_period_has_no_value:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        and_assoc] at returned
      obtain ⟨types, types', ordered⟩ := returned
      obtain ⟨_, _, _, v, a, rfl, rfl, atValue, atFirst⟩ := Points.comparable types
      obtain ⟨_, b, rfl, atLast⟩ := Points.comparable_to atValue types'
      simp only [Points.law_before atFirst atLast, Lynx.Except.ok_bind, Points.not_truth, Points.truth_holds] at ordered
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ rest, depth = rest + 1 := ⟨depth - 1, by omega⟩
      simp only [Lynx.apply, «empty_period_has_no_value:ensures/3», Lynx.Term.true, Points.between atValue atFirst atLast,
        Lynx.Except.ok_bind, Points.not_truth, Points.truth_holds]
      omega
      """
    )

    # A value of a period is in exactly one of the two parts of that period.
    law(period_splits_into_two_parts(value, first, middle, last),
      requires:
        comparable?(value, first) and comparable?(value, middle) and comparable?(value, last) and
          not before?(middle, first) and not before?(last, middle),
      ensures:
        DateTimes.between?(value, first, last) ===
          (DateTimes.between?(value, first, middle) != DateTimes.between?(value, middle, last)),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned := returned (bound + 1) (by omega)
      simp only [Lynx.apply, «period_splits_into_two_parts:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        and_assoc] at returned
      obtain ⟨types, types', types'', ordered, ordered'⟩ := returned
      obtain ⟨_, _, _, v, a, rfl, rfl, atValue, atFirst⟩ := Points.comparable types
      obtain ⟨_, m, rfl, atMiddle⟩ := Points.comparable_to atValue types'
      obtain ⟨_, b, rfl, atLast⟩ := Points.comparable_to atValue types''
      simp only [Points.law_before atMiddle atFirst, Points.law_before atLast atMiddle, Lynx.Except.ok_bind,
        Points.not_truth, Points.truth_holds] at ordered ordered'
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ rest, depth = rest + 1 := ⟨depth - 1, by omega⟩
      simp only [Lynx.apply, «period_splits_into_two_parts:ensures/4», Lynx.Term.true,
        Points.between atValue atFirst atLast, Points.between atValue atFirst atMiddle,
        Points.between atValue atMiddle atLast, Lynx.Except.ok_bind, Points.other_truth, Points.same_truth,
        Points.truth_holds]
      omega
      """
    )

    law(within_adds_last_value(value, first, last),
      requires: comparable?(value, first) and comparable?(value, last) and not before?(last, first),
      ensures:
        DateTimes.within?(value, first, last) ===
          (DateTimes.between?(value, first, last) or same_point?(value, last)),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned := returned (bound + 1) (by omega)
      simp only [Lynx.apply, «within_adds_last_value:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        and_assoc] at returned
      obtain ⟨types, types', ordered⟩ := returned
      obtain ⟨_, _, _, v, a, rfl, rfl, atValue, atFirst⟩ := Points.comparable types
      obtain ⟨_, b, rfl, atLast⟩ := Points.comparable_to atValue types'
      simp only [Points.law_before atLast atFirst, Lynx.Except.ok_bind, Points.not_truth, Points.truth_holds] at ordered
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ rest, depth = rest + 1 := ⟨depth - 1, by omega⟩
      simp only [Lynx.apply, «within_adds_last_value:ensures/3», Lynx.Term.true, Points.within atValue atFirst atLast,
        Points.between atValue atFirst atLast, Points.law_same_point atValue atLast, Lynx.Except.ok_bind,
        Points.or_truth, Points.same_truth, Points.truth_holds]
      omega
      """
    )

    # A period with no end contains a value if a period with an end contains it.
    law(period_without_end_contains_each_period(value, first, last),
      requires: comparable?(value, first) and comparable?(value, last) and DateTimes.within?(value, first, last),
      ensures: DateTimes.within?(value, first, nil),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned := returned (bound + 1) (by omega)
      simp only [Lynx.apply, «period_without_end_contains_each_period:requires/3», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true, and_assoc] at returned
      obtain ⟨types, types', inside⟩ := returned
      obtain ⟨_, _, _, v, a, rfl, rfl, atValue, atFirst⟩ := Points.comparable types
      obtain ⟨_, b, rfl, atLast⟩ := Points.comparable_to atValue types'
      simp only [Points.within atValue atFirst atLast, Points.truth_holds] at inside
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ rest, depth = rest + 1 := ⟨depth - 1, by omega⟩
      simp only [Lynx.apply, «period_without_end_contains_each_period:ensures/3», Lynx.Term.true,
        Points.within_nil atValue atFirst, Points.truth_holds]
      omega
      """
    )

    law(overlap_symmetric(first_a, last_a, first_b, last_b),
      requires: comparable?(first_a, last_a) and comparable?(first_a, first_b) and comparable?(first_a, last_b),
      ensures:
        DateTimes.overlap?({first_a, last_a}, {first_b, last_b}) ===
          DateTimes.overlap?({first_b, last_b}, {first_a, last_a}),
      proof: ~LEAN"""
      simp only [«overlap_symmetric:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true, and_assoc] at requires
      obtain ⟨types, types', types''⟩ := requires
      obtain ⟨_, _, _, a, b, rfl, rfl, atFirstA, atLastA⟩ := Points.comparable types
      obtain ⟨_, c, rfl, atFirstB⟩ := Points.comparable_to atFirstA types'
      obtain ⟨_, d, rfl, atLastB⟩ := Points.comparable_to atFirstA types''
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ rest, depth = rest + 1 := ⟨depth - 1, by omega⟩
      simp only [Lynx.apply, «overlap_symmetric:ensures/4», Lynx.Term.true,
        Points.overlap atFirstA atLastA atFirstB atLastB, Points.overlap atFirstB atLastB atFirstA atLastA,
        Lynx.Except.ok_bind, Points.same_truth, Points.truth_holds]
      omega
      """
    )

    law(common_value_causes_overlap(value, first_a, last_a, first_b, last_b),
      requires:
        comparable?(value, first_a) and comparable?(value, last_a) and comparable?(value, first_b) and
          comparable?(value, last_b) and DateTimes.between?(value, first_a, last_a) and
          DateTimes.between?(value, first_b, last_b),
      ensures: DateTimes.overlap?({first_a, last_a}, {first_b, last_b}),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned := returned (bound + 1) (by omega)
      simp only [Lynx.apply, «common_value_causes_overlap:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        and_assoc] at returned
      obtain ⟨types, types', types'', types''', inside, inside'⟩ := returned
      obtain ⟨_, _, _, v, a, rfl, rfl, atValue, atFirstA⟩ := Points.comparable types
      obtain ⟨_, b, rfl, atLastA⟩ := Points.comparable_to atValue types'
      obtain ⟨_, c, rfl, atFirstB⟩ := Points.comparable_to atValue types''
      obtain ⟨_, d, rfl, atLastB⟩ := Points.comparable_to atValue types'''
      simp only [Points.between atValue atFirstA atLastA, Points.between atValue atFirstB atLastB,
        Points.truth_holds] at inside inside'
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ rest, depth = rest + 1 := ⟨depth - 1, by omega⟩
      simp only [Lynx.apply, «common_value_causes_overlap:ensures/5», Lynx.Term.true,
        Points.overlap atFirstA atLastA atFirstB atLastB, Points.truth_holds]
      omega
      """
    )

    # The first value of one of the two periods is the common value.
    law(overlap_has_common_value(first_a, last_a, first_b, last_b),
      requires:
        comparable?(first_a, last_a) and comparable?(first_a, first_b) and comparable?(first_a, last_b) and
          DateTimes.overlap?({first_a, last_a}, {first_b, last_b}),
      ensures:
        (DateTimes.between?(first_a, first_a, last_a) and DateTimes.between?(first_a, first_b, last_b)) or
          (DateTimes.between?(first_b, first_a, last_a) and DateTimes.between?(first_b, first_b, last_b)),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned := returned (bound + 1) (by omega)
      simp only [Lynx.apply, «overlap_has_common_value:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        and_assoc] at returned
      obtain ⟨types, types', types'', common⟩ := returned
      obtain ⟨_, _, _, a, b, rfl, rfl, atFirstA, atLastA⟩ := Points.comparable types
      obtain ⟨_, c, rfl, atFirstB⟩ := Points.comparable_to atFirstA types'
      obtain ⟨_, d, rfl, atLastB⟩ := Points.comparable_to atFirstA types''
      simp only [Points.overlap atFirstA atLastA atFirstB atLastB, Points.truth_holds] at common
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ rest, depth = rest + 1 := ⟨depth - 1, by omega⟩
      simp only [Lynx.apply, «overlap_has_common_value:ensures/4», Lynx.Term.true,
        Points.between atFirstA atFirstA atLastA, Points.between atFirstA atFirstB atLastB,
        Points.between atFirstB atFirstA atLastA, Points.between atFirstB atFirstB atLastB, Points.and_truth,
        Points.or_truth, Points.truth_holds]
      omega
      """
    )

    law(floor_idempotent(value, unit),
      requires: floorable?(value, unit),
      ensures: DateTimes.floor(DateTimes.floor(value, unit), unit) === DateTimes.floor(value, unit),
      proof: ~LEAN"""
      obtain ⟨e, kind, _, span, rfl, rfl, at_, accepted⟩ := Points.floorable requires
      obtain ⟨_, _, _, _, p, time, atFloor⟩ := Points.floor at_ accepted
      simp only [«floor_idempotent:ensures/2», Lynx.Term.true, Points.floor_returns at_.struct time accepted,
        Points.floor_returns atFloor.struct (Points.floored_time time span) (Points.floored_accepted accepted),
        Lynx.Except.ok_bind, Points.floored_twice]
      """
    )

    law(ceil_keeps_start_of_unit(value, unit),
      requires: floorable?(value, unit) and not is_struct(value, Time),
      ensures: DateTimes.ceil(DateTimes.floor(value, unit), unit) === DateTimes.floor(value, unit),
      proof: ~LEAN"""
      simp only [«ceil_keeps_start_of_unit:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨accepts, notTime⟩ := requires
      obtain ⟨_, kind, _, span, rfl, rfl, at_, accepted⟩ := Points.floorable accepts
      obtain ⟨_, _, _, _, _, time, _⟩ := Points.floor at_ accepted
      have other : kind ≠ .time := by
        rintro rfl
        simp [Lynx.Term.getMapKeys_map, at_.struct, Points.Kind.name, Erlang.erlang.«=:=/2»] at notTime
      refine ⟨0, fun depth _ => ?_⟩
      simp only [Lynx.apply, «ceil_keeps_start_of_unit:ensures/2», Lynx.Term.true, Lynx.Except.ok_bind,
        Points.floor_returns at_.struct time accepted, Points.ceil_returns_start at_.struct time accepted other,
        Points.same_map fun _ => rfl]
      """
    )

    # No start of a unit is after the result and not after the value.
    law(floor_is_latest_start(value, start, unit),
      requires:
        floorable?(value, unit) and floorable?(start, unit) and comparable?(value, start) and
          start?(start, unit) and not before?(value, start),
      ensures: not before?(value, DateTimes.floor(value, unit)) and not before?(DateTimes.floor(value, unit), start),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned := returned (bound + 1) (by omega)
      simp only [Lynx.apply, «floor_is_latest_start:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        and_assoc] at returned
      obtain ⟨accepts, accepts', types, isStart, ordered⟩ := returned
      obtain ⟨_, kind, n, span, rfl, rfl, atValue, accepted⟩ := Points.floorable accepts
      obtain ⟨_, kind', k, span', rfl, sameName, atStart, accepted'⟩ := Points.floorable accepts'
      obtain rfl := Points.name_injective sameName
      obtain ⟨_, _, same, atStart'⟩ := Points.comparable_to atValue types
      cases same
      obtain rfl := atStart.kind_unique atStart'
      obtain ⟨_, _, _, _, _, time, atFloor⟩ := Points.floor atValue accepted
      obtain ⟨_, _, _, _, _, time', atFloor'⟩ := Points.floor atStart accepted'
      simp only [«start?/2», Points.floor_returns atStart.struct time' accepted', Points.law_same_point atFloor' atStart,
        Points.law_before atValue atStart, Lynx.Except.ok_bind, Points.not_truth, Points.truth_holds] at isStart ordered
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ rest, depth = rest + 1 := ⟨depth - 1, by omega⟩
      have notEarly : ¬ n < n - n % span.length := by cases span <;> simp only [Points.Span.length] <;> omega
      have latest : ¬ n - n % span.length < k := by
        cases span <;> simp only [Points.Span.length] at isStart ⊢ <;> omega
      simp only [Lynx.apply, «floor_is_latest_start:ensures/3», Lynx.Term.true,
        Points.floor_returns atValue.struct time accepted, Points.law_before atValue atFloor,
        Points.law_before atFloor atStart, Lynx.Except.ok_bind, notEarly, latest]
      rfl
      """
    )

    law(extend_precision_keeps_point_in_time(value, precision),
      requires: timed?(value) and precision in [:millisecond, :microsecond],
      ensures: same_point?(DateTimes.extend_precision(value, precision), value),
      proof: ~LEAN"""
      simp only [«extend_precision_keeps_point_in_time:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Except.ok.injEq] at requires
      obtain ⟨_, _, _, _, _, _, _, p, rfl, at_, notDate, time⟩ := Points.timed requires.1
      obtain ⟨digits, rfl, known⟩ := Points.precision_name requires.2
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ rest, depth = rest + 1 := ⟨depth - 1, by omega⟩
      have low := time.digitsLow
      have high := time.digitsHigh
      have atExtended := Points.at_with_digits (digits := max p digits) at_ time (by omega) (by omega)
      simp only [Lynx.apply, «extend_precision_keeps_point_in_time:ensures/2», Lynx.Term.true,
        Points.extend_returns at_.struct notDate time.microsecond known, Lynx.Except.ok_bind,
        Points.law_same_point atExtended at_, Points.truth_holds]
      """
    )

    law(extend_precision_never_lowers_precision(value, precision),
      requires: timed?(value) and precision in [:millisecond, :microsecond],
      ensures: digits(DateTimes.extend_precision(value, precision)) >= digits(value),
      proof: ~LEAN"""
      simp only [«extend_precision_never_lowers_precision:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Except.ok.injEq] at requires
      obtain ⟨_, _, _, _, _, _, _, p, rfl, at_, notDate, time⟩ := Points.timed requires.1
      obtain ⟨digits, rfl, known⟩ := Points.precision_name requires.2
      have higher : p ≤ max p digits := by omega
      simp only [«extend_precision_never_lowers_precision:ensures/2», Lynx.Term.true,
        Points.extend_returns at_.struct notDate time.microsecond known, Lynx.Except.ok_bind, «digits/1»]
      simp [Lynx.Term.getMapKeys_map, time.microsecond, higher]
      """
    )

    # Values that are different only in the precision become equal.
    law(extend_precision_removes_difference(value, digits),
      requires: timed?(value) and is_integer(digits) and digits >= 0 and digits <= 6,
      ensures: DateTimes.extend_precision(with_digits(value, digits)) === DateTimes.extend_precision(value),
      proof: ~LEAN"""
      simp only [«extend_precision_removes_difference:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        and_assoc] at requires
      obtain ⟨types, integer, low, high⟩ := requires
      obtain ⟨_, _, _, _, _, _, _, p, rfl, at_, notDate, time⟩ := Points.timed types
      obtain ⟨digits, rfl⟩ := Points.of_is_integer integer
      simp at low high
      have atOther := Points.at_with_digits at_ time low high
      have extended := Points.extend_returns (digits := 6) at_.struct notDate time.microsecond (.inr rfl)
      have extended' := Points.extend_returns (digits := 6) atOther.struct notDate
        (Points.lookup_digits _ _ _) (.inr rfl)
      have most := time.digitsHigh
      rw [show max p 6 = 6 by omega] at extended
      rw [show max digits 6 = 6 by omega] at extended'
      simp only [Points.precisionName, Int.reduceEq, ↓reduceIte] at extended extended'
      simp only [«extend_precision_removes_difference:ensures/2», Lynx.Term.true,
        Points.with_digits_returns time.microsecond, Elixir.Shoddy.DateTimes.«extend_precision/1», extended, extended',
        Lynx.Except.ok_bind, Points.with_digits_twice]
      """
    )
  end
end
