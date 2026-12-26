module

public import Days
public import Fields
public import Periods

@[expose] public section

namespace Points

open Lynx Lynx.Term

/-- A NaiveDateTime is at the point `n` and has `p` digits after the decimal point of the second. -/
inductive Naive (e : List (Term × Term)) : Int → Int → Prop
  | mk {y m d h i s u p} : field e "__struct__" = some (.atom "Elixir.NaiveDateTime") →
      DateFields e y m d → TimeFields e h i s u p → Naive e (isoDays y m d * 86400000000 + parts h i s u) p

theorem Naive.at {e n p} (naive : Naive e n p) : At e .naive n := by
  cases naive with | mk struct date time => exact .naive struct date time

theorem At.naive_time {e n} (at_ : At e .naive n) : ∃ p, Naive e n p := by
  cases at_ with | naive struct date time => exact ⟨_, .mk struct date time⟩

theorem div_rem (a k : Int) (low : 0 ≤ a) (positive : 0 < k) :
    Elixir.Calendar.ISO.«div_rem/2» (.integer a) (.integer k) = .ok (.tuple #[.integer (a / k), .integer (a % k)]) := by
  have rest : a - a / k * k = a % k := by have := Int.emod_add_mul_ediv a k; rw [Int.mul_comm k] at this; omega
  have := Int.emod_nonneg a (show k ≠ 0 by omega)
  simp [Elixir.Calendar.ISO.«div_rem/2», low, show k ≠ 0 by omega, rest, this]

theorem time_from_day_fraction (total : Int) (low : 0 ≤ total) (high : total < 86400000000) :
    ∃ h i s u, Elixir.Calendar.ISO.«time_from_day_fraction/1» (.tuple #[.integer total, .integer 86400000000]) =
        .ok (.tuple #[.integer h, .integer i, .integer s, .tuple #[.integer u, .integer 6]]) ∧
      parts h i s u = total ∧ 0 ≤ h ∧ h ≤ 23 ∧ 0 ≤ i ∧ i ≤ 59 ∧ 0 ≤ s ∧ s ≤ 59 ∧ 0 ≤ u ∧ u ≤ 999999 := by
  by_cases zero : total = 0
  · subst zero
    exact ⟨0, 0, 0, 0, by simp [Elixir.Calendar.ISO.«time_from_day_fraction/1»], by decide⟩
  · refine ⟨total / 3600000000, total % 3600000000 / 60000000, total % 3600000000 % 60000000 / 1000000,
      total % 3600000000 % 60000000 % 1000000, ?_, by simp only [parts]; omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
    simp [Elixir.Calendar.ISO.«time_from_day_fraction/1», zero, Elixir.Calendar.ISO.«divide_by_parts_per_day/2»,
      div_rem total 3600000000 low (by decide),
      div_rem (total % 3600000000) 60000000 (by omega) (by decide),
      div_rem (total % 60000000) 1000000 (by omega) (by decide)]

theorem call_from_iso_days (depth : Nat) (days : Term) :
    Erlang.erlang.«apply/3» (m := Except Exception) (Dispatcher.ofTable Erlang.program.fun_table depth)
      (.atom "Elixir.Calendar.ISO") (.atom "naive_datetime_from_iso_days") (Term.list [days]) =
      Elixir.Calendar.ISO.«naive_datetime_from_iso_days/1» days := by
  rw [call_by_name _ _ _ _ (by rfl)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  exact Erlang.program.«Elixir.Calendar.ISO:naive_datetime_from_iso_days/1».pure ..

/-- The bindings of a new NaiveDateTime. -/
def plain (y m d h i s u p : Int) : List (Term × Term) :=
  [(.atom "__struct__", .atom "Elixir.NaiveDateTime"), (.atom "calendar", .atom "Elixir.Calendar.ISO"),
    (.atom "year", .integer y), (.atom "month", .integer m), (.atom "day", .integer d), (.atom "hour", .integer h),
    (.atom "minute", .integer i), (.atom "second", .integer s),
    (.atom "microsecond", .tuple #[.integer u, .integer p])]

/-- Each point has a NaiveDateTime. -/
theorem from_iso_days {p} (days total : Int) (low : 0 ≤ total) (high : total < 86400000000)
    (digitsLow : 0 ≤ p) (digitsHigh : p ≤ 6) :
    ∃ e, (∀ depth, Elixir.NaiveDateTime.«from_iso_days/3» (Dispatcher.ofTable Erlang.program.fun_table depth)
        (.tuple #[.integer days, .tuple #[.integer total, .integer 86400000000]]) (.atom "Elixir.Calendar.ISO")
        (.integer p) = .ok (.map e)) ∧ Naive e (days * 86400000000 + total) p := by
  obtain ⟨y, m, d, civil⟩ := date_from_iso_days days
  obtain ⟨h, i, s, u, returned, same, hourLow, hourHigh, minuteLow, minuteHigh, secondLow, secondHigh, microLow,
    microHigh⟩ := time_from_day_fraction total low high
  refine ⟨plain y m d h i s u p, ?_, ?_⟩
  · intro depth
    rw [Elixir.NaiveDateTime.«from_iso_days/3», call_from_iso_days]
    simp [Elixir.Calendar.ISO.«naive_datetime_from_iso_days/1», civil.returned, returned, plain]
  · rw [← civil.days, ← same]
    have short : monthLength y m ≤ 31 := by unfold monthLength; split <;> split <;> omega
    exact .mk (by simp [plain, mapLookup])
      ⟨by simp [plain, mapLookup], by simp [plain, mapLookup], by simp [plain, mapLookup], by simp [plain, mapLookup], civil.monthLow,
        civil.monthHigh, civil.dayLow, _, days_in_month_returns y m civil.monthLow civil.monthHigh, civil.dayHigh,
        short⟩
      ⟨by simp [plain, mapLookup], by simp [plain, mapLookup], by simp [plain, mapLookup], by simp [plain, mapLookup], by simp [plain, mapLookup],
        hourLow, hourHigh, minuteLow, minuteHigh, secondLow, secondHigh, microLow, microHigh, digitsLow, digitsHigh⟩

theorem shift_seconds (days total amount : Int) (low : 0 ≤ total) (high : total < 86400000000)
    (some_ : amount ≠ 0) :
    ∃ days' total', Elixir.Calendar.ISO.«shift_time_unit/3»
        (.tuple #[.integer days, .tuple #[.integer total, .integer 86400000000]]) (.integer amount) (.atom "second") =
          .ok (.tuple #[.integer days', .tuple #[.integer total', .integer 86400000000]]) ∧
      0 ≤ total' ∧ total' < 86400000000 ∧
      days' * 86400000000 + total' = days * 86400000000 + total + amount * 1000000 := by
  obtain ⟨days', total', shifted, low', high', same⟩ := apply_offset days total (-amount) low high
  refine ⟨days', total', ?_, low', high', by omega⟩
  rw [← shifted]
  rw [Elixir.Calendar.ISO.«shift_time_unit/3»]
  simp [Elixir.DateTime.«apply_tz_offset/2», some_, Elixir.System.«convert_time_unit/3»,
    Elixir.System.«normalize_time_unit/1», Erlang.erlang.«convert_time_unit/3», Lynx.Conversions.timeUnitRate]

theorem add_seconds {e n p} (naive : Naive e n p) (amount : Int) (some_ : amount ≠ 0) :
    ∃ e', (∀ depth, Elixir.NaiveDateTime.«add/3» (Dispatcher.ofTable Erlang.program.fun_table depth) (.map e) (.integer amount)
        (.atom "second") = .ok (.map e')) ∧ Naive e' (n + amount * 1000000) p := by
  cases naive with | @mk y m d h i s u p struct date time =>
  obtain ⟨days, total, shifted, low, high, same⟩ := shift_seconds (isoDays y m d) (parts h i s u) amount
    (parts_bounds time).1 (parts_bounds time).2 some_
  obtain ⟨e', returned, result⟩ := from_iso_days days total low high time.digitsLow time.digitsHigh
  refine ⟨e', fun depth => ?_, same ▸ result⟩
  rw [← returned depth, Elixir.NaiveDateTime.«add/3»]
  simp [getMapKeys_map, date.calendar, time.microsecond, naive_iso_days date time, shifted,
    Elixir.Calendar.ISO.«time_unit_to_precision/1», show max 0 p = p by have := time.digitsLow; omega]
  all_goals simp

/-- The library adds one unit by the name of the module. -/
theorem add_unit {e n p} (naive : Naive e n p) (span : Span) :
    ∃ e', (∀ depth, Erlang.erlang.«apply/3» (m := Except Exception) (Dispatcher.ofTable Erlang.program.fun_table (depth + 1))
        (.atom "Elixir.NaiveDateTime") (.atom "add") (Term.list [.map e, .integer 1, .atom span.name]) =
          .ok (.map e')) ∧ Naive e' (n + span.length) p := by
  have ⟨e', returned, result⟩ := add_seconds naive (span.length / 1000000) (by cases span <;> decide)
  refine ⟨e', fun depth => ?_, by cases span <;> exact result⟩
  rw [call_by_name _ _ _ _ (by rfl)]
  refine (Erlang.program.«Elixir.NaiveDateTime:add/3».pure ..).trans ?_
  rw [← returned depth]
  show Elixir.NaiveDateTime.«add/3» _ _ _ _ = _
  rw [Elixir.NaiveDateTime.«add/3».eq_def (_2 := .atom span.name)]
  cases span <;> simp [Span.name, Span.length]

theorem difference {depth a b n k} (left : At a .naive n) (right : At b .naive k) :
    Elixir.NaiveDateTime.«diff/3» (Dispatcher.ofTable Erlang.program.fun_table depth) (.map a) (.map b)
      (.atom "microsecond") = .ok (.integer (n - k)) := by
  cases left with | naive _ date first =>
  cases right with | naive _ date' second =>
  rw [Elixir.NaiveDateTime.«diff/3»]
  simp [getMapKeys_map, date.calendar, date'.calendar, naive_iso_days date first, naive_iso_days date' second,
    Elixir.Calendar.«compatible_calendars?/2», Elixir.Calendar.ISO.«iso_days_to_unit/2»,
    Elixir.Calendar.ISO.«divide_by_parts_per_day/2», Elixir.System.«convert_time_unit/3»,
    Elixir.System.«normalize_time_unit/1», Erlang.erlang.«convert_time_unit/3», Lynx.Conversions.timeUnitRate,
    Erlang.erlang.«=:=/2»]
  all_goals simp

theorem call_difference {depth a b n k} (left : At a .naive n) (right : At b .naive k) :
    (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)).pure (.function true "Elixir.NaiveDateTime" "diff" 3 #[])
      #[.map a, .map b, .atom "microsecond"] = .ok (.integer (n - k)) :=
  (Erlang.program.«Elixir.NaiveDateTime:diff/3».pure ..).trans (difference left right)

theorem library_difference {depth a b n k} (left : At a .naive n) (right : At b .naive k) :
    Erlang.erlang.«apply/3» (m := Except Exception) (Dispatcher.ofTable Erlang.program.fun_table (depth + 1))
        (.atom "Elixir.NaiveDateTime") (.atom "diff") (Term.list [.map a, .map b, .atom "microsecond"]) =
          .ok (.integer (n - k)) := by
  rw [call_by_name _ _ _ _ (by rfl)]
  exact call_difference left right

theorem distance {depth a b n k} (left : At a .naive n) (right : At b .naive k) :
    Elixir.Shoddy.DateTimesLawsTest.«distance/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map a)
      (.map b) = .ok (.integer (n - k).natAbs) := by
  have struct := left.struct
  simp [Elixir.Shoddy.DateTimesLawsTest.«distance/2», Elixir.Shoddy.DateTimesLawsTest.«arithmetic/1», getMapKeys_map,
    struct, Kind.name, call_difference left right, Erlang.erlang.«abs/1»]

theorem floor_naive {e n p} (naive : Naive e n p) (span : Span) :
    Elixir.Shoddy.DateTimes.«floor/2» (.map e) (.atom span.name) = .ok (.map (floored e p span)) ∧
      Naive (floored e p span) (n - n % span.length) p := by
  cases naive with | @mk y m d h i s u p struct date time =>
  have ⟨_, _, _, _, _, a, b, c, d, f, g, j, k, _, _⟩ := time
  refine ⟨floor_returns (kind := .naive) struct time trivial, ?_⟩
  rw [← parts_floored h i s u span c d f g j k a b]
  exact .mk (by rwa [floored_other _ (by decide)]) (floored_date date p span) (floored_time time span)

/-- A value at the start of a unit does not change. -/
theorem floored_start {e n p} (naive : Naive e n p) (span : Span) (start : n % span.length = 0) :
    Erlang.erlang.«=:=/2» (.map (floored e p span)) (.map e) = .ok (.atom "true") := by
  cases naive with | @mk y m d h i s u p struct date time =>
  have ⟨_, hour, minute, second, microsecond, _, _, _, _, _, _, _, _, _, _⟩ := time
  refine same_map fun query => ?_
  cases span <;> simp only [Span.length, parts] at start
  · obtain ⟨rfl, rfl⟩ : s = 0 ∧ u = 0 := by omega
    by_cases isSecond : query = .atom "second" <;> by_cases isMicro : query = .atom "microsecond" <;>
      simp [floored, mapLookup_mapPut, isSecond, isMicro, second, microsecond]
  · obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ s = 0 ∧ u = 0 := by omega
    by_cases isMinute : query = .atom "minute" <;> by_cases isSecond : query = .atom "second" <;>
      by_cases isMicro : query = .atom "microsecond" <;>
      simp [floored, mapLookup_mapPut, isMinute, isSecond, isMicro, minute, second, microsecond]
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : h = 0 ∧ i = 0 ∧ s = 0 ∧ u = 0 := by omega
    by_cases isHour : query = .atom "hour" <;> by_cases isMinute : query = .atom "minute" <;>
      by_cases isSecond : query = .atom "second" <;> by_cases isMicro : query = .atom "microsecond" <;>
      simp [floored, mapLookup_mapPut, isHour, isMinute, isSecond, isMicro, hour, minute, second, microsecond]

/-- The library compares a value with the start of its unit. -/
theorem start_is_value {e n p} (naive : Naive e n p) (span : Span) :
    Erlang.erlang.«==/2» (.map (floored e p span)) (.map e) = .ok (truth (n % span.length = 0)) := by
  by_cases start : n % span.length = 0
  · have same := floored_start naive span start
    simp [Erlang.erlang.«=:=/2»] at same
    simp [Erlang.erlang.«==/2», compare_eq_of_compareExact_eq _ _ same, start]
  · cases naive with | @mk y m d h i s u p struct date time =>
    have ⟨_, hour, minute, second, microsecond, _, _, _, _, _, _, _, _, _, _⟩ := time
    have other : compare (fuel (.map (floored e p span)) (.map e)) (.map (floored e p span)) (.map e) ≠ .eq := by
      intro same
      have lookup := lookup_of_map_compare_eq _ _ same
      have second' := lookup (.atom "second")
      have minute' := lookup (.atom "minute")
      have hour' := lookup (.atom "hour")
      have micro' := lookup (.atom "microsecond")
      apply start
      cases span <;>
        simp [floored, mapLookup_mapPut, hour, minute, second, microsecond, compare_tuple,
          List.compareLex_cons_cons] at second' minute' hour' micro' <;>
        simp only [Span.length, parts] <;> omega
    simp [Erlang.erlang.«==/2», other, start]

theorem next_start_returns {depth e n p} (naive : Naive e n p) (span : Span) :
    ∃ e', Elixir.Shoddy.DateTimes.«next_start/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map e)
        (.atom span.name) = .ok (.map e') ∧ Naive e' (n - n % span.length + span.length) p := by
  obtain ⟨floors, atFloor⟩ := floor_naive naive span
  obtain ⟨e', added, result⟩ := add_unit atFloor span
  replace added := added depth
  have struct := naive.at.struct
  refine ⟨e', ?_, result⟩
  cases span <;> simp only [Span.name, Kind.name] at floors added struct ⊢ <;>
    simp [Elixir.Shoddy.DateTimes.«next_start/2», getMapKeys_map, struct, floors, added, Erlang.erlang.«is_map_key/2»,
      Erlang.erlang.«map_get/2», Erlang.erlang.«==/2», Erlang.erlang.«=:=/2», Erlang.erlang.«and/2»,
      Erlang.erlang.«is_atom/1»]

theorem ceil_returns {depth e n p} (naive : Naive e n p) (span : Span) :
    Elixir.Shoddy.DateTimes.«ceil/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map e)
        (.atom span.name) =
      if n % span.length = 0 then .ok (.map e)
      else Elixir.Shoddy.DateTimes.«next_start/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map e)
        (.atom span.name) := by
  obtain ⟨floors, atFloor⟩ := floor_naive naive span
  have same := start_is_value naive span
  have struct := naive.at.struct
  by_cases start : n % span.length = 0
  all_goals
    simp only [start, ↓reduceIte] at same ⊢
    cases span <;> simp only [Span.name, Kind.name] at floors struct ⊢ <;>
      simp [Elixir.Shoddy.DateTimes.«ceil/2», Elixir.Shoddy.DateTimes.«next_start/2», getMapKeys_map, struct, floors,
        same, Erlang.erlang.«is_map_key/2», Erlang.erlang.«map_get/2», Erlang.erlang.«=:=/2», Erlang.erlang.«and/2»,
        Erlang.erlang.«is_atom/1»]

theorem round_returns {depth e n p} (naive : Naive e n p) (span : Span) :
    Elixir.Shoddy.DateTimes.«round/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map e)
        (.atom span.name) =
      if span.length ≤ n % span.length * 2 then
        Elixir.Shoddy.DateTimes.«next_start/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map e)
          (.atom span.name)
      else .ok (.map (floored e p span)) := by
  obtain ⟨floors, atFloor⟩ := floor_naive naive span
  obtain ⟨e', added, result⟩ := add_unit atFloor span
  replace added := added depth
  have first := library_difference (depth := depth) naive.at atFloor.at
  have second := library_difference (depth := depth) result.at atFloor.at
  rw [show n - (n - n % span.length) = n % span.length by omega] at first
  rw [show n - n % span.length + span.length - (n - n % span.length) = span.length by omega] at second
  have struct := naive.at.struct
  by_cases near : span.length ≤ n % span.length * 2
  all_goals
    simp only [near, ↓reduceIte]
    cases span <;> simp only [Span.name, Kind.name] at floors added struct near first second ⊢ <;>
      simp [Elixir.Shoddy.DateTimes.«round/2», Elixir.Shoddy.DateTimes.«next_start/2», getMapKeys_map, struct, floors,
        added, first, second, near, Erlang.erlang.«is_map_key/2», Erlang.erlang.«map_get/2», Erlang.erlang.«==/2»,
        Erlang.erlang.«=:=/2», Erlang.erlang.«and/2», Erlang.erlang.«is_atom/1»]

/-- These are the values and the units that the laws about the other rounding functions accept. -/
theorem naive {value unit : Term} (naive : Elixir.Shoddy.DateTimesLawsTest.«naive?/2» value unit = .ok (.atom "true")) :
    ∃ e n p span, value = .map e ∧ unit = .atom (Span.name span) ∧ Naive e n p := by
  simp only [Elixir.Shoddy.DateTimesLawsTest.«naive?/2», Except.andAlso_eq_true] at naive
  obtain ⟨isNaive, accepts⟩ := naive
  obtain ⟨e, kind, n, span, rfl, rfl, at_, -⟩ := floorable accepts
  have : kind = .naive := by
    have struct := at_.struct
    cases kind <;> first
      | rfl
      | simp [getMapKeys_map, struct, Kind.name, Erlang.erlang.«=:=/2»] at isNaive
  subst this
  obtain ⟨p, result⟩ := at_.naive_time
  exact ⟨e, n, p, span, rfl, rfl, result⟩

theorem digits {e n p} (naive : Naive e n p) :
    Elixir.Shoddy.DateTimesLawsTest.«digits/1» (.map e) = .ok (.integer p) := by
  cases naive with | mk _ _ time => simp [Elixir.Shoddy.DateTimesLawsTest.«digits/1», getMapKeys_map, time.microsecond]

theorem law_start {depth e n p} (naive : Naive e n p) (span : Span) :
    Elixir.Shoddy.DateTimesLawsTest.«start?/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map e)
      (.atom span.name) = .ok (truth (n % span.length = 0)) := by
  obtain ⟨floors, atFloor⟩ := floor_naive naive span
  simp only [Elixir.Shoddy.DateTimesLawsTest.«start?/2», floors, Except.ok_bind, law_same_point atFloor.at naive.at,
    show n - n % span.length = n ↔ n % span.length = 0 by omega]

/-- The result of `ceil/2` for each point. -/
theorem ceil_point {depth e n p} (naive : Naive e n p) (span : Span) :
    ∃ e' r, Elixir.Shoddy.DateTimes.«ceil/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map e)
        (.atom span.name) = .ok (.map e') ∧ Naive e' r p ∧
      (n % span.length = 0 ∧ r = n ∨ n % span.length ≠ 0 ∧ r = n - n % span.length + span.length) := by
  rw [ceil_returns naive]
  split
  · exact ⟨e, n, rfl, naive, .inl ⟨‹_›, rfl⟩⟩
  · obtain ⟨e', returned, atNext⟩ := next_start_returns (depth := depth) naive span
    exact ⟨e', _, returned, atNext, .inr ⟨‹_›, rfl⟩⟩

/-- The result of `round/2` for each point. -/
theorem round_point {depth e n p} (naive : Naive e n p) (span : Span) :
    ∃ e' r, Elixir.Shoddy.DateTimes.«round/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map e)
        (.atom span.name) = .ok (.map e') ∧ Naive e' r p ∧
      (span.length ≤ n % span.length * 2 ∧ r = n - n % span.length + span.length ∨
        n % span.length * 2 < span.length ∧ r = n - n % span.length) := by
  rw [round_returns naive]
  split
  · obtain ⟨e', returned, atNext⟩ := next_start_returns (depth := depth) naive span
    exact ⟨e', _, returned, atNext, .inl ⟨‹_›, rfl⟩⟩
  · exact ⟨_, _, rfl, (floor_naive naive span).2, .inr ⟨by omega, rfl⟩⟩

theorem at_most (a b : Int) : Erlang.erlang.«=</2» (.integer a) (.integer b) = .ok (truth (a ≤ b)) := by
  by_cases holds : a ≤ b <;> simp [holds]
