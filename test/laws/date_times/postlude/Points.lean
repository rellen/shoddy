module

public import Elixir.Shoddy.DateTimesLawsTest
public import Erlang.program

@[expose] public section

namespace Points

open Lynx Lynx.Term

/-- The value of the field of a struct. -/
abbrev field (entries : List (Term × Term)) (name : String) : Option Term :=
  mapLookup entries (.atom name)

/-- The atom of a truth value. -/
abbrev truth (p : Prop) [Decidable p] : Term := if p then .atom "true" else .atom "false"

structure DateFields (e : List (Term × Term)) (y m d : Int) : Prop where
  calendar : field e "calendar" = some (.atom "Elixir.Calendar.ISO")
  year : field e "year" = some (.integer y)
  month : field e "month" = some (.integer m)
  day : field e "day" = some (.integer d)
  monthLow : 1 ≤ m
  monthHigh : m ≤ 12
  dayLow : 1 ≤ d
  dayHigh : ∃ c, Elixir.Calendar.ISO.«days_in_month/2» (.integer y) (.integer m) = .ok (.integer c) ∧
    d ≤ c ∧ c ≤ 31

structure TimeFields (e : List (Term × Term)) (h i s u p : Int) : Prop where
  calendar : field e "calendar" = some (.atom "Elixir.Calendar.ISO")
  hour : field e "hour" = some (.integer h)
  minute : field e "minute" = some (.integer i)
  second : field e "second" = some (.integer s)
  microsecond : field e "microsecond" = some (.tuple #[.integer u, .integer p])
  hourLow : 0 ≤ h
  hourHigh : h ≤ 23
  minuteLow : 0 ≤ i
  minuteHigh : i ≤ 59
  secondLow : 0 ≤ s
  secondHigh : s ≤ 59
  microLow : 0 ≤ u
  microHigh : u ≤ 999999
  digitsLow : 0 ≤ p
  digitsHigh : p ≤ 6

/-- The count of microseconds after the start of the day. -/
abbrev parts (h i s u : Int) : Int := (h * 3600 + i * 60 + s) * 1000000 + u

/-- The count of days before a date. -/
def isoDays (year month day : Int) : Int :=
  let y := if month ≤ 2 then year - 1 else year
  let era := if 0 ≤ y then y.tdiv 400 else (y - 399).tdiv 400
  let yo := y - era * 400
  let mp := if 2 < month then month - 3 else month + 9
  era * 146097 + (365 * yo + yo.tdiv 4 - yo.tdiv 100 + ((153 * mp + 2).tdiv 5 + day - 1)) + 60

/-- The four types of a value. -/
inductive Kind
  | date | time | naive | dateTime
  deriving DecidableEq

def Kind.name : Kind → String
  | .date => "Elixir.Date"
  | .time => "Elixir.Time"
  | .naive => "Elixir.NaiveDateTime"
  | .dateTime => "Elixir.DateTime"

/-- A struct of the given type is at the point `n` on a line of integers. -/
inductive At (e : List (Term × Term)) : Kind → Int → Prop
  | date {y m d} : field e "__struct__" = some (.atom "Elixir.Date") → DateFields e y m d →
      At e .date (y * 416 + (m * 32 + d))
  | time {h i s u p} : field e "__struct__" = some (.atom "Elixir.Time") → TimeFields e h i s u p →
      At e .time (parts h i s u)
  | naive {y m d h i s u p} : field e "__struct__" = some (.atom "Elixir.NaiveDateTime") →
      DateFields e y m d → TimeFields e h i s u p →
      At e .naive (isoDays y m d * 86400000000 + parts h i s u)
  | dateTime {y m d h i s u p utc std} : field e "__struct__" = some (.atom "Elixir.DateTime") →
      DateFields e y m d → TimeFields e h i s u p →
      field e "utc_offset" = some (.integer utc) → field e "std_offset" = some (.integer std) →
      At e .dateTime (isoDays y m d * 86400000000 + parts h i s u - (utc + std) * 1000000)

theorem days_in_month (y m : Int) (low : 1 ≤ m) (high : m ≤ 12) :
    ∃ c, Elixir.Calendar.ISO.«days_in_month/2» (.integer y) (.integer m) = .ok (.integer c) ∧ c ≤ 31 := by
  have choices : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨
    m = 11 ∨ m = 12 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inl =>
    by_cases four : y.tmod 4 = 0 <;> by_cases hundred : y.tmod 100 = 0 <;>
      by_cases cycle : y.tmod 400 = 0 <;>
      simp [Elixir.Calendar.ISO.«days_in_month/2», Elixir.Calendar.ISO.«days_in_month_guarded/2»,
        Elixir.Calendar.ISO.«leap_year?/1», -Erlang.erlang.«rem/2_nonneg», four, hundred, cycle]
  all_goals simp [Elixir.Calendar.ISO.«days_in_month/2», Elixir.Calendar.ISO.«days_in_month_guarded/2»]

theorem date_to_iso_days {e y m d} (date : DateFields e y m d) :
    Elixir.Calendar.ISO.«date_to_iso_days/3» (.integer y) (.integer m) (.integer d) =
      .ok (.integer (isoDays y m d)) := by
  obtain ⟨c, length, fits, -⟩ := date.dayHigh
  have low := date.dayLow
  have encoded : Elixir.Calendar.ISO.«valid_date_to_iso_days/3» (.integer y) (.integer m) (.integer d) =
      .ok (.integer (isoDays y m d)) := by
    unfold Elixir.Calendar.ISO.«valid_date_to_iso_days/3» isoDays
    split
    · simp only [Term.integer.injEq] at *
      obtain ⟨rfl, rfl, rfl⟩ : y = 0 ∧ m = 1 ∧ d = 1 := ⟨‹_›, ‹_›, ‹_›⟩
      rfl
    · simp only [Term.integer.injEq] at *
      obtain ⟨rfl, rfl, rfl⟩ : y = 1970 ∧ m = 1 ∧ d = 1 := ⟨‹_›, ‹_›, ‹_›⟩
      rfl
    · by_cases early : m ≤ 2 <;> by_cases positive : 1 ≤ y <;> by_cases nonnegative : 0 ≤ y <;>
        simp [Erlang.erlang.«div/2», early, positive, nonnegative, show (2 < m) ↔ ¬ m ≤ 2 by omega]
  simp [Elixir.Calendar.ISO.«date_to_iso_days/3», Elixir.Calendar.ISO.«ensure_day_in_month!/3», length,
    show ¬ d < 1 by omega, show ¬ c < d by omega, encoded]

theorem time_to_day_fraction (h i s u p : Int) :
    Elixir.Calendar.ISO.«time_to_day_fraction/4» (.integer h) (.integer i) (.integer s)
      (.tuple #[.integer u, .integer p]) = .ok (.tuple #[.integer (parts h i s u), .integer 86400000000]) := by
  unfold Elixir.Calendar.ISO.«time_to_day_fraction/4»
  split
  · simp_all
  · rename_i same _
    simp only [tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at same
    obtain ⟨rfl, rfl⟩ := same
    simp
  · simp_all

theorem to_iso_days {e y m d h i s u p} (date : DateFields e y m d) :
    Elixir.Calendar.ISO.«naive_datetime_to_iso_days/7» (.integer y) (.integer m) (.integer d) (.integer h)
      (.integer i) (.integer s) (.tuple #[.integer u, .integer p]) =
      .ok (.tuple #[.integer (isoDays y m d), .tuple #[.integer (parts h i s u), .integer 86400000000]]) := by
  simp [Elixir.Calendar.ISO.«naive_datetime_to_iso_days/7», date_to_iso_days date, time_to_day_fraction]

/-- The result of a comparison of two points. -/
def order (a b : Int) : Term :=
  if compare a b = .gt then .atom "gt" else if compare a b = .lt then .atom "lt" else .atom "eq"

theorem then_compare (a b x y width : Int) (xLow : 0 ≤ x) (xHigh : x < width) (yLow : 0 ≤ y) (yHigh : y < width) :
    (compare a b).then (compare x y) = compare (a * width + x) (b * width + y) := by
  have scaled {a b : Int} (less : a < b) : a * width + width ≤ b * width := by
    have := Int.mul_le_mul_of_nonneg_right (show a + 1 ≤ b by omega) (show 0 ≤ width by omega)
    rwa [Int.add_mul, Int.one_mul] at this
  rcases Int.lt_trichotomy a b with less | rfl | more
  · have := scaled less
    rw [Int.compare_eq_lt.mpr less, Int.compare_eq_lt.mpr (show a * width + x < b * width + y by omega)]
    rfl
  · rw [Int.compare_eq_eq.mpr rfl]
    rcases Int.lt_trichotomy x y with less | rfl | more
    · rw [Int.compare_eq_lt.mpr less, Int.compare_eq_lt.mpr (show a * width + x < a * width + y by omega)]; rfl
    · rw [Int.compare_eq_eq.mpr rfl, Int.compare_eq_eq.mpr rfl]; rfl
    · rw [Int.compare_eq_gt.mpr more, Int.compare_eq_gt.mpr (show a * width + y < a * width + x by omega)]; rfl
  · have := scaled more
    rw [Int.compare_eq_gt.mpr more, Int.compare_eq_gt.mpr (show b * width + y < a * width + x by omega)]
    rfl

theorem compare_date {dispatch a b n k} (left : At a .date n) (right : At b .date k) :
    Elixir.Date.«compare/2» dispatch (.map a) (.map b) = .ok (order n k) := by
  cases left with | date _ first =>
  cases right with | date _ second =>
  have := first.monthLow
  have := first.monthHigh
  have := second.monthLow
  have := second.monthHigh
  have := first.dayLow
  have := second.dayLow
  obtain ⟨_, _, _, _⟩ := first.dayHigh
  obtain ⟨_, _, _, _⟩ := second.dayHigh
  simp only [order]
  rw [← then_compare _ _ _ _ 416 (by omega) (by omega) (by omega) (by omega),
    ← then_compare _ _ _ _ 32 (by omega) (by omega) (by omega) (by omega)]
  simp [Elixir.Date.«compare/2», getMapKeys_map, first.calendar, second.calendar, first.year, second.year, first.month,
    second.month, first.day, second.day, Erlang.erlang.«>/2», Erlang.erlang.«</2», compare_tuple,
    List.compareLex_cons_cons, List.compareLex_nil_nil, Ordering.isGT_iff_eq_gt, Ordering.isLT_iff_eq_lt]
  generalize Ordering.then _ _ = result
  cases result <;> rfl

theorem compare_time {a b n k} (left : At a .time n) (right : At b .time k) :
    Elixir.Time.«compare/2» (.map a) (.map b) = .ok (order n k) := by
  cases left with | @time h i s u p _ first =>
  cases right with | @time h' i' s' u' p' _ second =>
  have := first.minuteLow
  have := first.minuteHigh
  have := first.secondLow
  have := first.secondHigh
  have := first.microLow
  have := first.microHigh
  have := second.minuteLow
  have := second.minuteHigh
  have := second.secondLow
  have := second.secondHigh
  have := second.microLow
  have := second.microHigh
  simp only [order]
  rw [show parts h i s u = h * 3600000000 + (i * 60000000 + (s * 1000000 + u)) by simp only [parts]; omega,
    show parts h' i' s' u' = h' * 3600000000 + (i' * 60000000 + (s' * 1000000 + u')) by simp only [parts]; omega,
    ← then_compare _ _ _ _ 3600000000 (by omega) (by omega) (by omega) (by omega),
    ← then_compare _ _ _ _ 60000000 (by omega) (by omega) (by omega) (by omega),
    ← then_compare _ _ _ _ 1000000 (by omega) (by omega) (by omega) (by omega)]
  simp [Elixir.Time.«compare/2», getMapKeys_map, first.calendar, second.calendar, first.hour, second.hour,
    first.minute, second.minute, first.second, second.second, first.microsecond, second.microsecond,
    Erlang.erlang.«>/2», Erlang.erlang.«</2», compare_tuple, List.compareLex_cons_cons, List.compareLex_nil_nil,
    Ordering.isGT_iff_eq_gt, Ordering.isLT_iff_eq_lt]
  generalize Ordering.then _ _ = result
  cases result <;> rfl

/-- A call by name reaches the function in the table. -/
theorem call_by_name (depth : Nat) (module name : String) (arguments : List Term)
    (found : Dispatcher.named Erlang.program.fun_table (.atom module) (.atom name) arguments.length =
      some (.function true module name arguments.length #[])) :
    Erlang.erlang.«apply/3» (m := Except Exception) (Dispatcher.ofTable Erlang.program.fun_table depth)
      (.atom module) (.atom name) (Term.list arguments) =
      (Dispatcher.ofTable Erlang.program.fun_table depth).pure
        (.function true module name arguments.length #[]) arguments.toArray := by
  have resolved : (Dispatcher.ofTable Erlang.program.fun_table depth).resolve =
      Dispatcher.named Erlang.program.fun_table := by cases depth <;> rfl
  simp only [Erlang.erlang.«apply/3», properList?_list, resolved, found, dispatch_except]

theorem call_iso_days (depth : Nat) (y m d h i s u : Term) :
    Erlang.erlang.«apply/3» (m := Except Exception) (Dispatcher.ofTable Erlang.program.fun_table depth)
      (.atom "Elixir.Calendar.ISO") (.atom "naive_datetime_to_iso_days") (Term.list [y, m, d, h, i, s, u]) =
      Elixir.Calendar.ISO.«naive_datetime_to_iso_days/7» y m d h i s u := by
  rw [call_by_name _ _ _ _ (by rfl)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  exact Erlang.program.«Elixir.Calendar.ISO:naive_datetime_to_iso_days/7».pure ..

theorem naive_iso_days {depth e y m d h i s u p} (date : DateFields e y m d) (time : TimeFields e h i s u p) :
    Elixir.NaiveDateTime.«to_iso_days/1» (Dispatcher.ofTable Erlang.program.fun_table depth) (.map e) =
      .ok (.tuple #[.integer (isoDays y m d), .tuple #[.integer (parts h i s u), .integer 86400000000]]) := by
  simp only [Elixir.NaiveDateTime.«to_iso_days/1», getMapKeys_map, date.calendar, date.year, date.month, date.day,
    time.hour, time.minute, time.second, time.microsecond, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, Option.getD_some]
  rw [call_iso_days, to_iso_days date]

theorem dateTime_iso_days {depth e y m d h i s u p} (date : DateFields e y m d) (time : TimeFields e h i s u p) :
    Elixir.DateTime.«to_iso_days/1» (Dispatcher.ofTable Erlang.program.fun_table depth) (.map e) =
      .ok (.tuple #[.integer (isoDays y m d), .tuple #[.integer (parts h i s u), .integer 86400000000]]) := by
  simp only [Elixir.DateTime.«to_iso_days/1», getMapKeys_map, date.calendar, date.year, date.month, date.day,
    time.hour, time.minute, time.second, time.microsecond, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, Option.getD_some]
  rw [call_iso_days, to_iso_days date]

theorem parts_bounds {e h i s u p} (time : TimeFields e h i s u p) :
    0 ≤ parts h i s u ∧ parts h i s u < 86400000000 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := time
  simp only [parts]
  omega

theorem compare_naive {depth a b n k} (left : At a .naive n) (right : At b .naive k) :
    Elixir.NaiveDateTime.«compare/2» (Dispatcher.ofTable Erlang.program.fun_table depth) (.map a) (.map b) =
      .ok (order n k) := by
  cases left with | naive _ date first =>
  cases right with | naive _ date' second =>
  simp only [order]
  rw [← then_compare _ _ _ _ 86400000000 (parts_bounds first).1 (parts_bounds first).2 (parts_bounds second).1
    (parts_bounds second).2]
  simp [Elixir.NaiveDateTime.«compare/2», getMapKeys_map, date.calendar, date'.calendar, naive_iso_days date first,
    naive_iso_days date' second, Elixir.Calendar.«compatible_calendars?/2», Erlang.erlang.«>/2», Erlang.erlang.«</2»,
    compare_tuple, List.compareLex_cons_cons, List.compareLex_nil_nil, Ordering.isGT_iff_eq_gt,
    Ordering.isLT_iff_eq_lt]
  generalize Ordering.then _ _ = result
  cases result <;> rfl

/-- The shift of a point in days by an offset in seconds. -/
theorem apply_offset (days parts offset : Int) (low : 0 ≤ parts) (high : parts < 86400000000) :
    ∃ days' parts', Elixir.DateTime.«apply_tz_offset/2»
        (.tuple #[.integer days, .tuple #[.integer parts, .integer 86400000000]]) (.integer offset) =
          .ok (.tuple #[.integer days', .tuple #[.integer parts', .integer 86400000000]]) ∧
      0 ≤ parts' ∧ parts' < 86400000000 ∧
      days' * 86400000000 + parts' = days * 86400000000 + parts - offset * 1000000 := by
  by_cases zero : offset = 0
  · subst zero
    exact ⟨days, parts, rfl, low, high, by omega⟩
  · have divisor : Elixir.Integer.«gcd/2» (.integer 86400000000) (.integer 86400) = .ok (.integer 86400) := by
      simp [Elixir.Integer.«gcd/2», Erlang.erlang.«abs/1»]
      rw [Elixir.Integer.«gcd_positive/2»]
      simp
      rw [Elixir.Integer.«gcd_positive/2»]
      simp
      all_goals nofun
    have exact : (parts * 86400 + -offset * 86400000000).tdiv 86400 = parts - offset * 1000000 := by
      rw [show parts * 86400 + -offset * 86400000000 = (parts - offset * 1000000) * 86400 by omega]
      exact Int.mul_tdiv_cancel _ (by decide)
    have identity := Int.tmod_add_tdiv_mul (parts - offset * 1000000) 86400000000
    have upper := Int.tmod_lt_of_pos (parts - offset * 1000000) (show (0 : Int) < 86400000000 by decide)
    have lower := Int.lt_tmod_of_pos (parts - offset * 1000000) (show (0 : Int) < 86400000000 by decide)
    simp [Elixir.DateTime.«apply_tz_offset/2», zero,
      Elixir.Calendar.ISO.«add_day_fraction_to_iso_days/3», divisor, exact, Elixir.Calendar.ISO.«normalize_iso_days/3»]
    generalize (parts - offset * 1000000).tmod 86400000000 = remainder at *
    generalize (parts - offset * 1000000).tdiv 86400000000 = quotient at *
    by_cases negative : remainder < 0
    · exact ⟨days + quotient - 1, remainder + 86400000000, by simp [negative], by omega, by omega, by omega⟩
    · exact ⟨days + quotient, remainder, by simp [negative], by omega, by omega, by omega⟩

theorem compare_scaled (a b : Int) : compare (a * 86400000000) (b * 86400000000) = compare a b := by
  rcases Int.lt_trichotomy a b with less | rfl | more
  · rw [Int.compare_eq_lt.mpr less, Int.compare_eq_lt.mpr (show a * 86400000000 < b * 86400000000 by omega)]
  · simp
  · rw [Int.compare_eq_gt.mpr more, Int.compare_eq_gt.mpr (show b * 86400000000 < a * 86400000000 by omega)]

theorem compare_dateTime {depth a b n k} (left : At a .dateTime n) (right : At b .dateTime k) :
    Elixir.DateTime.«compare/2» (Dispatcher.ofTable Erlang.program.fun_table depth) (.map a) (.map b) =
      .ok (order n k) := by
  cases left with | dateTime _ date first utc std =>
  cases right with | dateTime _ date' second utc' std' =>
  obtain ⟨days, rest, shifted, low, high, same⟩ :=
    apply_offset _ _ (_ + _) (parts_bounds first).1 (parts_bounds first).2
  obtain ⟨days', rest', shifted', low', high', same'⟩ :=
    apply_offset _ _ (_ + _) (parts_bounds second).1 (parts_bounds second).2
  simp only [order]
  rw [← same, ← same', ← then_compare _ _ _ _ 86400000000 low high low' high']
  simp [Elixir.DateTime.«compare/2», getMapKeys_map, dateTime_iso_days date first, dateTime_iso_days date' second,
    utc, std, utc', std', shifted, shifted', Erlang.erlang.«>/2», Erlang.erlang.«</2»,
    compare_tuple, List.compareLex_cons_cons, List.compareLex_nil_nil, Ordering.isGT_iff_eq_gt,
    Ordering.isLT_iff_eq_lt, compare_scaled]
  generalize Ordering.then _ _ = result
  cases result <;> rfl

theorem order_before (a b : Int) : Erlang.erlang.«==/2» (order a b) (.atom "lt") = .ok (truth (a < b)) := by
  simp only [order, Int.compare_eq_gt, Int.compare_eq_lt]
  rcases Int.lt_trichotomy a b with less | rfl | more
  · simp [less, Int.not_lt.mpr (Int.le_of_lt less), Erlang.erlang.«==/2»]
  · simp [Erlang.erlang.«==/2»]
  · simp [more, Int.not_lt.mpr (Int.le_of_lt more), Erlang.erlang.«==/2»]

theorem order_same (a b : Int) : Erlang.erlang.«==/2» (order a b) (.atom "eq") = .ok (truth (a = b)) := by
  simp only [order, Int.compare_eq_gt, Int.compare_eq_lt]
  rcases Int.lt_trichotomy a b with less | rfl | more
  · simp [less, Int.not_lt.mpr (Int.le_of_lt less), Int.ne_of_lt less, Erlang.erlang.«==/2»]
  · simp [Erlang.erlang.«==/2»]
  · simp [more, (Int.ne_of_lt more).symm, Erlang.erlang.«==/2»]

theorem At.struct {e kind n} (at_ : At e kind n) : field e "__struct__" = some (.atom kind.name) := by
  cases at_ <;> assumption

/-- The module of a type compares two values by their points. -/
theorem compared {depth a b kind n k} (left : At a kind n) (right : At b kind k) :
    (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)).pure (.function true kind.name "compare" 2 #[])
      #[.map a, .map b] = .ok (order n k) := by
  cases kind <;> simp only [Kind.name]
  · exact (Erlang.program.«Elixir.Date:compare/2».pure ..).trans (compare_date left right)
  · exact (Erlang.program.«Elixir.Time:compare/2».pure ..).trans (compare_time left right)
  · exact (Erlang.program.«Elixir.NaiveDateTime:compare/2».pure ..).trans (compare_naive left right)
  · exact (Erlang.program.«Elixir.DateTime:compare/2».pure ..).trans (compare_dateTime left right)

theorem library_before {depth a b kind n k} (left : At a kind n) (right : At b kind k) :
    Elixir.Shoddy.DateTimes.«before?/3» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1))
      (.atom kind.name) (.map a) (.map b) = .ok (truth (n < k)) := by
  unfold Elixir.Shoddy.DateTimes.«before?/3»
  rw [call_by_name _ _ _ _ (by cases kind <;> rfl)]
  exact (congrArg (· >>= _) (compared left right)).trans (order_before n k)

theorem comparison {e kind n} (at_ : At e kind n) :
    Elixir.Shoddy.DateTimesLawsTest.«comparison/1» (.map e) =
      .ok (.function true kind.name "compare" 2 #[]) := by
  have struct := at_.struct
  cases kind <;> simp [Elixir.Shoddy.DateTimesLawsTest.«comparison/1», getMapKeys_map, struct, Kind.name]

theorem law_before {depth a b kind n k} (left : At a kind n) (right : At b kind k) :
    Elixir.Shoddy.DateTimesLawsTest.«before?/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1))
      (.map a) (.map b) = .ok (truth (n < k)) := by
  simp only [Elixir.Shoddy.DateTimesLawsTest.«before?/2», comparison left, Except.ok_bind, compared left right,
    order_before]

theorem law_same_point {depth a b kind n k} (left : At a kind n) (right : At b kind k) :
    Elixir.Shoddy.DateTimesLawsTest.«same_point?/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1))
      (.map a) (.map b) = .ok (truth (n = k)) := by
  simp only [Elixir.Shoddy.DateTimesLawsTest.«same_point?/2», comparison left, Except.ok_bind, compared left right,
    order_same]

theorem of_is_integer {value : Term} (integer : Erlang.erlang.«is_integer/1» value = .ok (.atom "true")) :
    ∃ n, value = .integer n := by
  cases value <;> simp at integer
  exact ⟨_, rfl⟩

theorem valid_date {e} (calendar : field e "calendar" = some (.atom "Elixir.Calendar.ISO"))
    (valid : Elixir.Shoddy.DateTimesLawsTest.«valid_date?/1» (.map e) = .ok (.atom "true")) :
    ∃ y m d, DateFields e y m d := by
  unfold Elixir.Shoddy.DateTimesLawsTest.«valid_date?/1» at valid
  simp only [getMapKeys_map, List.mapM_cons, List.mapM_nil] at valid
  cases day : field e "day" <;> cases month : field e "month" <;> cases year : field e "year" <;>
    simp [day, month, year, and_assoc] at valid
  obtain ⟨isYear, isMonth, isDay, monthLow, monthHigh, dayLow, dayHigh⟩ := valid
  obtain ⟨y, rfl⟩ := of_is_integer isYear
  obtain ⟨m, rfl⟩ := of_is_integer isMonth
  obtain ⟨d, rfl⟩ := of_is_integer isDay
  simp at monthLow monthHigh dayLow
  obtain ⟨c, length, short⟩ := days_in_month y m monthLow monthHigh
  simp [length] at dayHigh
  exact ⟨y, m, d, calendar, year, month, day, monthLow, monthHigh, dayLow, c, length, dayHigh, short⟩

theorem valid_time {e} (calendar : field e "calendar" = some (.atom "Elixir.Calendar.ISO"))
    (valid : Elixir.Shoddy.DateTimesLawsTest.«valid_time?/1» (.map e) = .ok (.atom "true")) :
    ∃ h i s u p, TimeFields e h i s u p := by
  unfold Elixir.Shoddy.DateTimesLawsTest.«valid_time?/1» at valid
  simp only [getMapKeys_map, List.mapM_cons, List.mapM_nil] at valid
  cases hour : field e "hour" <;> cases minute : field e "minute" <;> cases second : field e "second" <;>
    cases microsecond : field e "microsecond" <;> simp [hour, minute, second, microsecond] at valid
  unfold Elixir.Calendar.ISO.«valid_time?/4» at valid
  split at valid
  · rename_i u p
    rename_i h i s _ _ _ _
    cases h <;> simp at valid
    cases i <;> simp at valid
    cases s <;> simp at valid
    cases u <;> simp at valid
    cases p <;> simp at valid
    obtain ⟨hourLow, hourHigh, minuteLow, minuteHigh,
        secondLow, secondHigh, microLow, microHigh, digitsLow, digitsHigh⟩ :=
      valid
    exact ⟨_, _, _, _, _, calendar, hour, minute, second, microsecond, hourLow, hourHigh, minuteLow, minuteHigh,
      secondLow, secondHigh, microLow, microHigh, digitsLow, digitsHigh⟩
  · simp at valid

theorem valid {value : Term} (valid : Elixir.Shoddy.DateTimesLawsTest.«valid?/1» value = .ok (.atom "true")) :
    ∃ e kind n, value = .map e ∧ At e kind n := by
  unfold Elixir.Shoddy.DateTimesLawsTest.«valid?/1» at valid
  cases value
  case map e =>
    simp only [getMapKeys_map, List.mapM_cons, List.mapM_nil] at valid
    cases struct : field e "__struct__" <;> cases calendar : field e "calendar" <;>
      simp [struct, calendar] at valid
    split at valid
    · rename_i same
      simp only [List.cons.injEq, and_true] at same
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨y, m, d, date⟩ := valid_date calendar valid
      exact ⟨e, .date, _, rfl, .date struct date⟩
    split at valid
    · rename_i same
      simp only [List.cons.injEq, and_true] at same
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨h, i, s, u, p, time⟩ := valid_time calendar valid
      exact ⟨e, .time, _, rfl, .time struct time⟩
    split at valid
    · rename_i same
      simp only [List.cons.injEq, and_true] at same
      obtain ⟨rfl, rfl⟩ := same
      simp only [Except.andAlso_eq_true] at valid
      obtain ⟨y, m, d, date⟩ := valid_date calendar valid.1
      obtain ⟨h, i, s, u, p, time⟩ := valid_time calendar valid.2
      exact ⟨e, .naive, _, rfl, .naive struct date time⟩
    cases std : field e "std_offset" <;> cases utc : field e "utc_offset" <;> simp [std, utc] at valid
    split at valid
    · rename_i same
      simp only [List.cons.injEq, and_true] at same
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same
      simp only [Except.andAlso_eq_true] at valid
      obtain ⟨⟨⟨isUtc, isStd⟩, validDate⟩, validTime⟩ := valid
      obtain ⟨utcOffset, rfl⟩ := of_is_integer isUtc
      obtain ⟨stdOffset, rfl⟩ := of_is_integer isStd
      obtain ⟨y, m, d, date⟩ := valid_date calendar validDate
      obtain ⟨h, i, s, u, p, time⟩ := valid_time calendar validTime
      exact ⟨e, .dateTime, _, rfl, .dateTime struct date time utc std⟩
    · simp at valid
  all_goals simp [getMapKeys] at valid

theorem comparable {a b : Term}
    (comparable : Elixir.Shoddy.DateTimesLawsTest.«comparable?/2» a b = .ok (.atom "true")) :
    ∃ left right kind n k, a = .map left ∧ b = .map right ∧ At left kind n ∧ At right kind k := by
  have both : Elixir.Shoddy.DateTimesLawsTest.«valid?/1» a = .ok (.atom "true") ∧
      Elixir.Shoddy.DateTimesLawsTest.«valid?/1» b = .ok (.atom "true") := by
    unfold Elixir.Shoddy.DateTimesLawsTest.«comparable?/2» at comparable
    simp only [Except.guard_eq, Except.tryWith] at comparable
    repeat' split at comparable
    all_goals first
      | exact (Except.andAlso_eq_true _ _ _).mp comparable
      | simp at comparable
  obtain ⟨left, kind, n, rfl, first⟩ := valid both.1
  obtain ⟨right, kind', k, rfl, second⟩ := valid both.2
  have same : kind = kind' := by
    unfold Elixir.Shoddy.DateTimesLawsTest.«comparable?/2» at comparable
    have struct := first.struct
    have struct' := second.struct
    cases kind <;> cases kind' <;> first
      | rfl
      | simp [getMapKeys_map, struct, struct', Kind.name, Erlang.erlang.«=:=/2», Erlang.erlang.«and/2»] at comparable
  subst same
  exact ⟨left, right, kind, n, k, rfl, rfl, first, second⟩

theorem comparable_to {e kind n} {b : Term} (at_ : At e kind n)
    (compared : Elixir.Shoddy.DateTimesLawsTest.«comparable?/2» (.map e) b = .ok (.atom "true")) :
    ∃ right k, b = .map right ∧ At right kind k := by
  obtain ⟨left, right, kind', _, k, same, rfl, first, second⟩ := comparable compared
  cases same
  have struct := at_.struct
  rw [first.struct] at struct
  have : kind = kind' := by cases kind <;> cases kind' <;> simp [Kind.name] at struct ⊢
  subst this
  exact ⟨right, k, rfl, second⟩

end Points
