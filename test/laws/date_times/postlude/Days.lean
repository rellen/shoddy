module

public import Points

@[expose] public section

namespace Points

open Lynx Lynx.Term

/-- Each day of a cycle of 400 years is in the year that the calendar computes for it. A cycle starts on the first
day of March. -/
theorem day_of_year (day year : Int) (low : 0 ≤ day) (high : day < 146097)
    (computed : (day - day / 1460 + day / 36524 - day / 146096) / 365 = year) :
    0 ≤ day - (365 * year + year / 4 - year / 100) ∧ day - (365 * year + year / 4 - year / 100) < 366 ∧
      0 ≤ year ∧ year ≤ 399 ∧ (day - (365 * year + year / 4 - year / 100) = 365 →
        (year + 1) % 4 = 0 ∧ ((year + 1) % 100 = 0 → (year + 1) % 400 = 0)) := by
  have last : day = 146096 ∨ (day / 146096 = 0 ∧ day < 146096) := by omega
  rcases last with rfl | ⟨notLast, high'⟩
  · simp at computed
    subst computed
    decide
  rw [notLast] at computed
  have century : day / 36524 = 0 ∨ day / 36524 = 1 ∨ day / 36524 = 2 ∨ day / 36524 = 3 := by omega
  have century' : year / 100 = 0 ∨ year / 100 = 1 ∨ year / 100 = 2 ∨ year / 100 = 3 := by omega
  have rest : year % 4 = 0 ∨ year % 4 = 1 ∨ year % 4 = 2 ∨ year % 4 = 3 := by omega
  have order := Int.lt_trichotomy (day / 1460) (year / 4 + day / 36524)
  rcases century with century | century | century | century <;>
    rcases century' with century' | century' | century' | century' <;> try omega
  all_goals rcases order with order | order | order <;> rcases rest with rest | rest | rest | rest <;> omega

theorem tdiv_below (a k : Int) (positive : 0 < k) (negative : a < 0) : (a - (k - 1)).tdiv k = a / k := by
  rw [show a - (k - 1) = -(k - 1 - a) by omega, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  have identity := Int.emod_add_mul_ediv a k
  have low := Int.emod_nonneg a (show k ≠ 0 by omega)
  have high := Int.emod_lt_of_pos a positive
  rw [show k - 1 - a = (k - 1 - a % k) + k * -(a / k) by rw [Int.mul_neg]; omega,
    Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  omega

/-- The count of days in a month. -/
def monthLength (y m : Int) : Int :=
  if m = 2 then if y % 4 = 0 ∧ (y % 100 = 0 → y % 400 = 0) then 29 else 28
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

theorem tmod_zero (y k : Int) : (y.tmod k = 0) = (y % k = 0) := by
  simp only [← Int.dvd_iff_tmod_eq_zero, ← Int.dvd_iff_emod_eq_zero]

theorem days_in_month_returns (y m : Int) (low : 1 ≤ m) (high : m ≤ 12) :
    Elixir.Calendar.ISO.«days_in_month/2» (.integer y) (.integer m) = .ok (.integer (monthLength y m)) := by
  have choices : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨
    m = 11 ∨ m = 12 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inl =>
    by_cases four : y % 4 = 0 <;> by_cases hundred : y % 100 = 0 <;>
      by_cases cycle : y % 400 = 0 <;>
      simp [Elixir.Calendar.ISO.«days_in_month/2», Elixir.Calendar.ISO.«days_in_month_guarded/2»,
        Elixir.Calendar.ISO.«leap_year?/1», -Erlang.erlang.«rem/2_nonneg», tmod_zero, monthLength, four, hundred, cycle]
  all_goals simp [Elixir.Calendar.ISO.«days_in_month/2», Elixir.Calendar.ISO.«days_in_month_guarded/2», monthLength]

/-- The date that has the given count of days before it. -/
structure Civil (n y m d : Int) : Prop where
  returned : Elixir.Calendar.ISO.«date_from_iso_days/1» (.integer n) = .ok (.tuple #[.integer y, .integer m, .integer d])
  monthLow : 1 ≤ m
  monthHigh : m ≤ 12
  dayLow : 1 ≤ d
  dayHigh : d ≤ monthLength y m
  days : isoDays y m d = n

theorem date_from_iso_days (n : Int) : ∃ y m d, Civil n y m d := by
  obtain ⟨era, eraDef⟩ : ∃ era, (n - 60) / 146097 = era := ⟨_, rfl⟩
  obtain ⟨day, dayDef⟩ : ∃ day, n - 60 - era * 146097 = day := ⟨_, rfl⟩
  obtain ⟨year, yearDef⟩ : ∃ year, (day - day / 1460 + day / 36524 - day / 146096) / 365 = year := ⟨_, rfl⟩
  have low : 0 ≤ day := by omega
  have high : day < 146097 := by omega
  obtain ⟨dayLow, dayHigh, yearLow, yearHigh, leap⟩ := day_of_year day year low high yearDef
  obtain ⟨rest, restDef⟩ : ∃ rest, day - (365 * year + year / 4 - year / 100) = rest := ⟨_, rfl⟩
  rw [restDef] at dayLow dayHigh leap
  obtain ⟨month, monthDef⟩ : ∃ month, (5 * rest + 2) / 153 = month := ⟨_, rfl⟩
  have exact {a b : Int} (k : Int) (nonnegative : 0 ≤ a) (same : a / k = b) : a.tdiv k = b := by
    rw [Int.tdiv_eq_ediv_of_nonneg nonnegative, same]
  have monthLow : 0 ≤ month := by omega
  have monthHigh : month ≤ 11 := by omega
  have returned : Elixir.Calendar.ISO.«date_from_iso_days/1» (.integer n) =
      .ok (.tuple #[.integer (if month < 10 then year + era * 400 else year + era * 400 + 1),
        .integer (if month < 10 then month + 3 else month - 9), .integer (rest - (153 * month + 2) / 5 + 1)]) := by
    have era' : (if 0 ≤ n - 60 then (n - 60).tdiv 146097 else (n - 60 - 146097 + 1).tdiv 146097) = era := by
      split
      · rw [Int.tdiv_eq_ediv_of_nonneg ‹_›, eraDef]
      · rw [show n - 60 - 146097 + 1 = n - 60 - (146097 - 1) by omega, tdiv_below _ _ (by omega) (by omega), eraDef]
    have a := exact 1460 low rfl
    have b := exact 36524 low rfl
    have c := exact 146096 low rfl
    have d := exact 365 (by omega) yearDef
    have f := exact 4 yearLow rfl
    have g := exact 100 yearLow rfl
    have h := exact 153 (by omega) monthDef
    have i := exact 5 (show 0 ≤ 153 * month + 2 by omega) rfl
    unfold Elixir.Calendar.ISO.«date_from_iso_days/1»
    by_cases positive : 60 ≤ n <;> by_cases early : month < 10
    all_goals
      have after : ¬ month + 3 ≤ 2 := by omega
      have before : (month - 9 ≤ 2) = True := by simp; omega
      simp only [Int.sub_nonneg, positive, ↓reduceIte] at era'
      simp [Erlang.erlang.«div/2», -Erlang.erlang.«div/2_nonneg», positive, era', dayDef, a, b, c, d, f, g, restDef, h, i, early,
        after, before]
  refine ⟨_, _, _, returned, ?_, ?_, ?_, ?_, ?_⟩
  · split <;> omega
  · split <;> omega
  · omega
  · clear yearDef eraDef dayDef restDef returned
    have months : month = 0 ∨ month = 1 ∨ month = 2 ∨ month = 3 ∨ month = 4 ∨ month = 5 ∨ month = 6 ∨ month = 7 ∨
      month = 8 ∨ month = 9 ∨ month = 10 ∨ month = 11 := by omega
    rcases months with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [monthLength] <;> try omega
  · clear yearDef leap monthDef returned
    have era' : (if 0 ≤ year + era * 400 then (year + era * 400).tdiv 400
        else (year + era * 400 - 399).tdiv 400) = era := by
      split
      · rw [Int.tdiv_eq_ediv_of_nonneg ‹_›]; omega
      · rw [show (399 : Int) = 400 - 1 by rfl, tdiv_below _ _ (by omega) (by omega)]; omega
    have shifted : (if (if month < 10 then month + 3 else month - 9) ≤ 2 then
        (if month < 10 then year + era * 400 else year + era * 400 + 1) - 1
        else if month < 10 then year + era * 400 else year + era * 400 + 1) = year + era * 400 := by
      split <;> split at * <;> omega
    have prime : (if 2 < (if month < 10 then month + 3 else month - 9) then
        (if month < 10 then month + 3 else month - 9) - 3
        else (if month < 10 then month + 3 else month - 9) + 9) = month := by
      split <;> split at * <;> omega
    simp only [isoDays, shifted, prime, era', Int.add_sub_cancel, exact 4 yearLow rfl, exact 100 yearLow rfl,
      exact 5 (show 0 ≤ 153 * month + 2 by omega) rfl]
    omega
