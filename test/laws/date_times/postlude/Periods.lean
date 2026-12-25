module

public import Points

@[expose] public section

namespace Points

open Lynx Lynx.Term

theorem and_truth (p q : Prop) [Decidable p] [Decidable q] (badbool : Bool) :
    Except.andAlso (.ok (truth p)) (.ok (truth q)) badbool = .ok (truth (p ∧ q)) := by
  by_cases holds : p <;> simp [holds]

theorem or_truth (p q : Prop) [Decidable p] [Decidable q] (badbool : Bool) :
    Except.orElse (.ok (truth p)) (.ok (truth q)) badbool = .ok (truth (p ∨ q)) := by
  by_cases holds : p <;> simp [holds]

theorem same_truth (p q : Prop) [Decidable p] [Decidable q] :
    Erlang.erlang.«=:=/2» (truth p) (truth q) = .ok (truth (p ↔ q)) := by
  by_cases holds : p <;> by_cases holds' : q <;> simp [holds, holds', Erlang.erlang.«=:=/2»]

theorem other_truth (p q : Prop) [Decidable p] [Decidable q] :
    Erlang.erlang.«/=/2» (truth p) (truth q) = .ok (truth (¬(p ↔ q))) := by
  by_cases holds : p <;> by_cases holds' : q <;> simp [holds, holds', Erlang.erlang.«/=/2»]

theorem truth_holds (p : Prop) [Decidable p] : (.ok (truth p) : Except Exception Term) = .ok (.atom "true") ↔ p := by
  by_cases holds : p <;> simp [holds]

theorem not_truth (p : Prop) [Decidable p] : Erlang.erlang.«not/1» (truth p) = .ok (truth (¬ p)) := by
  by_cases holds : p <;> simp [holds, Erlang.erlang.«not/1»]

theorem between {depth kind value first last v a b} (at_ : At value kind v) (atFirst : At first kind a)
    (atLast : At last kind b) :
    Elixir.Shoddy.DateTimes.«between?/3» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map value)
      (.map first) (.map last) = .ok (truth (a ≤ v ∧ v < b)) := by
  have before := library_before (depth := depth) at_ atFirst
  have before' := library_before (depth := depth) at_ atLast
  have struct := at_.struct
  have struct' := atFirst.struct
  have struct'' := atLast.struct
  cases kind <;> simp only [Kind.name] at * <;>
    simp [Elixir.Shoddy.DateTimes.«between?/3», getMapKeys_map, struct, struct', struct'', before, before',
      Erlang.erlang.«=:=/2», Erlang.erlang.«and/2»] <;>
    by_cases early : v < a <;> simp [early, Int.not_lt.mp, Int.not_le.mpr]

theorem within {depth kind value first last v a b} (at_ : At value kind v) (atFirst : At first kind a)
    (atLast : At last kind b) :
    Elixir.Shoddy.DateTimes.«within?/3» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map value)
      (.map first) (.map last) = .ok (truth (a ≤ v ∧ v ≤ b)) := by
  have before := library_before (depth := depth) at_ atFirst
  have before' := library_before (depth := depth) atLast at_
  have struct := at_.struct
  have struct' := atFirst.struct
  have struct'' := atLast.struct
  cases kind <;> simp only [Kind.name] at * <;>
    simp [Elixir.Shoddy.DateTimes.«within?/3», getMapKeys_map, struct, struct', struct'', before, before',
      Erlang.erlang.«=:=/2», Erlang.erlang.«and/2»] <;>
    by_cases early : v < a <;> by_cases late : b < v <;>
      simp [Erlang.erlang.«not/1», early, late, Int.not_lt.mp, Int.not_le.mpr]
theorem within_nil {depth kind value first v a} (at_ : At value kind v) (atFirst : At first kind a) :
    Elixir.Shoddy.DateTimes.«within?/3» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map value)
      (.map first) (.atom "nil") = .ok (truth (a ≤ v)) := by
  have before := library_before (depth := depth) at_ atFirst
  have struct := at_.struct
  have struct' := atFirst.struct
  cases kind <;> simp only [Kind.name] at * <;>
    simp [Elixir.Shoddy.DateTimes.«within?/3», getMapKeys_map, struct, struct', before, Erlang.erlang.«=:=/2»,
      Erlang.erlang.«and/2», not_truth] <;>
    by_cases early : v < a <;> simp [early, Int.not_lt.mp, Int.not_le.mpr]

theorem overlap {depth kind firstA lastA firstB lastB a b c d} (atFirstA : At firstA kind a) (atLastA : At lastA kind b)
    (atFirstB : At firstB kind c) (atLastB : At lastB kind d) :
    Elixir.Shoddy.DateTimes.«overlap?/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1))
      (.tuple #[.map firstA, .map lastA]) (.tuple #[.map firstB, .map lastB]) =
      .ok (truth (a < b ∧ c < d ∧ a < d ∧ c < b)) := by
  have before := library_before (depth := depth) atFirstA atLastA
  have before' := library_before (depth := depth) atFirstB atLastB
  have before'' := library_before (depth := depth) atFirstA atLastB
  have before''' := library_before (depth := depth) atFirstB atLastA
  have struct := atFirstA.struct
  have struct' := atLastA.struct
  have struct'' := atFirstB.struct
  have struct''' := atLastB.struct
  cases kind <;> simp only [Kind.name] at * <;>
    simp [Elixir.Shoddy.DateTimes.«overlap?/2», getMapKeys_map, struct, struct', struct'', struct''', before, before',
      before'', before''', Erlang.erlang.«=:=/2», Erlang.erlang.«and/2»] <;>
    by_cases one : a < b <;> by_cases two : c < d <;> by_cases three : a < d <;> simp [one, two, three]

end Points
