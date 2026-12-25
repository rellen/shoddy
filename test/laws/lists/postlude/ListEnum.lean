module

public import ListMap
public import Elixir.Shoddy.Lists

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang

/-- The function returns the boolean `test` of each element of the list. -/
def Decides (d : Dispatcher) (fn : Term) (test : Term → Bool) (xs : List Term) : Prop :=
  ∀ x ∈ xs, d.pure fn #[x] = .ok (bool (test x))

theorem reject_list (d : Dispatcher) (fn : Term) (test : Term → Bool) (xs : List Term)
    (decides : Decides d fn test xs) :
    Elixir.Enum.«reject/2» d (.list xs) fn = .ok (.list (xs.filter (!test ·))) := by
  have loop : Elixir.Enum.«reject_list/2» d (.list xs) fn = .ok (.list (xs.filter (!test ·))) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have rest := ih fun y member => decides y (.tail _ member)
      have first := decides x (.head _)
      cases kept : test x <;> simp_all [Term.list, Elixir.Enum.«reject_list/2»]
  simp [Elixir.Enum.«reject/2», loop]

theorem member_list (d : Dispatcher) (x : Term) (xs : List Term) :
    Elixir.Enum.«__in__/2» d x (.list xs) = .ok (bool (decide (∃ y ∈ xs, Same y x))) := by
  simp only [Elixir.Enum.«__in__/2», «is_list/1_list», Lynx.Except.guard_ok, Erlang.lists.«member/2_list»]
  by_cases found : ∃ y ∈ xs, Same y x <;> simp only [Same] at found ⊢ <;> simp [found]

theorem count_list (depth : Nat) (fn : Term) (test : Term → Bool) (xs : List Term)
    (decides : Decides (.ofTable Erlang.program.fun_table depth) fn test xs) :
    Elixir.Enum.«count/2» (.ofTable Erlang.program.fun_table (depth + 1)) (.list xs) fn =
      .ok (.integer (xs.countP test)) := by
  have loop (offset : Nat) : Elixir.Enum.«-count/2-lists^foldl/2-/3»
      (.ofTable Erlang.program.fun_table (depth + 1)) (.list xs) (.integer offset)
      (.function false "Elixir.Enum" "-count/2-fun-0-" 2 #[fn]) =
        .ok (.integer (xs.countP test + offset : Nat)) := by
    induction xs generalizing offset with
    | nil => simp [Elixir.Enum.«-count/2-lists^foldl/2-/3», «is_function/2»]
    | cons x xs ih =>
      have rest := ih fun y member => decides y (.tail _ member)
      have first := decides x (.head _)
      cases kept : test x
      · simp [Elixir.Enum.«-count/2-lists^foldl/2-/3», Elixir.Enum.«-count/2-fun-0-/3», first, kept, rest]
      · have next := rest (offset + 1)
        simp [Elixir.Enum.«-count/2-lists^foldl/2-/3», Elixir.Enum.«-count/2-fun-0-/3», first, kept] at next ⊢
        rw [next]
        simp
        omega
  simpa [Elixir.Enum.«count/2»] using loop 0

theorem find_list (d : Dispatcher) (fn : Term) (test : Term → Bool) (xs : List Term)
    (decides : Decides d fn test xs) :
    Elixir.Enum.«find/2» d (.list xs) fn = .ok ((xs.find? test).getD (.atom "nil")) := by
  have loop : Elixir.Enum.«find_list/3» d (.list xs) (.atom "nil") fn =
      .ok ((xs.find? test).getD (.atom "nil")) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have rest := ih fun y member => decides y (.tail _ member)
      have first := decides x (.head _)
      cases kept : test x <;> simp_all [Elixir.Enum.«find_list/3»]
  simp [Elixir.Enum.«find/2», Elixir.Enum.«find/3», loop]

theorem compact_list (depth : Nat) (xs : List Term) :
    Elixir.Shoddy.Lists.«compact/1» (table (depth + 1)) (.list xs) = .ok (.list (xs.filter (!isNil ·))) := by
  have rejected := reject_list (table (depth + 1))
    (.function false "Elixir.Shoddy.Lists" "-compact/1-fun-0-" 1 #[]) isNil xs
    (fun x _ => by simp [Elixir.Shoddy.Lists.«-compact/1-fun-0-/1», equal_nil])
  simp [Elixir.Shoddy.Lists.«compact/1», rejected]

/-- The index of the first element for which the test is true, or `nil`. -/
def indexTerm : Option Nat → Term
  | some index => .integer index
  | none => .atom "nil"

theorem find_index_list (d : Dispatcher) (fn : Term) (test : Term → Bool) (xs : List Term)
    (decides : Decides d fn test xs) :
    Elixir.Enum.«find_index/2» d (.list xs) fn = .ok (indexTerm (xs.findIdx? test)) := by
  have loop (offset : Nat) : Elixir.Enum.«find_index_list/3» d (.list xs) (.integer offset) fn =
      .ok (indexTerm ((xs.findIdx? test).map (· + offset))) := by
    induction xs generalizing offset with
    | nil => rfl
    | cons x xs ih =>
      have rest := ih (fun y member => decides y (.tail _ member)) (offset + 1)
      have first := decides x (.head _)
      cases kept : test x
      · simp [Elixir.Enum.«find_index_list/3», first, kept, List.findIdx?_cons] at rest ⊢
        rw [rest]
        cases xs.findIdx? test <;> simp [indexTerm] <;> omega
      · simp [Elixir.Enum.«find_index_list/3», first, kept, List.findIdx?_cons, indexTerm]
  simpa [Elixir.Enum.«find_index/2»] using loop 0

/-- A list that passes `x not in list` is proper, and no element is equal to `x`. -/
theorem absent {d : Dispatcher} {x value : Term} (listed : «is_list/1» value = .ok (.atom "true"))
    (requires : (do let found ← Elixir.Enum.«__in__/2» d x value; «not/1» found) = .ok (.atom "true")) :
    ∃ xs, value = .list xs ∧ ∀ y ∈ xs, ¬ Same y x := by
  have shape (value : Term) (tested : Erlang.lists.«member/2» x value = .ok (.atom "false")) :
      ∃ xs, value = .list xs ∧ ∀ y ∈ xs, ¬ Same y x := by
    induction value using Lynx.Term.induct <;> simp only [Erlang.lists.«member/2»] at tested
    case nil => exact ⟨[], rfl, by simp⟩
    case cons head tail _ ih =>
      split at tested
      · simp at tested
      · rename_i different
        obtain ⟨xs, rfl, others⟩ := ih tested
        refine ⟨head :: xs, rfl, fun y member => ?_⟩
        rcases List.mem_cons.mp member with rfl | member
        · intro same
          exact different ((Term.equalExact_iff _ _ _).mpr same.symm)
        · exact others y member
    all_goals simp at tested
  simp only [Elixir.Enum.«__in__/2», listed, Lynx.Except.guard_ok, Lynx.Except.bind_eq_ok] at requires
  obtain ⟨found, tested, negated⟩ := requires
  unfold «not/1» at negated
  split at negated <;> simp at negated
  exact shape value tested

end ListTerms
