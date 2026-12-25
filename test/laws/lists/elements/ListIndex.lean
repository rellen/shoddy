module

public import ListEnum

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang

theorem nonzero (index : Nat) : (index : Int) + 1 ≠ 0 := by omega

theorem any_list (d : Dispatcher) (fn : Term) (test : Term → Bool) (xs : List Term)
    (decides : Decides d fn test xs) :
    Elixir.Enum.«any?/2» d (.list xs) fn = .ok (bool (xs.any test)) := by
  have loop : Elixir.Enum.«predicate_list/3» d (.list xs) (.atom "false") fn = .ok (bool (xs.any test)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have rest := ih fun y member => decides y (.tail _ member)
      have first := decides x (.head _)
      cases kept : test x <;> simp_all [Elixir.Enum.«predicate_list/3», «==/2», Term.equal_eq_decide, «not/1»]
  simp [Elixir.Enum.«any?/2», loop]

theorem flat_map_list (d : Dispatcher) (fn : Term) (result : Term → Term) (xs : List Term)
    (returns : ∀ x ∈ xs, d.pure fn #[x] =
      .ok (.list (if Same (result x) (.atom "nil") then [] else [result x]))) :
    Elixir.Enum.«flat_map/2» d (.list xs) fn =
      .ok (.list ((xs.map result).filter fun value => !isNil value)) := by
  have loop : Elixir.Enum.«flat_map_list/2» d (.list xs) fn =
      .ok (.list ((xs.map result).filter fun value => !isNil value)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have rest := ih fun y member => returns y (.tail _ member)
      have first := returns x (.head _)
      by_cases absent : Same (result x) (.atom "nil") <;>
        simp_all [isNil, Elixir.Enum.«flat_map_list/2»]
  simp [Elixir.Enum.«flat_map/2», loop]

theorem at_list (d : Dispatcher) (xs : List Term) (index : Nat) :
    Elixir.Enum.«at/2» d (.list xs) (.integer index) = .ok (xs[index]?.getD (.atom "nil")) := by
  have dropped (index : Nat) : Elixir.Enum.«drop_list/2» (.list xs) (.integer index) =
      .ok (.list (xs.drop index)) := by
    induction xs generalizing index with
    | nil =>
      cases index with
      | zero => simp [Elixir.Enum.«drop_list/2»]
      | succ index => simp [Elixir.Enum.«drop_list/2», nonzero index]
    | cons x xs ih =>
      cases index with
      | zero => simp [Elixir.Enum.«drop_list/2»]
      | succ index => simp [Elixir.Enum.«drop_list/2», ih, nonzero index]
  have positive : ¬ (index : Int) < 0 := by omega
  simp only [Elixir.Enum.«at/2», Elixir.Enum.«at/3», Elixir.Enum.«slice_forward/4»]
  simp [positive, Elixir.Enum.«amount_with_step/2», Elixir.Enum.«slice_list/4», dropped]
  rw [← List.head?_drop]
  cases xs.drop index <;> simp [Elixir.Enum.«take_list/2»]

theorem pop_at_list (xs : List Term) (index : Nat) (inside : index < xs.length) :
    Elixir.List.«pop_at/2» (.list xs) (.integer index) =
      .ok (.tuple #[xs[index], .list (xs.eraseIdx index)]) := by
  have loop (before : List Term) : Elixir.List.«do_pop_at/4» (.list xs) (.integer index) (.atom "nil") (.list before) =
      .ok (.tuple #[xs[index], .list (before.reverse ++ xs.eraseIdx index)]) := by
    induction xs generalizing index before with
    | nil => simp at inside
    | cons x xs ih =>
      cases index with
      | zero => simp [Elixir.List.«do_pop_at/4»]
      | succ index =>
        have rest := ih index (by simpa using inside) (x :: before)
        simp [Elixir.List.«do_pop_at/4», nonzero index] at rest ⊢
        exact rest
  have positive : ¬ (index : Int) < 0 := by omega
  simpa [Elixir.List.«pop_at/2», Elixir.List.«pop_at/3», positive] using loop []

theorem delete_at_list (xs : List Term) (index : Nat) (inside : index < xs.length) :
    Elixir.List.«delete_at/2» (.list xs) (.integer index) = .ok (.list (xs.eraseIdx index)) := by
  simp [Elixir.List.«delete_at/2», pop_at_list xs index inside, «element/2»]

theorem insert_at_list (xs : List Term) (index : Nat) (value : Term) (inside : index ≤ xs.length) :
    Elixir.List.«insert_at/3» (.list xs) (.integer index) value = .ok (.list (xs.insertIdx index value)) := by
  have loop : Elixir.List.«do_insert_at/3» (.list xs) (.integer index) value =
      .ok (.list (xs.insertIdx index value)) := by
    induction xs generalizing index with
    | nil =>
      have start : index = 0 := by simpa using inside
      subst start
      simp [Elixir.List.«do_insert_at/3»]
    | cons x xs ih =>
      cases index with
      | zero => simp [Elixir.List.«do_insert_at/3»]
      | succ index => simp [Elixir.List.«do_insert_at/3», nonzero index, ih index (by simpa using inside)]
  have positive : ¬ (index : Int) < 0 := by omega
  simp [Elixir.List.«insert_at/3», positive, loop]

end ListTerms
