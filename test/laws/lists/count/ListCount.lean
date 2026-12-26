module

public import ListMap
public import Elixir.Enum

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang

/-- The function returns the boolean `test` of each element of the list. -/
def Decides (d : Dispatcher) (fn : Term) (test : Term → Bool) (xs : List Term) : Prop :=
  ∀ x ∈ xs, d.pure fn #[x] = .ok (bool (test x))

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

end ListTerms
