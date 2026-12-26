module

public import ListCount
public import Elixir.Enum

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang

theorem filter_list (d : Dispatcher) (fn : Term) (test : Term → Bool) (xs : List Term)
    (decides : Decides d fn test xs) :
    Elixir.Enum.«filter/2» d (.list xs) fn = .ok (.list (xs.filter test)) := by
  have loop : Elixir.Enum.«filter_list/2» d (.list xs) fn = .ok (.list (xs.filter test)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have rest := ih fun y member => decides y (.tail _ member)
      have first := decides x (.head _)
      cases kept : test x <;> simp_all [Elixir.Enum.«filter_list/2»]
  simp [Elixir.Enum.«filter/2», loop]

end ListTerms
