module

public import ListTerms
public import Elixir.Enum
public import Elixir.List
public import Erlang.program

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang

/-- The dispatcher of the translated program. -/
abbrev table (depth : Nat) : Dispatcher := .ofTable Erlang.program.fun_table depth

theorem proper {value : Term}
    (requires : (do let improper ← Elixir.List.«improper?/1» value; «not/1» improper) =
      .ok (.atom "true")) : ∃ xs, value = .list xs := by
  cases counted : «length/1» value with
  | ok count => exact of_list counted
  | error reason =>
    have listed : «is_list/1» value = .ok (.atom "true") ∨ «is_list/1» value = .ok (.atom "false") := by
      cases value <;> simp [«is_list/1»]
    rcases listed with listed | listed <;> cases reason <;>
      simp [Elixir.List.«improper?/1», counted, listed, «not/1»] at requires

/-- The function returns `result` of each element of the list. -/
def Returns (d : Dispatcher) (fn : Term) (result : Term → Term) (xs : List Term) : Prop :=
  ∀ x ∈ xs, d.pure fn #[x] = .ok (result x)

theorem map_list (d : Dispatcher) (fn : Term) (result : Term → Term) (xs : List Term)
    (arity : «is_function/2» fn (.integer 1) = .ok (.atom "true")) (returns : Returns d fn result xs) :
    Elixir.Enum.«map/2» d (.list xs) fn = .ok (.list (xs.map result)) := by
  have loop : Elixir.Enum.«-map/2-lists^map/1-/2» d (.list xs) fn = .ok (.list (xs.map result)) := by
    induction xs with
    | nil => simp [Elixir.Enum.«-map/2-lists^map/1-/2», arity]
    | cons x xs ih =>
      have rest := ih fun y member => returns y (.tail _ member)
      have first := returns x (.head _)
      simp_all [Term.list, Elixir.Enum.«-map/2-lists^map/1-/2»]
  simp [Elixir.Enum.«map/2», loop]

/-- The return value of a function for one element. -/
def result (d : Dispatcher) (fn x : Term) : Term :=
  match d.pure fn #[x] with
  | .ok value => value
  | .error _ => .nil

/-- If `Enum.map/2` returns, then the list is proper and the function returns for each element. -/
theorem map_returned {d : Dispatcher} {fn value found : Term} (listed : «is_list/1» value = .ok (.atom "true"))
    (returned : Elixir.Enum.«map/2» d value fn = .ok found) :
    ∃ xs, value = .list xs ∧ Returns d fn (result d fn) xs ∧ found = .list (xs.map (result d fn)) := by
  have shape (value found : Term) (returned : Elixir.Enum.«-map/2-lists^map/1-/2» d value fn = .ok found) :
      ∃ xs, value = .list xs ∧ Returns d fn (result d fn) xs ∧ found = .list (xs.map (result d fn)) := by
    induction value using Lynx.Term.induct generalizing found <;>
      rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def] at returned
    case nil =>
      simp only [Lynx.Except.guard_eq, Lynx.Except.tryWith, «error/2»] at returned
      repeat' split at returned
      all_goals first
        | (cases returned; exact ⟨[], rfl, by simp [Returns], rfl⟩)
        | cases returned
    case cons head tail _ ih =>
      simp only [Lynx.Except.bind_eq_ok] at returned
      obtain ⟨first, called, rest, others, built⟩ := returned
      obtain ⟨xs, rfl, returns, rfl⟩ := ih rest others
      cases built
      have same : result d fn head = first := by simp [result, called]
      refine ⟨head :: xs, rfl, ?_, by simp [same]⟩
      intro x member
      rcases List.mem_cons.mp member with rfl | member
      · rw [called, same]
      · exact returns x member
    all_goals simp [«error/2»] at returned
  simp [Elixir.Enum.«map/2», listed] at returned
  exact shape value found returned

/-- The function returns the values of a list, if `Enum.map/2` returns a list that is equal to the values. -/
theorem mapped {d : Dispatcher} {fn value values : Term} (listed : «is_list/1» value = .ok (.atom "true"))
    (requires : (do let found ← Elixir.Enum.«map/2» d value fn; «=:=/2» found values) = .ok (.atom "true")) :
    ∃ xs, value = .list xs ∧ Returns d fn (result d fn) xs ∧
      Same (.list (xs.map (result d fn))) values := by
  simp only [Lynx.Except.bind_eq_ok] at requires
  obtain ⟨found, returned, same⟩ := requires
  obtain ⟨xs, rfl, returns, rfl⟩ := map_returned listed returned
  refine ⟨xs, rfl, returns, ?_⟩
  by_cases equal : Same (.list (xs.map (result d fn))) values
  · exact equal
  · simp [exact, equal] at same

end ListTerms
