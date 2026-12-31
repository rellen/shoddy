module

public import Binaries
public import Elixir.Enum
public import Elixir.Shoddy.Parse
public import Elixir.Shoddy.EnvLawsTest
public import Erlang.program

public section

namespace Parsers

open Lynx Elixir.Shoddy.Parse

/-- The dispatcher of the laws. -/
abbrev run (depth : Nat) : Dispatcher := Dispatcher.ofTable Erlang.program.fun_table depth

/-- The keyword list that `one_of/2` makes from a list of atoms. -/
abbrev pairs (names : List String) : Term := .list (names.map fun name => .tuple #[.atom name, .atom name])

theorem true_counts : Except.andAlso (Erlang.erlang.«/=/2» (.atom "true") (.atom "nil"))
    (Erlang.erlang.«/=/2» (.atom "true") (.atom "false")) = .ok (.atom "true") := rfl

theorem false_is_not_true : Erlang.erlang.«==/2» (.atom "false") (.atom "true") = .ok (.atom "false") := rfl

theorem boolean_ok {d : Dispatcher} {text lists value : Term}
    (returned : «boolean/2» d text lists = .ok (.tuple #[.atom "ok", value])) :
    value = .atom "true" ∨ value = .atom "false" := by
  unfold «boolean/2» at returned
  simp only [Except.guard_eq, Except.tryWith] at returned
  split at returned
  · split at returned
    · simp only [Except.bind_eq_ok] at returned
      obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, returned⟩ := returned
      repeat' first
        | obtain ⟨_, -, returned⟩ := (Except.bind_eq_ok _ _ _).mp returned
        | split at returned
      all_goals first
        | (simp at returned; done)
        | (simp at returned; simp [← returned])
    · cases returned
  · cases returned
  · cases returned

theorem all_atoms {depth : Nat} {list : Term} (proper : Erlang.erlang.«is_list/1» list = .ok (.atom "true"))
    (all : Elixir.Enum.«all?/2» (run depth) list (.function true "erlang" "is_atom" 1 #[]) = .ok (.atom "true")) :
    ∃ names : List String, list = .list (names.map .atom) := by
  simp only [Elixir.Enum.«all?/2», proper, Except.guard_ok] at all
  clear proper
  induction list using Term.induct <;> rw [Elixir.Enum.«predicate_list/3».eq_def] at all
  case nil => exact ⟨[], rfl⟩
  case cons head tail _ ih =>
    cases head <;>
      simp [Elixir.Shoddy.EnvLawsTest.«erlang:is_atom/1», Erlang.erlang.«not/1», false_is_not_true] at all
    obtain ⟨names, rfl⟩ := ih all
    exact ⟨_ :: names, rfl⟩
  all_goals simp at all

theorem allowed_atoms (depth : Nat) (names : List String) :
    «allowed_pairs!/1» (run depth) (.list (names.map .atom)) = .ok (pairs names) := by
  have all : Elixir.Enum.«all?/2» (run depth) (.list (names.map .atom))
      (.function true "erlang" "is_atom" 1 #[]) = .ok (.atom "true") := by
    simp only [Elixir.Enum.«all?/2», Erlang.erlang.«is_list/1_list», Term.true, Except.guard_ok]
    induction names with
    | nil => rfl
    | cons name rest ih =>
      simp only [List.map_cons]; rw [Elixir.Enum.«predicate_list/3».eq_def]
      simp [Elixir.Shoddy.EnvLawsTest.«erlang:is_atom/1», ih]
  have mapped : Elixir.Enum.«map/2» (run depth) (.list (names.map .atom))
      (.function false "Elixir.Shoddy.Parse" "-allowed_pairs!/1-fun-0-" 1 #[]) = .ok (pairs names) := by
    clear all
    simp only [Elixir.Enum.«map/2», Erlang.erlang.«is_list/1_list», Term.true, Except.guard_ok]
    induction names with
    | nil => rfl
    | cons name rest ih =>
      simp only [List.map_cons]; rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
      simp only [Erlang.program.«Elixir.Shoddy.Parse:-allowed_pairs!/1-fun-0-/1».pure,
        «-allowed_pairs!/1-fun-0-/1», ih]
      simp [pairs]
  simp [«allowed_pairs!/1», all, mapped, true_counts]

theorem found {depth : Nat} {text : ByteArray} {value : Term} {names : List String}
    (returned : «find_allowed/2» (run depth) (pairs names) (Binaries.bin text) =
      .ok (.tuple #[.atom "ok", value])) : ∃ name ∈ names, value = .atom name := by
  simp only [«find_allowed/2», Elixir.Enum.«find_value/3», Erlang.erlang.«is_list/1_list», Term.true,
    Except.guard_ok, Except.pure_eq_ok, Except.ok_bind] at returned
  induction names with
  | nil =>
    rw [Elixir.Enum.«find_value_list/3».eq_def] at returned
    simp [pairs] at returned
  | cons name rest ih =>
    simp only [pairs, List.map_cons] at returned
    rw [Elixir.Enum.«find_value_list/3».eq_def] at returned
    by_cases same : name.toByteArray = text
    · simp [«-find_allowed/2-fun-0-/2», Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2», same,
        Term.compareExact_step, Term.Compare.compareStep] at returned
      exact ⟨name, by simp, returned.symm⟩
    · simp [«-find_allowed/2-fun-0-/2», Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2», same,
        Binaries.eq_bin, Term.compareExact_step, Term.Compare.compareStep] at returned
      obtain ⟨other, listed, rfl⟩ := ih returned
      exact ⟨other, by simp [listed], rfl⟩

theorem one_of_ok {depth : Nat} {text : ByteArray} {value : Term} {names : List String}
    (returned : «one_of/2» (run depth) (Binaries.bin text) (.list (names.map .atom)) =
      .ok (.tuple #[.atom "ok", value])) : ∃ name ∈ names, value = .atom name := by
  simp only [«one_of/2», Erlang.erlang.«is_list/1_list», Term.true, Except.guard_ok, allowed_atoms, Except.ok_bind,
    Except.bind_eq_ok] at returned
  obtain ⟨_, -, returned⟩ := returned
  split at returned
  · simp at returned
  · exact found returned
  · simp at returned

theorem in_atoms (d : Dispatcher) {name : String} {names : List String} (listed : name ∈ names) :
    Elixir.Enum.«__in__/2» d (.atom name) (.list (names.map .atom)) = .ok (.atom "true") := by
  simp [Elixir.Enum.«__in__/2», listed]

theorem not_in_atoms (d : Dispatcher) {value : Term} {names : List String}
    (absent : ¬ ∃ name ∈ names, value = .atom name) :
    Elixir.Enum.«__in__/2» d value (.list (names.map .atom)) = .ok (.atom "false") := by
  have none : ∀ name ∈ names, value ≠ .atom name := fun name listed same => absent ⟨name, listed, same⟩
  have other : ¬ ∃ x ∈ names.map Term.atom, Term.compareExact (Term.fuel x value) x value = .eq := by
    rintro ⟨_, listed, same⟩
    obtain ⟨name, member, rfl⟩ := List.mem_map.mp listed
    exact none name member ((Term.compareExact_eq_atom _ _).mp (Term.compareExact_eq_symm same))
  simp only [Elixir.Enum.«__in__/2», Erlang.lists.«member/2_list», other]
  simp

end Parsers

end
