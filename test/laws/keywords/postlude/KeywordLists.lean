module

public import Erlang.program

@[expose] public section

namespace Elixir.Shoddy.KeywordsLawsTest

open Lynx Elixir.Keyword

/-- The term of a keyword list with these entries. -/
def kw (entries : List (String × Term)) : Term :=
  Term.list (entries.map fun entry => .tuple #[.atom entry.1, entry.2])

@[simp] theorem kw_nil : kw [] = .nil := rfl

@[local simp] theorem kw_cons (entry : String × Term) (rest : List (String × Term)) :
    kw (entry :: rest) = .cons (.tuple #[.atom entry.1, entry.2]) (kw rest) := rfl

@[simp] theorem is_list_kw (entries : List (String × Term)) :
    Erlang.erlang.«is_list/1» (kw entries) = .ok (.atom "true") :=
  Erlang.erlang.«is_list/1_list» _

theorem of_keyword {term : Term} (test : «keyword?/1» term = .ok (.atom "true")) :
    ∃ entries, term = kw entries := by
  fun_induction «keyword?/1» term with
  | case1 key value rest ih =>
    obtain ⟨entries, rfl⟩ := ih test
    exact ⟨(key, value) :: entries, rfl⟩
  | case2 => exact ⟨[], rfl⟩
  | case3 => simp at test

theorem of_atom {term : Term} (test : Erlang.erlang.«is_atom/1» term = .ok (.atom "true")) :
    ∃ name, term = .atom name := by
  cases term <;> simp [Erlang.erlang.«is_atom/1»] at test ⊢

/-- The entries for other keys. -/
def others (key : String) (entries : List (String × Term)) : List (String × Term) :=
  entries.filter fun entry => entry.1 ≠ key

theorem delete_key_kw (key : String) (entries : List (String × Term)) :
    «delete_key/2» (kw entries) (.atom key) = .ok (kw (others key entries)) := by
  induction entries with
  | nil => simp [«delete_key/2», others]
  | cons entry rest ih =>
    rw [kw_cons, «delete_key/2»]
    by_cases same : entry.1 = key
    · simp [same, ih, others, Erlang.erlang.«=:=/2»]
    · simp [same, Ne.symm same, ih, others, Erlang.erlang.«=:=/2»]

theorem keyfind_kw (key : String) (entries : List (String × Term)) :
    Erlang.lists.«keyfind/3» (.atom key) (.integer 1) (kw entries) =
      .ok (match entries.find? fun entry => entry.1 = key with
        | some entry => .tuple #[.atom entry.1, entry.2]
        | none => .atom "false") := by
  induction entries with
  | nil => simp [Erlang.lists.«keyfind/3»]
  | cons entry rest ih =>
    by_cases same : entry.1 = key <;> simp [Erlang.lists.«keyfind/3», same, ih]

theorem others_of_absent {key : String} {entries : List (String × Term)}
    (absent : (entries.find? fun entry => entry.1 = key) = none) : others key entries = entries := by
  simpa [others, List.filter_eq_self] using absent

theorem delete_kw (key : String) (entries : List (String × Term)) :
    «delete/2» (kw entries) (.atom key) = .ok (kw (others key entries)) := by
  simp only [«delete/2», is_list_kw, Erlang.lists.«keymember/3», keyfind_kw]
  cases found : entries.find? fun entry => entry.1 = key with
  | some entry => simp [delete_key_kw]
  | none => simp [others_of_absent found]

theorem put_kw (key : String) (value : Term) (entries : List (String × Term)) :
    «put/3» (kw entries) (.atom key) value = .ok (kw ((key, value) :: others key entries)) := by
  simp only [«put/3», is_list_kw, Erlang.lists.«keymember/3», keyfind_kw]
  cases found : entries.find? fun entry => entry.1 = key with
  | some entry => simp [delete_key_kw]
  | none => simp [others_of_absent found]

theorem get_kw (key : String) (entries : List (String × Term)) :
    «get/2» (kw entries) (.atom key) =
      .ok (match entries.find? fun entry => entry.1 = key with
        | some entry => entry.2
        | none => .atom "nil") := by
  simp only [«get/2», «get/3», is_list_kw, keyfind_kw]
  cases found : entries.find? fun entry => entry.1 = key with
  | some entry =>
    have same : entry.1 = key := by simpa using List.find?_some found
    simp [same]
  | none => simp

theorem reverse_list (elements : List Term) :
    Erlang.lists.«reverse/1» (Term.list elements) = .ok (Term.list elements.reverse) := by
  match elements with
  | [] => simp [Erlang.lists.«reverse/1»]
  | [_] => simp [Erlang.lists.«reverse/1»]
  | [_, _] => simp [Erlang.lists.«reverse/1»]
  | first :: second :: third :: rest =>
    have reversed := Erlang.lists.«reverse/2_lists» (third :: rest) [second, first]
    simpa [Erlang.lists.«reverse/1»] using reversed

theorem get_values_kw (key : String) (entries : List (String × Term)) :
    «get_values/2» (kw entries) (.atom key) =
      .ok (Term.list ((entries.filter fun entry => entry.1 = key).map Prod.snd)) := by
  have collected (found : List Term) : «get_values/3» (kw entries) (.atom key) (Term.list found) =
      .ok (Term.list (found.reverse ++ (entries.filter fun entry => entry.1 = key).map Prod.snd)) := by
    induction entries generalizing found with
    | nil => simp [«get_values/3», reverse_list]
    | cons entry rest ih =>
      rw [kw_cons, «get_values/3»]
      by_cases same : entry.1 = key
      · simpa [same, Erlang.erlang.«=:=/2»] using ih (entry.2 :: found)
      · simp [same, Ne.symm same, ih, Erlang.erlang.«=:=/2»]
  simpa [«get_values/2»] using collected []

theorem replaced_kw (key : String) (value : Term) (entries : List (String × Term)) :
    «replaced?/4» (kw ((key, value) :: others key entries)) (kw entries) (.atom key) value =
      .ok (.atom "true") := by
  have single : (((key, value) :: others key entries).filter fun entry => entry.1 = key) = [(key, value)] := by
    simp [others, List.filter_eq_nil_iff]
  simp only [«replaced?/4», get_values_kw, delete_kw, single]
  simp [others]

/-- The entries with a value that is not `nil`. -/
def present (entries : List (String × Term)) : List (String × Term) :=
  entries.filter fun entry => !(entry.2 matches .atom "nil")

theorem compact_kw (depth : Nat) (entries : List (String × Term)) :
    Elixir.Shoddy.Keywords.«compact/1» (Dispatcher.ofTable Erlang.program.fun_table depth) (kw entries) =
      .ok (kw (present entries)) := by
  have kept : «do_reject/2» (Dispatcher.ofTable Erlang.program.fun_table depth) (kw entries)
      (.function false "Elixir.Shoddy.Keywords" "-compact/1-fun-0-" 1 #[]) = .ok (kw (present entries)) := by
    induction entries with
    | nil => simp [«do_reject/2», present]
    | cons entry rest ih =>
      rw [kw_cons, «do_reject/2»]
      by_cases empty : entry.2 = .atom "nil" <;>
        simp [Elixir.Shoddy.Keywords.«-compact/1-fun-0-/1», Erlang.erlang.«==/2», empty, ih, present]
  simp [Elixir.Shoddy.Keywords.«compact/1», «reject/2», Erlang.erlang.«is_function/2», kept]

theorem no_nil_kw (entries : List (String × Term)) :
    «no_nil?/1» (kw entries) = .ok (.atom "true") ↔ present entries = entries := by
  induction entries with
  | nil => simp [«no_nil?/1», present]
  | cons entry rest ih =>
    rw [present, List.filter_eq_self] at ih ⊢
    by_cases empty : entry.2 = .atom "nil" <;>
      simp [«no_nil?/1», Erlang.erlang.«=/=/2», empty, ih]

end Elixir.Shoddy.KeywordsLawsTest

end
