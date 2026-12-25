module

public import Binaries
public import Elixir.Shoddy.Parse
public import Elixir.Shoddy.ParseLawsTest
public import Erlang.program

@[expose] public section

namespace Choices

open Lynx Elixir.Shoddy.Parse

/-- The dispatcher of the laws. -/
abbrev run (depth : Nat) : Dispatcher := Dispatcher.ofTable Erlang.program.fun_table depth

/-- The list of the binaries with these bytes. -/
abbrev texts (values : List ByteArray) : Term := .list (values.map Binaries.bin)

/-- The keyword list with these entries. -/
abbrev choices (pairs : List (String × Term)) : Term :=
  .list (pairs.map fun pair => .tuple #[.atom pair.1, pair.2])

/-- The answer `true` or `false` of Elixir. -/
abbrev answer (value : Prop) [Decidable value] : Term := if value then .atom "true" else .atom "false"

theorem same_bin (a b : ByteArray) :
    Term.compareExact (Term.fuel (Binaries.bin a) (Binaries.bin b)) (Binaries.bin a) (Binaries.bin b) = .eq ↔ a = b := by
  constructor
  · intro same
    have := Term.eq_of_canonical (.bitstring _ _ _) (.bitstring _ _ _) same
    simpa using this
  · rintro rfl
    simp

theorem in_texts (d : Dispatcher) (text : ByteArray) (values : List ByteArray) :
    Elixir.Enum.«__in__/2» d (Binaries.bin text) (texts values) = .ok (answer (text ∈ values)) := by
  have found : (∃ x ∈ values.map Binaries.bin, Term.compareExact (Term.fuel x (Binaries.bin text)) x
      (Binaries.bin text) = .eq) ↔ text ∈ values := by
    constructor
    · rintro ⟨_, listed, same⟩
      obtain ⟨value, member, rfl⟩ := List.mem_map.mp listed
      exact (same_bin value text).mp same ▸ member
    · exact fun member => ⟨_, List.mem_map_of_mem member, (same_bin text text).mpr rfl⟩
  simp only [Elixir.Enum.«__in__/2», Erlang.lists.«member/2_list», found]
  simp [answer]

theorem in_atoms (d : Dispatcher) (name : String) (names : List String) :
    Elixir.Enum.«__in__/2» d (.atom name) (.list (names.map .atom)) = .ok (answer (name ∈ names)) := by
  simp [Elixir.Enum.«__in__/2», answer]

theorem false_is_not_true : Erlang.erlang.«==/2» (.atom "false") (.atom "true") = .ok (.atom "false") := rfl

theorem true_is_not_false : Erlang.erlang.«==/2» (.atom "true") (.atom "false") = .ok (.atom "false") := rfl

theorem true_counts : Except.andAlso (Erlang.erlang.«/=/2» (.atom "true") (.atom "nil"))
    (Erlang.erlang.«/=/2» (.atom "true") (.atom "false")) = .ok (.atom "true") := rfl

theorem false_fails : Except.andAlso (Erlang.erlang.«/=/2» (.atom "false") (.atom "nil"))
    (Erlang.erlang.«/=/2» (.atom "false") (.atom "false")) = .ok (.atom "false") := rfl

theorem not_true : Erlang.erlang.«not/1» (.atom "true") = .ok (.atom "false") := rfl

theorem not_false : Erlang.erlang.«not/1» (.atom "false") = .ok (.atom "true") := rfl

theorem all_texts {depth : Nat} {list : Term} (proper : Erlang.erlang.«is_list/1» list = .ok (.atom "true"))
    (all : Elixir.Enum.«all?/2» (run depth) list (.function true "erlang" "is_binary" 1 #[]) = .ok (.atom "true")) :
    ∃ values, list = texts values := by
  simp only [Elixir.Enum.«all?/2», proper, Except.guard_ok] at all
  clear proper
  induction list using Term.induct <;> rw [Elixir.Enum.«predicate_list/3».eq_def] at all
  case nil => exact ⟨[], rfl⟩
  case cons head tail _ ih =>
    by_cases string : Erlang.erlang.«is_binary/1» head = .ok (.atom "true")
    · obtain ⟨bytes, rfl⟩ := Binaries.of_is_binary string
      simp [«erlang:is_binary/1»] at all
      obtain ⟨values, rfl⟩ := ih all
      exact ⟨bytes :: values, rfl⟩
    · simp [«erlang:is_binary/1», Binaries.not_binary string, false_is_not_true, not_true] at all
  all_goals simp at all

theorem all_atoms {depth : Nat} {list : Term} (proper : Erlang.erlang.«is_list/1» list = .ok (.atom "true"))
    (all : Elixir.Enum.«all?/2» (run depth) list (.function true "erlang" "is_atom" 1 #[]) = .ok (.atom "true")) :
    ∃ names : List String, list = .list (names.map .atom) := by
  simp only [Elixir.Enum.«all?/2», proper, Except.guard_ok] at all
  clear proper
  induction list using Term.induct <;> rw [Elixir.Enum.«predicate_list/3».eq_def] at all
  case nil => exact ⟨[], rfl⟩
  case cons head tail _ ih =>
    cases head <;>
      simp [Elixir.Shoddy.ParseLawsTest.«erlang:is_atom/1», false_is_not_true, not_true] at all
    obtain ⟨names, rfl⟩ := ih all
    exact ⟨_ :: names, rfl⟩
  all_goals simp at all

theorem texts_pass (depth : Nat) (values : List ByteArray) :
    Elixir.Enum.«all?/2» (run depth) (texts values) (.function true "erlang" "is_binary" 1 #[]) =
      .ok (.atom "true") := by
  simp only [Elixir.Enum.«all?/2», Erlang.erlang.«is_list/1_list», Term.true, Except.guard_ok]
  induction values with
  | nil => rfl
  | cons value rest ih =>
    simp only [texts, List.map_cons]; rw [Elixir.Enum.«predicate_list/3».eq_def]
    simp [«erlang:is_binary/1», ih]

/-- `Enum.any?/2` returns `false` only if no text is in the two lists. -/
theorem none_common {depth : Nat} {values others : List ByteArray}
    (none : Elixir.Enum.«any?/2» (run (depth + 1)) (texts values)
      (.function false "Elixir.Shoddy.ParseLawsTest" "-boolean_result_names_list:requires/3-fun-0-" 1
        #[texts others]) = .ok (.atom "false")) : ∀ value ∈ values, value ∉ others := by
  simp only [Elixir.Enum.«any?/2», Erlang.erlang.«is_list/1_list», Term.true, Except.guard_ok] at none
  induction values with
  | nil => simp
  | cons value rest ih =>
    simp only [texts, List.map_cons] at none; rw [Elixir.Enum.«predicate_list/3».eq_def] at none
    by_cases member : value ∈ others
    · simp [Elixir.Shoddy.ParseLawsTest.«-boolean_result_names_list:requires/3-fun-0-/2», in_texts, member,
        true_is_not_false, not_false] at none
    · simp [Elixir.Shoddy.ParseLawsTest.«-boolean_result_names_list:requires/3-fun-0-/2», in_texts, member] at none
      simpa [member] using ih none

theorem find_none (depth : Nat) (values others : List ByteArray) (none : ∀ value ∈ values, value ∉ others) :
    Elixir.Enum.«find/2» (run (depth + 1)) (texts values)
      (.function false "Elixir.Shoddy.Parse" "-boolean/2-fun-0-" 1 #[texts others]) = .ok (.atom "nil") := by
  simp only [Elixir.Enum.«find/2», Elixir.Enum.«find/3», Erlang.erlang.«is_list/1_list», Term.true, Except.guard_ok]
  induction values with
  | nil => rfl
  | cons value rest ih =>
    simp only [texts, List.map_cons]; rw [Elixir.Enum.«find_list/3».eq_def]
    simp only [List.mem_cons, forall_eq_or_imp] at none
    simpa [«-boolean/2-fun-0-/2», in_texts, none.1] using ih none.2

theorem allowed_atoms (depth : Nat) (names : List String) :
    «allowed_pairs!/1» (run depth) (.list (names.map .atom)) =
      .ok (choices (names.map fun name => (name, .atom name))) := by
  have all : Elixir.Enum.«all?/2» (run depth) (.list (names.map .atom))
      (.function true "erlang" "is_atom" 1 #[]) = .ok (.atom "true") := by
    simp only [Elixir.Enum.«all?/2», Erlang.erlang.«is_list/1_list», Term.true, Except.guard_ok]
    induction names with
    | nil => rfl
    | cons name rest ih =>
      simp only [List.map_cons]; rw [Elixir.Enum.«predicate_list/3».eq_def]
      simp [Elixir.Shoddy.ParseLawsTest.«erlang:is_atom/1», ih]
  have mapped : Elixir.Enum.«map/2» (run depth) (.list (names.map .atom))
      (.function false "Elixir.Shoddy.Parse" "-allowed_pairs!/1-fun-0-" 1 #[]) =
        .ok (choices (names.map fun name => (name, .atom name))) := by
    clear all
    simp only [Elixir.Enum.«map/2», Erlang.erlang.«is_list/1_list», Term.true, Except.guard_ok]
    induction names with
    | nil => rfl
    | cons name rest ih =>
      simp only [List.map_cons]; rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
      simp only [Erlang.program.«Elixir.Shoddy.Parse:-allowed_pairs!/1-fun-0-/1».pure,
        «-allowed_pairs!/1-fun-0-/1», ih]
      simp [choices]
  simp [«allowed_pairs!/1», all, mapped, true_counts]

theorem allowed_choices (depth : Nat) (pairs : List (String × Term)) (filled : pairs ≠ []) :
    «allowed_pairs!/1» (run depth) (choices pairs) = .ok (choices pairs) := by
  have keyword : Elixir.Keyword.«keyword?/1» (choices pairs) = .ok (.atom "true") := by
    clear filled
    induction pairs with
    | nil => rfl
    | cons pair rest ih => 
      simp only [choices, List.map_cons]; rw [Elixir.Keyword.«keyword?/1».eq_def]
      exact ih
  have all : Elixir.Enum.«all?/2» (run depth) (choices pairs)
      (.function true "erlang" "is_atom" 1 #[]) = .ok (.atom "false") := by
    simp only [Elixir.Enum.«all?/2», Erlang.erlang.«is_list/1_list», Term.true, Except.guard_ok]
    cases pairs with
    | nil => contradiction
    | cons pair rest =>
      simp only [choices, List.map_cons]; rw [Elixir.Enum.«predicate_list/3».eq_def]
      simp [Elixir.Shoddy.ParseLawsTest.«erlang:is_atom/1», false_is_not_true, not_true]
  simp [«allowed_pairs!/1», all, keyword, true_counts, false_fails]

/-- `find_allowed/2` returns the value of the first key with this text. -/
theorem find_first (depth : Nat) (pairs : List (String × Term)) (text : ByteArray) :
    «find_allowed/2» (run depth) (choices pairs) (Binaries.bin text) =
      .ok (match pairs.find? (fun pair => pair.1.toByteArray = text) with
        | some pair => .tuple #[.atom "ok", pair.2]
        | none => .tuple #[.atom "error", .atom "not_allowed"]) := by
  simp only [«find_allowed/2», Elixir.Enum.«find_value/3», Erlang.erlang.«is_list/1_list», Term.true, Except.guard_ok, Except.pure_eq_ok, Except.ok_bind]
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
    simp only [choices, List.map_cons]; rw [Elixir.Enum.«find_value_list/3».eq_def]
    by_cases same : pair.1.toByteArray = text
    · simp [«-find_allowed/2-fun-0-/2», Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2», same,
        Term.compareExact_step, Term.Compare.compareStep]
    · simp [«-find_allowed/2-fun-0-/2», Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2», same,
        Binaries.eq_bin, Term.compareExact_step, Term.Compare.compareStep, ih]

/-- The options of `boolean/2` that the documentation gives as the default. -/
abbrev defaults : Term :=
  .list [.tuple #[.atom "true_values", .list [Binaries.bin ⟨#[116, 114, 117, 101]⟩]],
    .tuple #[.atom "false_values", .list [Binaries.bin ⟨#[102, 97, 108, 115, 101]⟩]]]

theorem option_texts {depth : Nat} {options : Term} {name : String} {values : List ByteArray}
    (found : Elixir.Keyword.«fetch!/2» options (.atom name) = .ok (texts values)) :
    «texts!/2» (run depth) options (.atom name) = .ok (texts values) := by
  simp [«texts!/2», found, texts_pass]

theorem boolean_text {depth : Nat} {options checked : Term} {values others : List ByteArray}
    (valid : Elixir.Keyword.«validate!/2» (run (depth + 1)) options defaults = .ok checked)
    (first : Elixir.Keyword.«fetch!/2» checked (.atom "true_values") = .ok (texts values))
    (second : Elixir.Keyword.«fetch!/2» checked (.atom "false_values") = .ok (texts others))
    (proper : Erlang.erlang.«is_list/1» options = .ok (.atom "true"))
    (apart : ∀ value ∈ values, value ∉ others) (text : ByteArray) :
    «boolean/2» (run (depth + 1)) (Binaries.bin text) options =
      .ok (if text ∈ values then .tuple #[.atom "ok", .atom "true"]
        else if text ∈ others then .tuple #[.atom "ok", .atom "false"]
        else .tuple #[.atom "error", .atom "not_a_boolean"]) := by
  unfold «boolean/2»
  simp only [proper, valid, Except.guard_ok, Except.ok_bind, Except.pure_eq_ok]
  rw [option_texts first, Except.ok_bind, option_texts second, Except.ok_bind, find_none _ _ _ apart]
  by_cases yes : text ∈ values <;> by_cases no : text ∈ others <;>
    simp [in_texts, yes, no, true_counts, false_fails]

theorem boolean_other {depth : Nat} {options checked : Term} {values others : List ByteArray}
    (valid : Elixir.Keyword.«validate!/2» (run (depth + 1)) options defaults = .ok checked)
    (first : Elixir.Keyword.«fetch!/2» checked (.atom "true_values") = .ok (texts values))
    (second : Elixir.Keyword.«fetch!/2» checked (.atom "false_values") = .ok (texts others))
    (proper : Erlang.erlang.«is_list/1» options = .ok (.atom "true"))
    (apart : ∀ value ∈ values, value ∉ others) {text : Term}
    (other : Erlang.erlang.«is_binary/1» text = .ok (.atom "false")) :
    «boolean/2» (run (depth + 1)) text options = .ok (.tuple #[.atom "error", .atom "not_a_string"]) := by
  unfold «boolean/2»
  simp only [proper, valid, Except.guard_ok, Except.ok_bind, Except.pure_eq_ok]
  rw [option_texts first, Except.ok_bind, option_texts second, Except.ok_bind, find_none _ _ _ apart]
  simp [other]

/-- `one_of/2` returns the value of the first key with this text. -/
theorem one_of_text {depth : Nat} {allowed : Term} {pairs : List (String × Term)}
    (proper : Erlang.erlang.«is_list/1» allowed = .ok (.atom "true"))
    (read : «allowed_pairs!/1» (run depth) allowed = .ok (choices pairs)) (text : ByteArray) :
    «one_of/2» (run depth) (Binaries.bin text) allowed =
      .ok (match pairs.find? (fun pair => pair.1.toByteArray = text) with
        | some pair => .tuple #[.atom "ok", pair.2]
        | none => .tuple #[.atom "error", .atom "not_allowed"]) := by
  simp [«one_of/2», proper, read, find_first]

theorem one_of_other {depth : Nat} {allowed text : Term} {pairs : List (String × Term)}
    (proper : Erlang.erlang.«is_list/1» allowed = .ok (.atom "true"))
    (read : «allowed_pairs!/1» (run depth) allowed = .ok (choices pairs))
    (other : Erlang.erlang.«is_binary/1» text = .ok (.atom "false")) :
    «one_of/2» (run depth) text allowed = .ok (.tuple #[.atom "error", .atom "not_a_string"]) := by
  simp [«one_of/2», proper, read, other]

theorem names_text (depth : Nat) (names : List String) :
    Elixir.Enum.«map/2» (run depth) (.list (names.map .atom)) (.function true "erlang" "atom_to_binary" 1 #[]) =
      .ok (texts (names.map String.toByteArray)) := by
  simp only [Elixir.Enum.«map/2», Erlang.erlang.«is_list/1_list», Term.true, Except.guard_ok]
  induction names with
  | nil => rfl
  | cons name rest ih =>
    simp only [List.map_cons]
    rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
    simp [Elixir.Shoddy.ParseLawsTest.«erlang:atom_to_binary/1», Erlang.erlang.«atom_to_binary/1»,
      Erlang.erlang.«atom_to_binary/2», ih]
    rfl

theorem all_choices {list : Term} (keyword : Elixir.Keyword.«keyword?/1» list = .ok (.atom "true")) :
    ∃ pairs, list = choices pairs := by
  induction list using Term.induct <;> rw [Elixir.Keyword.«keyword?/1».eq_def] at keyword
  case nil => exact ⟨[], rfl⟩
  case cons head tail _ ih =>
    split at keyword
    · rename_i same
      cases same
      obtain ⟨pairs, rfl⟩ := ih keyword
      exact ⟨(_, _) :: pairs, rfl⟩
    · contradiction
    · simp at keyword
  all_goals simp at keyword

theorem find_key (pairs : List (String × Term)) (key : String) :
    Erlang.lists.«keyfind/3» (.atom key) (.integer 1) (choices pairs) =
      .ok (match pairs.find? (fun pair => pair.1.toByteArray = key.toByteArray) with
        | some pair => .tuple #[.atom key, pair.2]
        | none => .atom "false") := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
    simp only [choices, List.map_cons]
    rw [Erlang.lists.«keyfind/3».eq_def]
    by_cases same : pair.1 = key
    · subst same
      simp
    · simp [same, String.toByteArray_inj, Term.compare_atoms, ih]

end Choices

end
