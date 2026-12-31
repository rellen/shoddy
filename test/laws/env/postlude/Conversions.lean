module

public import Trims
public import Elixir.Keyword
public import Elixir.Shoddy.Env
public import Elixir.Shoddy.EnvLawsTest

public section

namespace Conversions

open Lynx Trims Whitespace

/-- The text of an absent variable is empty. -/
@[expose] def source : Term → Term
  | .atom "false" | .atom "nil" => text []
  | value => value

theorem member (raw : Term) :
    (Term.isMember raw [.atom "false", .atom "nil"] = .atom "true" ∧ source raw = text []) ∨
    (Term.isMember raw [.atom "false", .atom "nil"] = .atom "false" ∧ source raw = raw ∧ raw ≠ .atom "nil") := by
  by_cases first : raw = .atom "false"
  · subst first
    exact .inl ⟨by simp, rfl⟩
  by_cases second : raw = .atom "nil"
  · subst second
    exact .inl ⟨by simp, rfl⟩
  refine .inr ⟨by simp [first, second], ?_, second⟩
  unfold source
  split <;> simp_all

/-- `String.trim/1` returns only for a binary. -/
theorem of_trim {input output : Term} (returned : Elixir.String.«trim/1» input = .ok output) :
    ∃ bytes inner, input = text bytes ∧ output = text inner ∧ Whitespace.Trims bytes inner := by
  have start := returned
  unfold Elixir.String.«trim/1» at start
  split at start
  · rename_i bytes valid
    obtain ⟨⟨list⟩⟩ := bytes
    obtain ⟨inner, trims, again⟩ := trims list
    exact ⟨list, inner, rfl, Except.ok.inj (returned.symm.trans again), trims⟩
  · cases start

/-- The conversion returns this value. -/
@[expose] def Settles (d : Dispatcher) (raw opts parse value : Term) : Prop :=
  ∃ inner result, Elixir.String.«trim/1» (source raw) = .ok (text inner) ∧ d.pure parse #[text inner] = .ok result ∧
    ((raw = .atom "nil" ∨ inner = [] ∨ result = .atom "absent") ∧
        Elixir.Keyword.«fetch/2» opts (.atom "default") = .ok (.tuple #[.atom "ok", value]) ∨
      ¬ (raw = .atom "nil" ∨ inner = [] ∨ result = .atom "absent") ∧ result = .tuple #[.atom "ok", value])

theorem default_ok (d : Dispatcher) (opts message hint value : Term) :
    Elixir.Shoddy.Env.«default!/3» d opts message hint = .ok value ↔
      Elixir.Keyword.«fetch/2» opts (.atom "default") = .ok (.tuple #[.atom "ok", value]) := by
  unfold Elixir.Shoddy.Env.«default!/3»
  cases Elixir.Keyword.«fetch/2» opts (.atom "default") with
  | error => simp
  | ok found =>
    simp only [Except.ok_bind]
    split
    · simp
    · simp only [Except.bind_eq_ok]
      simp
    · simp_all

theorem value_ok (d : Dispatcher) (result name raw details hint value : Term) :
    Elixir.Shoddy.Env.«value!/5» d result name raw details hint = .ok value ↔
      result = .tuple #[.atom "ok", value] := by
  unfold Elixir.Shoddy.Env.«value!/5»
  split
  · simp
  · simp [Elixir.Kernel.«inspect/1»]
  · simp_all

theorem not_atom {value : Term} {name : String} (different : value ≠ .atom name) :
    Erlang.erlang.«==/2» value (.atom name) = .ok (.atom "false") := by
  simp [Erlang.erlang.«==/2», Term.equal_eq_decide, different]

theorem is_empty (inner : List UInt8) : Erlang.erlang.«==/2» (text inner) (text []) =
    .ok (if inner = [] then .atom "true" else .atom "false") := by
  rw [Binaries.eq_bin]
  simp

theorem branches {d : Dispatcher} {raw name opts details value hint result absent blank : Term} {inner : List UInt8} :
    Except.guard (Erlang.erlang.«==/2» raw (.atom "nil"))
        (fun _ => Elixir.Shoddy.Env.«default!/3» d opts absent hint)
        (fun _ => Except.guard (Except.orElse (Erlang.erlang.«==/2» (text inner) (text []))
              (Erlang.erlang.«==/2» result (.atom "absent")))
          (fun _ => Elixir.Shoddy.Env.«default!/3» d opts blank hint)
          fun _ => Elixir.Shoddy.Env.«value!/5» d result name raw details hint) = .ok value ↔
      ((raw = .atom "nil" ∨ inner = [] ∨ result = .atom "absent") ∧
          Elixir.Keyword.«fetch/2» opts (.atom "default") = .ok (.tuple #[.atom "ok", value]) ∨
        ¬ (raw = .atom "nil" ∨ inner = [] ∨ result = .atom "absent") ∧ result = .tuple #[.atom "ok", value]) := by
  rw [is_empty]
  by_cases first : raw = .atom "nil" <;> by_cases second : inner = [] <;> by_cases third : result = .atom "absent" <;>
    simp [first, second, third, not_atom, default_ok, value_ok]

theorem settles (d : Dispatcher) (raw name opts hint parse details value : Term) :
    Elixir.Shoddy.Env.«convert/6» d raw name opts hint parse details = .ok value ↔ Settles d raw opts parse value := by
  have start : Elixir.Shoddy.Env.«convert/6» d raw name opts hint parse details = .ok value ↔
      ∃ trimmed,
        Elixir.String.«trim/1» (source raw) = .ok trimmed ∧ ∃ result, d.pure parse #[trimmed] = .ok result ∧
          Except.guard (Erlang.erlang.«==/2» raw (.atom "nil"))
            (fun _ => Elixir.Shoddy.Env.«default!/3» d opts
              (.function false "Elixir.Shoddy.Env" "-convert/6-fun-0-" 0 #[name]) hint)
            (fun _ => Except.guard (Except.orElse (Erlang.erlang.«==/2» trimmed (text []))
                  (Erlang.erlang.«==/2» result (.atom "absent")))
              (fun _ => Elixir.Shoddy.Env.«default!/3» d opts
                (.function false "Elixir.Shoddy.Env" "-convert/6-fun-1-" 0 #[raw, name]) hint)
              fun _ => Elixir.Shoddy.Env.«value!/5» d result name raw details hint) = .ok value := by
    unfold Elixir.Shoddy.Env.«convert/6»
    rcases member raw with ⟨falsy, same⟩ | ⟨falsy, same, filled⟩
    · simp only [Except.guard_ok, falsy, same, Except.pure_eq_ok, Except.ok_bind, Except.bind_eq_ok]
    · simp only [Except.guard_ok, falsy, same, Except.pure_eq_ok, Except.ok_bind, Except.bind_eq_ok,
        Term.atom.injEq, String.reduceEq, imp_self]
  rw [start]
  constructor
  · rintro ⟨trimmed, trims, result, called, settled⟩
    obtain ⟨_, inner, -, rfl, -⟩ := of_trim trims
    exact ⟨inner, result, trims, called, branches.mp settled⟩
  · rintro ⟨inner, result, trims, called, settled⟩
    exact ⟨_, trims, result, called, branches.mpr settled⟩

theorem found {opts : Term} {name : String} (keyword : Elixir.Keyword.«keyword?/1» opts = .ok (.atom "true"))
    (there : Erlang.lists.«keymember/3» (.atom name) (.integer 1) opts = .ok (.atom "true")) :
    ∃ value, Erlang.lists.«keyfind/3» (.atom name) (.integer 1) opts = .ok (.tuple #[.atom name, value]) := by
  induction opts using Term.induct
  case nil => simp [Erlang.lists.«keymember/3», Erlang.lists.«keyfind/3»] at there
  case cons head tail _ ih =>
    rw [Elixir.Keyword.«keyword?/1».eq_def] at keyword
    split at keyword
    · rename_i same
      cases same
      rename_i key value _
      by_cases same : key = name
      · subst same
        exact ⟨value, by simp [Erlang.lists.«keyfind/3»]⟩
      · simp [Erlang.lists.«keymember/3», Erlang.lists.«keyfind/3», same] at there ⊢
        exact ih keyword there
    · contradiction
    · simp at keyword
  all_goals simp [Erlang.lists.«keymember/3», Erlang.lists.«keyfind/3»] at there

theorem option {opts : Term} {name : String} (keyword : Elixir.Keyword.«keyword?/1» opts = .ok (.atom "true"))
    (there : Elixir.Keyword.«has_key?/2» opts (.atom name) = .ok (.atom "true")) :
    ∃ value, Elixir.Keyword.«fetch/2» opts (.atom name) = .ok (.tuple #[.atom "ok", value]) ∧
      Elixir.Keyword.«fetch!/2» opts (.atom name) = .ok value := by
  have list : Erlang.erlang.«is_list/1» opts = .ok (.atom "true") := by
    cases opts <;> first | rfl | simp [Elixir.Keyword.«has_key?/2»] at there
  obtain ⟨value, found⟩ := found keyword (by simpa [Elixir.Keyword.«has_key?/2», list] using there)
  exact ⟨value, by simp [Elixir.Keyword.«fetch/2», list, found],
    by simp [Elixir.Keyword.«fetch!/2», list, found]⟩

theorem blank_iff (raw : Term) : Elixir.Shoddy.EnvLawsTest.«blank_value?/1» raw =
    (Elixir.String.«trim/1» (source raw) >>= fun trimmed => Erlang.erlang.«=:=/2» trimmed (text [])) := by
  unfold Elixir.Shoddy.EnvLawsTest.«blank_value?/1»
  rcases member raw with ⟨falsy, same⟩ | ⟨falsy, same, filled⟩
  · simp only [Except.guard_ok, falsy, same, Except.pure_eq_ok, Except.ok_bind]
  · simp only [Except.guard_ok, falsy, same, Except.pure_eq_ok, Except.ok_bind, Term.atom.injEq, String.reduceEq,
      imp_self]

theorem same_empty (inner : List UInt8) : Erlang.erlang.«=:=/2» (text inner) (text []) =
    .ok (if inner = [] then .atom "true" else .atom "false") := by
  have same : Term.compareExact (Term.fuel (text inner) (text [])) (text inner) (text []) = .eq ↔ inner = [] := by
    constructor
    · intro same
      have := Term.eq_of_canonical (.bitstring _ _ _) (.bitstring _ _ _) same
      simpa using this
    · rintro rfl
      simp
  simp [Erlang.erlang.«=:=/2», same]

theorem blank {raw : Term} (test : Elixir.Shoddy.EnvLawsTest.«blank_value?/1» raw = .ok (.atom "true")) :
    Elixir.String.«trim/1» (source raw) = .ok (text []) := by
  rw [blank_iff, Except.bind_eq_ok] at test
  obtain ⟨_, trimmed, same⟩ := test
  obtain ⟨_, inner, -, rfl, -⟩ := of_trim trimmed
  rw [same_empty] at same
  by_cases empty : inner = [] <;> simp [empty] at same
  exact empty ▸ trimmed

theorem source_binary (bytes : List UInt8) : source (text bytes) = text bytes := rfl

/-- A binary that is not blank has a trimmed text. -/
theorem filled {raw : Term} (binary : Erlang.erlang.«is_binary/1» raw = .ok (.atom "true"))
    (test : (Elixir.Shoddy.EnvLawsTest.«blank_value?/1» raw >>= Erlang.erlang.«not/1») = .ok (.atom "true")) :
    ∃ bytes inner, raw = text bytes ∧ inner ≠ [] ∧ Whitespace.Trims bytes inner ∧
      Elixir.String.«trim/1» raw = .ok (text inner) := by
  obtain ⟨⟨⟨bytes⟩⟩, rfl⟩ := Binaries.of_is_binary binary
  obtain ⟨inner, trims, returned⟩ := trims bytes
  refine ⟨bytes, inner, rfl, ?_, trims, returned⟩
  rintro rfl
  rw [blank_iff, source_binary, returned, Except.ok_bind, same_empty] at test
  simp [Erlang.erlang.«not/1»] at test

theorem trims_of {bytes inner : List UInt8} (returned : Elixir.String.«trim/1» (text bytes) = .ok (text inner)) :
    Whitespace.Trims bytes inner := by
  obtain ⟨other, trims, again⟩ := trims bytes
  have same : inner = other := by simpa using returned.symm.trans again
  exact same ▸ trims

theorem trim_of {bytes inner : List UInt8} (trimmed : Whitespace.Trims bytes inner) :
    Elixir.String.«trim/1» (text bytes) = .ok (text inner) := by
  obtain ⟨other, trims, again⟩ := trims bytes
  rw [again, trims.unique trimmed]

theorem pad {start bytes tail inner : List UInt8}
    (first : Elixir.String.«trim/1» (source (text start)) = .ok (text []))
    (second : Elixir.String.«trim/1» (source (text tail)) = .ok (text []))
    (trimmed : Elixir.String.«trim/1» (source (text bytes)) = .ok (text inner)) :
    Elixir.String.«trim/1» (source (text (start ++ bytes ++ tail))) = .ok (text inner) :=
  trim_of (.pad (trims_of first) (trims_of second) (trims_of trimmed))

end Conversions

end
