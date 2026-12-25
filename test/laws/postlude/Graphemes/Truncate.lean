module

public import Graphemes.Length
public import Elixir.Shoddy.Strings

@[expose] public section

/-!
The proof that the result of `Strings.truncate/2` has at most `max` graphemes.

The function cuts `max - 1` graphemes or fewer from the text, and it then adds
the omission. The number of graphemes could increase only if the omission
changed the end of an earlier grapheme. The proof has these steps:

1. `Decode` proves that the decoder reads only the bytes of one code point.
2. `Local` and `First` prove that the end of a grapheme depends only on the
   next code point. `Table` has the tactics for the large Unicode tables.
3. `Cut` proves that the omission adds at most one grapheme.
4. `Skip` and `Length` relate the functions of the module `String` to the cuts.
-/

namespace Graphemes

open Lynx Lynx.Term.Bitstring Erlang.unicode_util Elixir.String

/-- The function `slice/3` removes the text `u`, which `n` cuts or fewer leave. -/
theorem slice_chain (s : List UInt8) (n : Nat) (v : Term)
    (made : «slice/3» (B s) (.integer 0) (.integer n) = .ok v) :
    ∃ p u, s = p ++ u ∧ v = B p ∧ Chain n s u := by
  rcases n with _ | n
  · cases made; exact ⟨[], s, rfl, rfl, .here⟩
  have some_n : ((n + 1 : Nat) : Int) ≠ 0 := by omega
  have positive : (0 : Int) ≤ (n + 1 : Nat) := by omega
  have size : Erlang.erlang.«byte_size/1» (B s) = .ok (.integer s.length) := rfl
  have all := part_take s s.length (Nat.le_refl _)
  have test : Erlang.erlang.«is_binary/1» (B s) = .ok (.atom "true") := rfl
  unfold «slice/3» at made
  split at made
  · rename_i _ _ zero; exact absurd (Term.integer.inj zero) some_n
  simp only [test, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers», positive, Int.le_refl,
    Except.andAlso, ↓reduceIte, Except.ok_bind, Except.guard,
    Except.tryWith, «do_slice/3», remaining_zero, size, Erlang.erlang.«-/2», Int.sub_self, all,
      List.take_length] at made
  cases left : «byte_size_remaining_at/2» (B s) (.integer (n + 1 : Nat)) with
  | error e => rw [left] at made; cases made
  | ok rest =>
    obtain ⟨u, rfl, chain⟩ := remaining_chain s (n + 1) rest left
    obtain ⟨p, rfl⟩ := chain.suffix
    have first := part_take (p ++ u) p.length (by simp)
    have length : (((p ++ u).length : Nat) : Int) - (u.length : Nat) = (p.length : Nat) := by simp
    simp only [left, Except.ok_bind, length, first, List.take_left] at made
    cases made
    exact ⟨p, u, rfl, rfl, chain⟩

theorem ellipsis_length {v : Term} (made : «length/1» (B E) = .ok v) : v = .integer 1 := by
  obtain ⟨m, rfl, count⟩ := length_count E 0 v made
  generalize eq : E = y at count
  cases count with
  | nil => cases eq
  | cut cut rest => subst eq; cases cut.last; cases rest.zero; rfl

theorem default_omission (d : Dispatcher) {max omission : Term}
    (made : Elixir.Shoddy.Strings.«omission!/2» d .nil max = .ok omission) :
    omission = B E ∧ «length/1» (B E) = .ok (.integer 1) ∧
      Erlang.erlang.«>/2» (.integer 1) max = .ok (.atom "false") := by
  have options : Elixir.Keyword.«validate!/2» d .nil (.list [.tuple #[.atom "omission", B E]]) =
      .ok (.list [.tuple #[.atom "omission", B E]]) := by
    simp [Elixir.Keyword.«validate!/2», Elixir.Keyword.«validate/2», Elixir.Keyword.«validate/5»,
      Elixir.Keyword.«move_pairs!/2»]
  have value : Elixir.Keyword.«fetch!/2» (.list [.tuple #[.atom "omission", B E]])
    (.atom "omission") = .ok (B E) := by
    rfl
  have test : Erlang.erlang.«is_binary/1» (B E) = .ok (.atom "true") := rfl
  unfold Elixir.Shoddy.Strings.«omission!/2» at made
  change (Elixir.Keyword.«validate!/2» d .nil (.list [.tuple #[.atom "omission", B E]]) >>= _) = _ at made
  simp only [options, value, test, Except.ok_bind, Except.bind_eq_ok] at made
  obtain ⟨size, sized, test, compared, made⟩ := made
  cases ellipsis_length sized
  split at made
  · simp only [Except.bind_eq_ok] at made
    obtain ⟨_, -, _, -, _, -, _, -, made⟩ := made
    cases made
  · cases made; exact ⟨rfl, sized, compared⟩
  · cases made

/-- The result of `truncate/2` has at most `max` graphemes. -/
theorem truncate_bounded (d : Dispatcher) (text max result size : Term)
    (made : Elixir.Shoddy.Strings.«truncate/2» d text max = .ok result)
      (counted : «length/1» result = .ok size) :
    Erlang.erlang.«=</2» size max = .ok (.atom "true") := by
  unfold Elixir.Shoddy.Strings.«truncate/2» Elixir.Shoddy.Strings.«truncate/3» at made
  by_cases string : Erlang.erlang.«is_binary/1» text = .ok (.atom "true")
  case neg =>
    simp [Binaries.not_binary string, Except.andAlso] at made
  obtain ⟨⟨⟨s⟩⟩, rfl⟩ := Binaries.of_is_binary string
  cases max <;> try (simp [string, Except.andAlso] at made; done)
  rename_i most
  by_cases positive : 0 ≤ most
  case neg =>
    simp [string, positive, Except.andAlso] at made
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le positive
  simp only [string, Erlang.erlang.«is_integer/1», Erlang.erlang.«is_list/1», Erlang.erlang.«>=/2_integers»,
    positive,
    Except.andAlso, ↓reduceIte, Except.ok_bind, Except.guard, Except.tryWith] at made
  change (Elixir.Shoddy.Strings.«omission!/2» d .nil (.integer n) >>= _) = _ at made
  simp only [Except.bind_eq_ok] at made
  obtain ⟨omission, given, total, measured, test, compared, made⟩ := made
  obtain ⟨rfl, one, room⟩ := default_omission d given
  split at made
  · simp only [one, Except.ok_bind, Except.bind_eq_ok] at made
    obtain ⟨start, less, first, cut, joined⟩ := made
    have fits : 1 ≤ n := by
      simp at room; omega
    have less_eq : (Term.integer ((n - 1 : Nat) : Int)) = start := by
      simp at less; rw [← less]; congr 1; omega
    subst less_eq
    obtain ⟨p, u, rfl, rfl, chain⟩ := slice_chain _ _ _ cut
    have result_eq : result = B (p ++ E) := by
      simp only [binarySegment_aligned, Except.bind, append_bytes, Except.ok.injEq] at joined
      exact joined.symm
    subst result_eq
    obtain ⟨m, rfl, count⟩ := length_count (p ++ E) 0 size counted
    have := chain.count rfl count
    simp; omega
  · cases made
    rw [measured] at counted; cases counted; exact compared
  · cases made

end Graphemes
