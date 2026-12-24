module

public import Lynx
public import Lynx.Modules.Erlang.erlang

public section

namespace Binaries

open Lynx Erlang.erlang

/-- The term of a binary with these bytes. -/
@[expose, reducible] def bin (bytes : ByteArray) : Term :=
  .bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)

/-- A term that passes `is_binary/1` is a binary. -/
theorem of_is_binary {value : Term} (test : «is_binary/1» value = .ok (.atom "true")) :
    ∃ bytes, value = bin bytes := by
  unfold «is_binary/1» at test
  split at test
  · exact ⟨_, rfl⟩
  · simp at test

/-- A term that does not pass `is_binary/1` returns `false`. -/
theorem not_binary {value : Term} (test : «is_binary/1» value ≠ .ok (.atom "true")) :
    «is_binary/1» value = .ok (.atom "false") := by
  unfold «is_binary/1» at test ⊢
  split
  · simp at test
  · rfl

/-- Two binaries are equal if they have the same bytes. -/
theorem eq_bin (a b : ByteArray) :
    «==/2» (bin a) (bin b) = .ok (if a = b then .atom "true" else .atom "false") := by
  simp only [«==/2», Term.equal_eq_decide, decide_eq_true_eq, Term.binary_compare_eq]
  rfl

theorem ne_bin (a b : ByteArray) :
    «/=/2» (bin a) (bin b) = .ok (if a = b then .atom "false" else .atom "true") := by
  simp only [«/=/2», Term.equal_eq_decide, decide_eq_true_eq, Term.binary_compare_eq]
  rfl

/-- A part at the start of a binary. -/
theorem part_first (a : ByteArray) (size : Nat) (fits : size ≤ a.size) :
    «binary_part/3» (bin a) (.integer 0) (.integer size) = .ok (bin (a.extract 0 size)) := by
  have positive : ¬ (size : Int) < 0 := by omega
  simp [«binary_part/3», positive, fits]

/-- A part at the end of a binary. -/
theorem part_last (a : ByteArray) (size : Nat) (fits : size ≤ a.size) :
    «binary_part/3» (bin a) (.integer ((a.size : Int) - size)) (.integer size) =
      .ok (bin (a.extract (a.size - size) a.size)) := by
  have positive : ¬ (size : Int) < 0 := by omega
  have start : ((a.size : Int) - size).toNat = a.size - size := by omega
  simp [«binary_part/3», positive, start]
  omega

/-- The left part of two joined binaries. -/
theorem joined_first (a b : ByteArray) : (a ++ b).extract 0 a.size = a := by
  rw [ByteArray.extract_append_eq_left rfl]

/-- The right part of two joined binaries. -/
theorem joined_last (a b : ByteArray) : (a ++ b).extract a.size (a.size + b.size) = b := by
  rw [ByteArray.extract_append_eq_right rfl rfl]

/-- A binary segment of a term exists only if the term is a binary. -/
theorem of_segment {value segment : Term}
    (built : Term.Bitstring.binarySegment value (.atom "all") 8 = .ok segment) :
    ∃ bytes, value = bin bytes ∧ segment = bin bytes := by
  unfold Term.Bitstring.binarySegment at built
  split at built <;> try contradiction
  rename_i bytes last valid
  simp only [Term.Bitstring.bitSize] at built
  repeat' split at built
  all_goals try contradiction
  all_goals
    have aligned : last = 0 := by
      first
        | assumption
        | exact valid.1 (by assumption)
        | exact Fin.ext (by have := last.isLt; show last.val = 0; omega)
    subst aligned
    cases built
    exact ⟨bytes, rfl, rfl⟩

/-- `String.trim/1` makes a string of one byte from a string of two bytes, and it
calls itself with the result. The result is smaller, so the recursion stops. -/
theorem first_byte_smaller {input byte rest next tail output : Term}
    (first : Term.Bitstring.matchInteger input (.integer 8) 1 false false = some (byte, rest))
    (second : Term.Bitstring.matchInteger rest (.integer 8) 1 false false = some (next, tail))
    (built : Term.Bitstring.integerSegment byte (.integer 8) 1 false = .ok output) :
    sizeOf output < sizeOf input := by
  have firstSize := Term.Bitstring.matchInteger_sizeOf_integer first
  have secondSize := Term.Bitstring.matchInteger_sizeOf_integer second
  have tailSize : 9 ≤ sizeOf tail := by
    unfold Term.Bitstring.matchInteger at second
    split at second <;> try contradiction
    split at second <;> try contradiction
    dsimp only at second
    split at second <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at second
    rw [← second.2, Term.Bitstring.ofBits_sizeOf]
    omega
  cases byte <;> try contradiction
  rw [show (8 : Int) = ((8 : Nat) : Int) from rfl, Term.Bitstring.integerSegment_bits] at built
  cases built
  rw [Term.Bitstring.ofBits_sizeOf, Term.Bitstring.integerBits_length]
  omega

end Binaries

end
