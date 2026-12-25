module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Binaries

@[expose] public section

namespace Graphemes

open Lynx Lynx.Term.Bitstring

/-- The term of a binary with these bytes. -/
abbrev B (l : List UInt8) : Term := .bitstring ⟨l.toArray⟩ 0 (valid_aligned _)

/-- The bytes of the default omission, which is an ellipsis. -/
def E : List UInt8 := [0xE2, 0x80, 0xA6]

def bits (l : List UInt8) : List Bool := toBits ⟨l.toArray⟩ 0

theorem B_bits (l : List UInt8) : B l = ofBits (bits l) := (ofBits_toBits_aligned _).symm

theorem ofBits_inj {a b : List Bool} (h : ofBits a = ofBits b) : a = b := by
  have x := ofBits_toBits a
  have y := ofBits_toBits b
  rw [h] at x
  exact x.symm.trans y

theorem bits_append (a b : List UInt8) : bits (a ++ b) = bits a ++ bits b := by
  have h := append_bytes a b
  apply ofBits_inj
  rw [← B_bits]
  have k := append_bits (bits a) (bits b)
  rw [← B_bits, ← B_bits] at k
  exact Except.ok.inj (h.symm.trans k)

theorem bits_length (l : List UInt8) : (bits l).length = 8 * l.length := by
  simp [bits, toBits_length_aligned, ByteArray.size, Nat.mul_comm]

def byteAt (b : List Bool) (i : Nat) := decodeInteger ((b.drop (i * 8)).take 8) Bool.false

def countOf (first : Nat) : Nat :=
  if first < 0x80 then 1
      else if 0xc2 ≤ first ∧ first ≤ 0xdf then 2
      else if 0xe0 ≤ first ∧ first ≤ 0xef then 3
      else if 0xf0 ≤ first ∧ first ≤ 0xf4 then 4 else 0

def code (count : Nat) (byte : Nat → Nat) (size : Nat) : Option Nat :=
  let value := if count = 1 then byte 0
    else (List.range (count - 1)).foldl
      (fun value i => value * 64 + byte (i + 1) % 64) (byte 0 % 2 ^ (7 - count))
  let minimum := if count = 1 then 0 else if count = 2 then 0x80
    else if count = 3 then 0x800 else 0x10000
  if count ≠ 0 ∧ count * 8 ≤ size ∧
      ((List.range (count - 1)).all fun i => 0x80 ≤ byte (i + 1) && byte (i + 1) ≤ 0xbf) ∧
      minimum ≤ value ∧ value ≤ 0x10ffff ∧ (value < 0xd800 ∨ 0xdfff < value) then
    some value
  else none

theorem utf8_code (b : List Bool) : matchUtf8 (ofBits b) =
    (code (countOf (byteAt b 0)) (byteAt b) b.length).map
      fun value => (.integer value, ofBits (b.drop (countOf (byteAt b 0) * 8))) := by
  simp only [matchUtf8, ofBits, pack_toBits]
  unfold code
  dsimp only
  rw [apply_ite (Option.map _)]
  rfl

theorem byteAt_append (hb tb : List Bool) (i : Nat) (h : i * 8 + 8 ≤ hb.length) :
    byteAt (hb ++ tb) i = byteAt hb i := by
  unfold byteAt
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem code_congr {n s s' : Nat} {f g : Nat → Nat} {v : Nat} (h : code n f s = some v)
    (big : n * 8 ≤ s') (same : ∀ i, i < n → f i = g i) : code n g s' = some v := by
  have small : n ≠ 0 := by intro z; simp [z, code] at h
  have tail : ∀ i ∈ List.range (n - 1), f (i + 1) = g (i + 1) := by
    intro i m; exact same _ (by have := List.mem_range.mp m; omega)
  have fold : ∀ a, (List.range (n - 1)).foldl (fun value i => value * 64 + f (i + 1) % 64) a =
      (List.range (n - 1)).foldl (fun value i => value * 64 + g (i + 1) % 64) a := by
    intro a
    revert tail
    generalize List.range (n - 1) = l
    intro tail
    induction l generalizing a with
    | nil => rfl
    | cons i is ih =>
      simp only [List.foldl_cons]
      rw [tail i (by simp), ih _ fun j m => tail j (by simp [m])]
  have all : ((List.range (n - 1)).all fun i => 0x80 ≤ f (i + 1) && f (i + 1) ≤ 0xbf) =
      ((List.range (n - 1)).all fun i => 0x80 ≤ g (i + 1) && g (i + 1) ≤ 0xbf) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor <;> intro k i m <;> have := k i m <;> simpa [tail i m] using this
  unfold code at h ⊢
  rw [same 0 (by omega)] at h
  simp only [fold, all] at h
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h ⊢
  exact ⟨⟨h.1.1, big, h.1.2.2⟩, h.2⟩

theorem code_enough {n s v : Nat} {f : Nat → Nat} (h : code n f s = some v) :
    n ≠ 0 ∧ n * 8 ≤ s := by
  unfold code at h
  simp only [Option.ite_none_right_eq_some] at h
  exact ⟨h.1.1, h.1.2.1⟩

theorem local_bits (hb tb tb' : List Bool) {c : Term}
    (m : matchUtf8 (ofBits (hb ++ tb)) = some (c, ofBits tb)) :
    matchUtf8 (ofBits (hb ++ tb')) = some (c, ofBits tb') := by
  rw [utf8_code, Option.map_eq_some_iff] at m
  obtain ⟨v, k, m⟩ := m
  have enough := code_enough k
  have dropped := congrArg List.length (ofBits_inj (congrArg Prod.snd m))
  simp only [List.length_drop, List.length_append] at dropped enough
  have size : countOf (byteAt (hb ++ tb) 0) * 8 = hb.length := by omega
  have zero : byteAt (hb ++ tb) 0 = byteAt (hb ++ tb') 0 := by
    rw [byteAt_append _ _ _ (by omega), byteAt_append _ _ _ (by omega)]
  rw [zero] at k size
  rw [utf8_code, code_congr k (s' := (hb ++ tb').length) (g := byteAt (hb ++ tb')) (by simp; omega)
    (fun i l => by rw [byteAt_append _ _ _ (by omega), byteAt_append _ _ _ (by omega)])]
  have value := congrArg Prod.fst m
  simp only at value
  simp [size, value]

/-- The decoder reads only the bytes of the code point. -/
theorem decode_local {h t : List UInt8} {c : Term} (m : matchUtf8 (B (h ++ t)) = some (c, B t))
    (t' : List UInt8) : matchUtf8 (B (h ++ t')) = some (c, B t') := by
  rw [B_bits, bits_append, B_bits t] at m
  rw [B_bits, bits_append, B_bits t']
  exact local_bits _ _ _ m

theorem head_split {l : List UInt8} {c r : Term} (m : matchUtf8 (B l) = some (c, r)) :
    ∃ b h t, l = b :: h ++ t ∧ r = B t ∧ (∀ x ∈ h, x.toNat ≤ 0xbf) := by
  obtain ⟨head, tail, eq, hr, rest⟩ := matchUtf8_bytes m
  rcases rest with ⟨b, rfl, _⟩ | ⟨b, c, rfl, _⟩ | ⟨b, c, d, rfl, _⟩ | ⟨b, c, d, e, rfl, _⟩
  · exact ⟨b, [], tail, eq, hr, by simp⟩
  · exact ⟨b, [c], tail, eq, hr, by simp; omega⟩
  · exact ⟨b, [c, d], tail, eq, hr, by simp; omega⟩
  · exact ⟨b, [c, d, e], tail, eq, hr, by simp; omega⟩

theorem decode_nil : matchUtf8 (B []) = none := by
  cases h : matchUtf8 (B []) with
  | none => rfl
  | some p => obtain ⟨b, h, t, k, _⟩ := head_split (c := p.1) (r := p.2) h; simp at k

/-- The bytes of the omission do not complete a code point that starts in the text. -/
theorem decode_none {p u : List UInt8} (some_p : p ≠ []) (m : matchUtf8 (B (p ++ u)) = none) :
    matchUtf8 (B (p ++ E)) = none := by
  cases h : matchUtf8 (B (p ++ E)) with
  | none => rfl
  | some q =>
    obtain ⟨c, r⟩ := q
    obtain ⟨b, h', t, eq, rfl, low⟩ := head_split h
    have any := decode_local (h := b :: h') (t := t) (by rw [← eq]; exact h)
    rcases List.append_eq_append_iff.mp eq with ⟨x, hx, ex⟩ | ⟨x, hx, ex⟩
    · cases x with
      | nil =>
        rw [List.append_nil] at hx
        rw [← hx, any u] at m
        contradiction
      | cons y ys =>
        have second : y = 0xE2 := by simp [E] at ex; exact ex.1.symm
        subst second
        cases p with
        | nil => contradiction
        | cons a as =>
          simp at hx
          have := low 0xE2 (by rw [hx.2]; simp)
          simp at this
    · rw [hx, List.append_assoc, any] at m
      contradiction

theorem decode_E : matchUtf8 (B E) = some (.integer 8230, B []) := by
  obtain ⟨encoded, segment, found⟩ := matchUtf8_construct 8230 [] (by decide) (by decide)
  have same : utf8Segment (.integer (8230 : Nat)) = .ok (B E) := by rfl
  rw [same] at segment
  rw [List.append_nil, ← Except.ok.inj segment] at found
  rw [B_bits []]
  exact found.2

theorem decode_value {l : List UInt8} {c r : Term} (m : matchUtf8 (B l) = some (c, r)) :
    ∃ v : Int, c = .integer v ∧ 0 ≤ v ∧ v ≤ 1114111 := by
  rw [B_bits, utf8_code, Option.map_eq_some_iff] at m
  obtain ⟨v, k, m⟩ := m
  refine ⟨v, (congrArg Prod.fst m).symm, by omega, ?_⟩
  unfold code at k
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
  obtain ⟨⟨-, -, -, -, top, -⟩, value⟩ := k
  omega

end Graphemes
