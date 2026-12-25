module

public import Graphemes.Local
public import Elixir.String

@[expose] public section

set_option maxRecDepth 100000

namespace Graphemes

open Lynx Lynx.Term.Bitstring Elixir.String

/-- The byte is an ASCII character, and it is not a carriage return. -/
def Plain (b : Nat) : Prop := b < 128 ∧ b ≠ 13

/-- A number with `n` equal bytes. -/
def fill (b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 256 * fill b n + b

/-- The function `band/2` for a mask that is not negative. -/
def band : Int → Nat → Nat
  | .ofNat x, m => x &&& m
  | .negSucc x, m => m ^^^ (m &&& x)

theorem split (n : Nat) : n = 256 * (n / 256) + n % 256 := (Nat.div_add_mod n 256).symm

theorem and_step (a c : Nat) {b d : Nat} (hb : b < 256) (hd : d < 256) :
    (256 * a + b) &&& (256 * c + d) = 256 * (a &&& c) + (b &&& d) := by
  have div := Nat.and_div_two_pow (a := 256 * a + b) (b := 256 * c + d) (n := 8)
  have mod := Nat.and_mod_two_pow (a := 256 * a + b) (b := 256 * c + d) (n := 8)
  rw [split (_ &&& _)]
  rw [show (2 : Nat) ^ 8 = 256 from rfl] at div mod
  rw [div, mod, show (256 * a + b) / 256 = a by omega, show (256 * c + d) / 256 = c by omega,
    show (256 * a + b) % 256 = b by omega, show (256 * c + d) % 256 = d by omega]

theorem xor_step (a c : Nat) {b d : Nat} (hb : b < 256) (hd : d < 256) :
    (256 * a + b) ^^^ (256 * c + d) = 256 * (a ^^^ c) + (b ^^^ d) := by
  have div := Nat.xor_div_two_pow (a := 256 * a + b) (b := 256 * c + d) (n := 8)
  have mod := Nat.xor_mod_two_pow (a := 256 * a + b) (b := 256 * c + d) (n := 8)
  rw [split (_ ^^^ _)]
  rw [show (2 : Nat) ^ 8 = 256 from rfl] at div mod
  rw [div, mod, show (256 * a + b) / 256 = a by omega, show (256 * c + d) / 256 = c by omega,
    show (256 * a + b) % 256 = b by omega, show (256 * c + d) % 256 = d by omega]

theorem band_step (q : Int) (m : Nat) {r : Nat} (hr : r < 256) :
    band (256 * q + r) (256 * m + 128) = 256 * band q m + (r &&& 128) := by
  cases q with
  | ofNat q =>
    rw [show 256 * Int.ofNat q + (r : Int) = Int.ofNat (256 * q + r) by simp]
    exact and_step q m hr (by decide)
  | negSucc q =>
    rw [show 256 * Int.negSucc q + (r : Int) = Int.negSucc (256 * q + (255 - r)) by omega]
    simp only [band]
    have low : 128 &&& (255 - r) < 256 := Nat.lt_of_le_of_lt Nat.and_le_left (by decide)
    rw [and_step m q (by decide) (by omega), xor_step _ _ (by decide) low]
    congr 1
    have : ∀ r : Fin 256, 128 ^^^ (128 &&& (255 - r.val)) = r.val &&& 128 := by decide
    exact this ⟨r, hr⟩

/-- The test that the function `skip_length/2` applies to seven bytes. -/
def Test (w n : Nat) : Prop :=
  w &&& fill 128 n = 0 ∧ band (((w ^^^ fill 13 n : Nat) : Int) - (fill 1 n : Nat)) (fill 128 n) = 0

theorem Test.step {w b n : Nat} (hb : b < 256) (test : Test (w * 256 + b) (n + 1)) : Test w n ∧ Plain b := by
  obtain ⟨high, zero⟩ := test
  rw [Nat.mul_comm] at high zero
  simp only [fill] at high zero
  rw [and_step _ _ hb (by decide)] at high
  rw [xor_step _ _ hb (by decide)] at zero
  have small : ∀ b : Fin 256, b.val &&& 128 = 0 → b.val < 128 ∧ b.val ^^^ 13 < 128 ∧
    (b.val ^^^ 13 = 0 → b.val = 13) ∧
    (b.val = 13 → b.val ^^^ 13 = 0) := by decide
  obtain ⟨b128, x128, -, cr⟩ := small ⟨b, hb⟩ (by simp only; omega)
  simp only at b128 x128 cr
  by_cases h : b ^^^ 13 = 0
  · rw [h, show ((256 * (w ^^^ fill 13 n) + 0 : Nat) : Int) - (256 * fill 1 n + 1 : Nat)
      = 256 * (((w ^^^ fill 13 n : Nat) : Int) - (fill 1 n : Nat) - 1) + (255 : Nat) by omega,
        band_step _ _ (by decide)] at zero
    have : 255 &&& 128 = 128 := by decide
    omega
  · rw [show ((256 * (w ^^^ fill 13 n) + (b ^^^ 13) : Nat) : Int) - (256 * fill 1 n + 1 : Nat)
      = 256 * (((w ^^^ fill 13 n : Nat) : Int) - (fill 1 n : Nat)) + ((b ^^^ 13) - 1 : Nat) by omega,
        band_step _ _ (by omega)] at zero
    exact ⟨⟨by omega, by omega⟩, b128, fun eq => h (cr eq)⟩

theorem Test.plain {bytes : List UInt8} : Test (bytes.foldl (fun value b => value * 256 + b.toNat) 0) bytes.length →
    ∀ b ∈ bytes, Plain b.toNat := by
  generalize eq : bytes.length = n
  induction n generalizing bytes with
  | zero => cases List.length_eq_zero_iff.mp eq; simp
  | succ n ih =>
    intro test
    rcases List.eq_nil_or_concat bytes with rfl | ⟨init, last, rfl⟩
    · simp at eq
    simp only [List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil] at test ⊢
    obtain ⟨test, plain⟩ := test.step last.toNat_lt
    intro b m
    rcases List.mem_append.mp m with m | m
    · exact ih (by simpa using eq) test b m
    · cases List.mem_singleton.mp m; exact plain

theorem take_byte (b : UInt8) (bs : List UInt8) :
    matchInteger (B (b :: bs)) (.integer 8) 1 Bool.false Bool.false = some (.integer b.toNat, B bs) :=
  matchInteger_byte b bs _

theorem band_eq (x : Int) (m : Nat) :
    Erlang.erlang.«band/2» (.integer x) (.integer m) = .ok (.integer (band x m : Nat)) := by
  cases x <;> rfl

instance (b : Nat) : Decidable (Plain b) := inferInstanceAs (Decidable (_ ∧ _))
instance (w n : Nat) : Decidable (Test w n) := inferInstanceAs (Decidable (_ ∧ _))

theorem ascii_eq (b : UInt8) : ((b.toNat : Int) ≤ 127) = (b.toNat < 128) := by apply propext; omega
theorem return_eq (b : UInt8) : ((b.toNat : Int) = 13) = (b.toNat = 13) := by apply propext; omega

theorem slow_guard (b : UInt8) :
    Except.andAlso (Erlang.erlang.«=</2» (.integer b.toNat) (.integer 127))
      (Erlang.erlang.«/=/2» (.integer b.toNat) (.integer 13)) =
      .ok (.atom (if Plain b.toNat then "true" else "false")) := by
  by_cases small : b.toNat < 128 <;> by_cases cr : b.toNat = 13 <;>
    simp [Plain, ascii_eq, return_eq, small, cr, Except.andAlso]

theorem fast_guard (w : Nat) (b : UInt8) :
    (Except.andAlso (Erlang.erlang.«=</2» (.integer b.toNat) (.integer 127))
      (Except.andAlso (Erlang.erlang.«/=/2» (.integer b.toNat) (.integer 13)) do
        let _5 ← Erlang.erlang.«band/2» (.integer w) (.integer 36170086419038336)
        Except.andAlso (Erlang.erlang.«==/2» _5 (.integer 0)) do
            let _6 ← Erlang.erlang.«bxor/2» (.integer w) (.integer 3673524401933581)
            let _7 ← Erlang.erlang.«-/2» _6 (.integer 282578800148737)
            let _8 ← Erlang.erlang.«band/2» _7 (.integer 36170086419038336)
            Erlang.erlang.«==/2» _8 (.integer 0))) =
      .ok (.atom (if Plain b.toNat ∧ Test w 7 then "true" else "false")) := by
  have mask x := band_eq x (fill 128 7)
  rw [show ((fill 128 7 : Nat) : Int) = 36170086419038336 from rfl] at mask
  have flip : Erlang.erlang.«bxor/2» (.integer w)
    (.integer 3673524401933581) = .ok (.integer (w ^^^ fill 13 7 : Nat)) := rfl
  have ones : (282578800148737 : Int) = (fill 1 7 : Nat) := rfl
  have first : band w (fill 128 7) = w &&& fill 128 7 := rfl
  by_cases small : b.toNat < 128 <;> by_cases cr : b.toNat = 13 <;>
    by_cases high : w &&& fill 128 7 = 0 <;>
    by_cases zero : band (((w ^^^ fill 13 7 : Nat) : Int) - (fill 1 7 : Nat)) (fill 128 7) = 0 <;>
    simp [Plain, Test, ascii_eq, return_eq, small, cr, Except.andAlso, mask, flip, ones, first, high, zero]

/-- The function `skip_length/2` counts only plain bytes. -/
theorem skip_plain : ∀ (y : List UInt8) (a : Nat), ∃ k, «skip_length/2» (B y)
    (.integer a) = .ok (.integer (a + k : Nat)) ∧
    k ≤ y.length ∧ ∀ b ∈ y.take k, Plain b.toNat := by
  intro y
  generalize size : y.length = n
  induction n using Nat.strongRecOn generalizing y with
  | _ n ih =>
  intro a
  have more (j : Nat) (head rest : List UInt8) (eq : y = head ++ rest) (some_j : 0 < j)
    (len : head.length = j)
      (plain : ∀ b ∈ head, Plain b.toNat) :
      ∃ k, «skip_length/2» (B rest) (.integer (a + j : Nat)) = .ok (.integer (a + k : Nat)) ∧ k ≤ n ∧
        ∀ b ∈ y.take k, Plain b.toNat := by
    subst eq
    simp only [List.length_append] at size
    obtain ⟨k, run, fits, rest⟩ := ih rest.length (by omega) rest rfl (a + j)
    refine ⟨j + k, by rw [run, Nat.add_assoc], by omega, ?_⟩
    subst len
    simp only [List.take_length_add_append, List.mem_append]
    exact fun b m => m.elim (plain b) (rest b)
  have slow : ∃ k,
      (extract (matchInteger (B y) (.integer 8) 1 Bool.false Bool.false)
        (fun byte r => match matchTail r (.atom "all") 8 with
          | Bool.true => Except.guard
            (Except.andAlso (Erlang.erlang.«=</2» byte (.integer 127))
              (Erlang.erlang.«/=/2» byte (.integer 13)))
            (fun _ => do
              let _17 ← Erlang.erlang.«+/2» (.integer a) (.integer 1)
              «skip_length/2» r _17)
            (fun _ => .ok (.integer a))
          | _ => .ok (.integer a)) fun _ => .ok (.integer a)) = .ok (.integer (a + k : Nat)) ∧ k ≤ n ∧
        ∀ b ∈ y.take k, Plain b.toNat := by
    rcases y with _ | ⟨b, bs⟩
    · exact ⟨0, by rw [matchInteger_byte_nil]; rfl, by omega, by simp⟩
    · simp only [take_byte, extract_some, tail_B, slow_guard]
      by_cases plain : Plain b.toNat
      · obtain ⟨k, run, rest⟩ := more 1 [b] bs rfl (by decide) rfl (by simpa using plain)
        exact ⟨k, by simpa [plain, Except.guard] using run, rest⟩
      · exact ⟨0, by simp [plain], by omega, by simp⟩
  rw [«skip_length/2».eq_def]
  by_cases long : 8 ≤ y.length
  · obtain ⟨head, b, rest, len, rfl⟩ : ∃ head b rest, head.length = 7 ∧ y = head ++ b :: rest := by
      refine ⟨y.take 7, y[7], y.drop 8, by simp; omega, ?_⟩
      simp
    simp only [matchInteger_bytes head (b :: rest) _ 56 (by rw [len]; rfl), extract_some, take_byte, tail_B,
      fast_guard]
    by_cases test : Plain b.toNat ∧ Test (head.foldl (fun value b => value * 256 + b.toNat) 0) 7
    · have := (Test.plain (bytes := head) (by rw [len]; exact test.2))
      obtain ⟨k, run, done⟩ := more 8 (head ++ [b]) rest (by simp) (by decide) (by simp [len]) (by
        intro x m
        rcases List.mem_append.mp m with m | m
        · exact this x m
        · cases List.mem_singleton.mp m; exact test.1)
      exact ⟨k, by simpa [test, Except.guard] using run, done⟩
    · simp only [test, ↓reduceIte]
      exact slow
  · by_cases seven : y.length = 7
    · have := matchInteger_bytes y [] (by simp) 56 (by rw [seven]; rfl)
      simp only [List.append_nil] at this
      simp only [this, extract_some, matchInteger_byte_nil, extract_none]
      exact slow
    · have short : matchInteger (B y) (.integer 56) 1 Bool.false Bool.false = none := by
        have : ¬ 56 ≤ y.length * 8 := by omega
        simp [matchInteger, toBits_length_aligned, ByteArray.size, this]
      simp only [short, extract_none]
      exact slow

end Graphemes
