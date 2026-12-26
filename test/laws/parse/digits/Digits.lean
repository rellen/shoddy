module

public import Binaries
public import Clauses
public import Elixir.Float
public import Elixir.Integer
public import Elixir.Shoddy.Parse
public import Elixir.Shoddy.ParseLawsTest

@[expose] public section

set_option maxHeartbeats 4000000

set_option maxRecDepth 10000

namespace Digits

open Lynx

/-- The first byte is not a digit, or there is no byte. -/
abbrev Absent (bytes : List UInt8) : Prop := ∀ byte ∈ bytes.head?, byte.toNat < 48 ∨ 57 < byte.toNat

/-- The term of a binary with these bytes. -/
abbrev text (bytes : List UInt8) : Term := Binaries.bin ⟨bytes.toArray⟩

/-- The result of a match of the first byte. -/
theorem first_byte {bytes : List UInt8} (absent : Absent bytes) :
    Term.Bitstring.matchInteger (text bytes) (.integer 8) 1 Bool.false Bool.false = none ∨
      ∃ byte : UInt8, ∃ rest, (byte.toNat < 48 ∨ 57 < byte.toNat) ∧
        Term.Bitstring.matchInteger (text bytes) (.integer 8) 1 Bool.false Bool.false =
          some (.integer byte.toNat, rest) := by
  cases bytes with
  | nil => exact .inl Term.Bitstring.matchInteger_byte_nil
  | cons byte rest => exact .inr ⟨byte, _, absent byte rfl, Term.Bitstring.matchInteger_byte _ _ _⟩

theorem count_none {bytes : List UInt8} (absent : Absent bytes) (count : Int) :
    Elixir.Integer.«count_digits_nosign/3» (text bytes) (.integer 10) (.integer count) =
      .ok (.integer count) := by
  have whole : Term.Bitstring.matchTail (text bytes) (.atom "all") 1 = Bool.true := by
    simp [Term.Bitstring.matchTail, Nat.mod_one]
  have first := first_byte absent
  generalize text bytes = input at whole first
  delta Elixir.Integer.«count_digits_nosign/3»
  refine Clauses.of_fix fun self => ?_
  iterate 62
    clause
    · intro next
      rcases first with none | ⟨byte, rest, other, some⟩
      · simp only [none, Term.Bitstring.extract_none]
      · simp only [some, Term.Bitstring.extract_some]
        split
        · rename_i same
          have same := Term.integer.inj same
          split
          · first | omega | rfl
          · rfl
        · rfl
  simp only [whole]
  rfl

/-- The bytes after one optional sign. -/
abbrev unsigned : List UInt8 → List UInt8
  | [] => []
  | byte :: rest => if byte = 43 ∨ byte = 45 then rest else byte :: rest

theorem unsigned_sign {byte : UInt8} (rest : List UInt8) (sign : byte = 43 ∨ byte = 45) :
    unsigned (byte :: rest) = rest := ite_eq_left sign

theorem unsigned_other {byte : UInt8} (rest : List UInt8) (other : ¬(byte = 43 ∨ byte = 45)) :
    unsigned (byte :: rest) = byte :: rest := ite_eq_right other

theorem all_bytes (rest : List UInt8) (unit : Nat) (known : unit = 1 ∨ unit = 8) :
    Term.Bitstring.matchTail (text rest) (.atom "all") unit = Bool.true := by
  rcases known with rfl | rfl <;> simp [Term.Bitstring.matchTail, Nat.mod_one, Term.Bitstring.bitSize]
  split <;> omega

theorem no_sign {byte : UInt8} (other : ¬(byte = 43 ∨ byte = 45)) :
    ¬(byte.toNat : Int) = 43 ∧ ¬(byte.toNat : Int) = 45 := by
  refine ⟨fun same => other (.inl ?_), fun same => other (.inr ?_)⟩ <;>
    exact UInt8.toNat_inj.mp (Int.ofNat.inj same)

theorem count_error {bytes : List UInt8} (absent : Absent (unsigned bytes)) :
    Elixir.Integer.«count_digits/2» (text bytes) (.integer 10) = .ok (.integer 0) := by
  cases bytes with
  | nil =>
    simp only [Elixir.Integer.«count_digits/2», Term.Bitstring.matchInteger_byte_nil, Term.Bitstring.extract_none,
      all_bytes _ _ (.inl rfl), count_none absent]
  | cons byte rest =>
    simp only [Elixir.Integer.«count_digits/2», Term.Bitstring.matchInteger_byte, Term.Bitstring.extract_some,
      all_bytes _ _ (.inl rfl), Except.guard_ok]
    by_cases sign : byte = 43 ∨ byte = 45
    · rw [unsigned_sign rest sign] at absent
      have member : Term.isMember (.integer byte.toNat) [.integer 43, .integer 45] = .atom "true" := by
        rcases sign with rfl | rfl <;> rfl
      simp only [member, count_none absent]
      rfl
    · rw [unsigned_other rest sign] at absent
      have member : Term.isMember (.integer byte.toNat) [.integer 43, .integer 45] = .atom "false" := by
        simp [Term.isMember, no_sign sign]
      simp only [member, count_none absent]
      rfl

theorem integer_error {bytes : List UInt8} (absent : Absent (unsigned bytes)) :
    Elixir.Integer.«parse/1» (text bytes) = .ok (.atom "error") := by
  simp only [Elixir.Integer.«parse/1», Elixir.Integer.«parse/2», count_error absent]
  rfl

theorem float_unsigned {bytes : List UInt8} (absent : Absent bytes) :
    Elixir.Float.«parse_unsigned/1» (text bytes) = .ok (.atom "error") := by
  rcases first_byte absent with none | ⟨byte, rest, other, some⟩
  · simp only [Elixir.Float.«parse_unsigned/1», none, Term.Bitstring.extract_none]
    rfl
  · simp only [Elixir.Float.«parse_unsigned/1», some, Term.Bitstring.extract_some]
    split
    · rcases other with below | above
      · simp [show ¬ 48 ≤ (byte.toNat : Int) by omega]
      · simp [show ¬ (byte.toNat : Int) ≤ 57 by omega]
    · rfl

theorem float_error {bytes : List UInt8} (absent : Absent (unsigned bytes)) :
    Elixir.Float.«parse/1» (text bytes) = .ok (.atom "error") := by
  cases bytes with
  | nil =>
    simp only [Elixir.Float.«parse/1», Term.Bitstring.matchInteger_byte_nil, Term.Bitstring.extract_none,
      float_unsigned absent]
  | cons byte rest =>
    simp only [Elixir.Float.«parse/1», Term.Bitstring.matchInteger_byte, Term.Bitstring.extract_some,
      all_bytes _ _ (.inr rfl)]
    by_cases sign : byte = 43 ∨ byte = 45
    · rw [unsigned_sign rest sign] at absent
      have unsigned := float_unsigned absent
      rcases sign with rfl | rfl
      · exact unsigned
      · exact congrArg (· >>= _) unsigned
    · rw [unsigned_other rest sign] at absent
      split
      · rename_i same
        exact absurd (Term.integer.inj same) (no_sign sign).2
      · split
        · rename_i same
          exact absurd (Term.integer.inj same) (no_sign sign).1
        · exact float_unsigned absent

theorem no_digit_first {bytes : List UInt8}
    (none : Elixir.Shoddy.ParseLawsTest.«digit_first?/1» (text bytes) = .ok (.atom "false")) :
    Absent (unsigned bytes) := by
  cases bytes with
  | nil => exact fun _ none => nomatch none
  | cons first rest =>
    by_cases sign : first = 43 ∨ first = 45
    · rw [unsigned_sign rest sign]
      cases rest with
      | nil => exact fun _ none => nomatch none
      | cons byte rest =>
        have member : Term.isMember (.integer first.toNat) [.integer 43, .integer 45] = .atom "true" := by
          rcases sign with rfl | rfl <;> rfl
        simp only [Elixir.Shoddy.ParseLawsTest.«digit_first?/1», Term.Bitstring.matchInteger_byte,
          Term.Bitstring.extract_some, all_bytes _ _ (.inr rfl), member, Except.guard_ok] at none
        simp at none
        intro _ same
        cases Option.some.inj same
        omega
    · rw [unsigned_other rest sign]
      have member : Term.isMember (.integer first.toNat) [.integer 43, .integer 45] = .atom "false" := by
        simp [Term.isMember, no_sign sign]
      cases rest with
      | nil =>
        simp only [Elixir.Shoddy.ParseLawsTest.«digit_first?/1», Term.Bitstring.matchInteger_byte,
          Term.Bitstring.matchInteger_byte_nil, Term.Bitstring.extract_none, Term.Bitstring.extract_some,
          all_bytes _ _ (.inr rfl)] at none
        simp at none
        intro _ same
        cases Option.some.inj same
        omega
      | cons byte rest =>
        simp only [Elixir.Shoddy.ParseLawsTest.«digit_first?/1», Term.Bitstring.matchInteger_byte,
          Term.Bitstring.extract_some, all_bytes _ _ (.inr rfl), member, Except.guard_ok] at none
        simp at none
        intro _ same
        cases Option.some.inj same
        omega

theorem of_is_integer {value : Term} (test : Erlang.erlang.«is_integer/1» value = .ok (.atom "true")) :
    ∃ number, value = .integer number := by
  cases value <;> simp at test
  exact ⟨_, rfl⟩

theorem limits {min max : Term} (kind : String) (known : kind = "integer" ∨ kind = "number")
    (range : Elixir.Shoddy.ParseLawsTest.«range?/2» min max = .ok (.atom "true")) :
    Elixir.Shoddy.Parse.«limits!/2» (.list [.tuple #[.atom "min", min], .tuple #[.atom "max", max]]) (.atom kind) =
      .ok (.tuple #[min, max]) := by
  unfold Elixir.Shoddy.ParseLawsTest.«range?/2» at range
  split at range
  · rcases known with rfl | rfl <;> rfl
  · cases max <;> simp at range
    rcases known with rfl | rfl <;> rfl
  · cases min <;> simp at range
    rcases known with rfl | rfl <;> rfl
  · simp only [Except.andAlso_eq_true] at range
    obtain ⟨⟨first, second⟩, ordered⟩ := range
    obtain ⟨low, rfl⟩ := of_is_integer first
    obtain ⟨high, rfl⟩ := of_is_integer second
    have ordered : ¬ high < low := by simpa using ordered
    have options : Elixir.Keyword.«validate!/2» (.list [.tuple #[.atom "min", .integer low], .tuple #[.atom "max", .integer high]])
        (.list [.tuple #[.atom "min", .atom "nil"], .tuple #[.atom "max", .atom "nil"]]) =
          .ok (.list [.tuple #[.atom "min", .integer low], .tuple #[.atom "max", .integer high]]) := rfl
    have first : Elixir.Shoddy.Parse.«limit!/3» (.list [.tuple #[.atom "min", .integer low], .tuple #[.atom "max", .integer high]])
        (.atom "min") (.atom kind) = .ok (.integer low) := by rcases known with rfl | rfl <;> rfl
    have second : Elixir.Shoddy.Parse.«limit!/3» (.list [.tuple #[.atom "min", .integer low], .tuple #[.atom "max", .integer high]])
        (.atom "max") (.atom kind) = .ok (.integer high) := by rcases known with rfl | rfl <;> rfl
    simp [Elixir.Shoddy.Parse.«limits!/2», options, first, second, ordered, Term.compareExact_step,
      Term.Compare.compareStep]

end Digits
