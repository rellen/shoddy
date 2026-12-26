module

public import Binaries
public import Elixir.Shoddy.Parse
public import Elixir.Shoddy.ParseLawsTest
public import Elixir.URI
public import Erlang.uri_string

@[expose] public section

namespace Paths

open Lynx Erlang.uri_string

/-- The term of a binary with these bytes. -/
abbrev text (bytes : List UInt8) : Term := Binaries.bin ⟨bytes.toArray⟩

theorem utf8_byte {byte : UInt8} (ascii : byte.toNat < 128) (rest : List UInt8) :
    Term.Bitstring.matchUtf8 (text (byte :: rest)) = some (.integer byte.toNat, text rest) := by
  obtain ⟨encoded, built, _, matched⟩ := Term.Bitstring.matchUtf8_construct byte.toNat
    (Term.Bitstring.toBits ⟨rest.toArray⟩ 0) (by omega) (by omega)
  rw [Term.Bitstring.utf8Segment_ascii byte ascii] at built
  have joined := Term.Bitstring.append_bits encoded (Term.Bitstring.toBits ⟨rest.toArray⟩ 0)
  rw [← Except.ok.inj built, Term.Bitstring.ofBits_toBits_aligned] at joined
  rw [← Except.ok.inj joined, Term.Bitstring.ofBits_toBits_aligned] at matched
  exact matched

theorem utf8_nil : Term.Bitstring.matchUtf8 (text []) = none := by decide +kernel

theorem all_bytes (rest : List UInt8) : Term.Bitstring.matchTail (text rest) (.atom "all") 8 = Bool.true := by
  simp [Term.Bitstring.matchTail, Term.Bitstring.bitSize]
  split <;> omega

/-- The bytes that `path?/1` accepts. -/
def characters : List UInt8 :=
  [47, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115,
    116, 117, 118, 119, 120, 121, 122, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77,
    78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 48, 49, 50, 51, 52, 53, 54,
    55, 56, 57, 45, 46, 95, 126, 37, 64, 33, 36, 38, 39, 40, 41, 42, 43, 44, 59, 61]


/-- These are the results of the tests in `uri_string` for a byte of a path. -/
structure Known (byte : UInt8) : Prop where
  ascii : byte.toNat < 128
  question : byte ≠ 63
  hash : byte ≠ 35
  scheme : «is_scheme/1» (.integer byte.toNat) = .ok (.atom "true") ∨
    «is_scheme/1» (.integer byte.toNat) = .ok (.atom "false")
  colon : byte ≠ 58
  alpha : «is_alpha/1» (.integer byte.toNat) = .ok (.atom "true") ∨
    «is_alpha/1» (.integer byte.toNat) = .ok (.atom "false")
  slash : byte = 47 ∨ («is_pchar/1» (.integer byte.toNat) = .ok (.atom "true") ∧
    «is_segment_nz_nc/1» (.integer byte.toNat) = .ok (.atom "true"))

theorem known : ∀ byte ∈ characters, Known byte := by
  repeat
    refine List.forall_mem_cons.2 ⟨⟨by decide, by decide, by decide,
      by first | exact .inl rfl | exact .inr rfl, by decide, by first | exact .inl rfl | exact .inr rfl,
      by first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩⟩, ?_⟩
  exact fun _ none => nomatch none

theorem all_bits (rest : List UInt8) : Term.Bitstring.matchTail (text rest) (.atom "all") 1 = Bool.true := by
  simp [Term.Bitstring.matchTail, Nat.mod_one]

theorem not_byte {byte : UInt8} {number : UInt8} (other : byte ≠ number) :
    ¬(byte.toNat : Int) = number.toNat :=
  fun same => other (UInt8.toNat_inj.mp (Int.ofNat.inj same))

theorem segment {bytes : List UInt8} (path : ∀ byte ∈ bytes, Known byte) (uri : Term) :
    «parse_segment/2» (text bytes) uri = .ok (.tuple #[text [], uri]) := by
  induction bytes with
  | nil =>
    rw [«parse_segment/2»]
    simp only [utf8_nil, Term.Bitstring.extract_none, Term.Bitstring.matchEnd_byte_nil]
    rfl
  | cons byte rest again =>
    have fact := path byte (by simp)
    have again := again fun byte inside => path byte (by simp [inside])
    have question := not_byte fact.question
    have hash := not_byte fact.hash
    rw [«parse_segment/2»]
    simp only [utf8_byte fact.ascii, Term.Bitstring.extract_some, all_bytes, again]
    rcases fact.slash with rfl | ⟨pchar, _⟩
    · rfl
    · simp only [pchar]
      split
      · rfl
      · split
        · exact absurd (Term.integer.inj (by assumption)) question
        · split
          · exact absurd (Term.integer.inj (by assumption)) hash
          · rfl


theorem segment_nz_nc {bytes : List UInt8} (path : ∀ byte ∈ bytes, Known byte) (uri : Term) :
    «parse_segment_nz_nc/2» (text bytes) uri = .ok (.tuple #[text [], uri]) := by
  induction bytes with
  | nil =>
    rw [«parse_segment_nz_nc/2»]
    simp only [utf8_nil, Term.Bitstring.extract_none, Term.Bitstring.matchEnd_byte_nil]
    rfl
  | cons byte rest again =>
    have fact := path byte (by simp)
    have others : ∀ byte ∈ rest, Known byte := fun byte inside => path byte (by simp [inside])
    have question := not_byte fact.question
    have hash := not_byte fact.hash
    rw [«parse_segment_nz_nc/2»]
    simp only [utf8_byte fact.ascii, Term.Bitstring.extract_some, all_bytes, again others, segment others]
    rcases fact.slash with rfl | ⟨_, segment⟩
    · rfl
    · simp only [segment]
      split
      · rfl
      · split
        · exact absurd (Term.integer.inj (by assumption)) question
        · split
          · exact absurd (Term.integer.inj (by assumption)) hash
          · rfl

/-- The exception of `uri_string` for text that has no scheme. -/
abbrev invalid (part : Term) : Exception :=
  .throw (.tuple #[.atom "error", .atom "invalid_uri", part])

theorem scheme {bytes : List UInt8} (path : ∀ byte ∈ bytes, Known byte) (uri : Term) :
    ∃ part, «parse_scheme/2» (text bytes) uri = .error (invalid part) := by
  induction bytes with
  | nil =>
    rw [«parse_scheme/2»]
    simp only [utf8_nil, Term.Bitstring.extract_none, Term.Bitstring.matchEnd_byte_nil]
    exact ⟨_, rfl⟩
  | cons byte rest again =>
    have fact := path byte (by simp)
    obtain ⟨part, again⟩ := again fun byte inside => path byte (by simp [inside])
    have colon := not_byte fact.colon
    rw [«parse_scheme/2»]
    simp only [utf8_byte fact.ascii, Term.Bitstring.extract_some, all_bytes, again]
    split
    · exact absurd (Term.integer.inj (by assumption)) colon
    · rcases fact.scheme with test | test <;> simp only [test] <;> exact ⟨_, rfl⟩

theorem scheme_start {byte : UInt8} {rest : List UInt8} (path : ∀ item ∈ byte :: rest, Known item) (uri : Term) :
    ∃ part, «parse_scheme_start/2» (text (byte :: rest)) uri = .error (invalid part) := by
  have fact := path byte (by simp)
  obtain ⟨part, scheme⟩ := scheme (bytes := rest) (fun byte inside => path byte (by simp [inside])) uri
  simp only [«parse_scheme_start/2», utf8_byte fact.ascii, Term.Bitstring.extract_some, all_bytes, scheme]
  rcases fact.alpha with test | test <;> simp only [test] <;> exact ⟨_, rfl⟩

theorem whole_part {bytes : List UInt8} (path : ∀ byte ∈ bytes, Known byte) :
    «calculate_parsed_part/2» (text bytes) (text []) = .ok (text bytes) := by
  cases bytes with
  | nil => rfl
  | cons first rest =>
    have fact := path _ (List.getLast_mem (List.cons_ne_nil first rest))
    have question := not_byte fact.question
    have hash := not_byte fact.hash
    have last := Erlang.binary.last_binary (first :: rest) (List.cons_ne_nil first rest)
    simp only [«calculate_parsed_part/2», «strip_last_char/2», last]
    simp_all

theorem relative_part {byte : UInt8} {rest : List UInt8} (path : ∀ item ∈ byte :: rest, Known item)
    (slashes : ¬ (byte = 47 ∧ rest.head? = some 47)) :
    «parse_relative_part/2» (text (byte :: rest)) (.map []) = .ok (.map [(.atom "path", text (byte :: rest))]) := by
  have fact := path byte (by simp)
  have others : ∀ byte ∈ rest, Known byte := fun byte inside => path byte (by simp [inside])
  have question := not_byte fact.question
  have hash := not_byte fact.hash
  have added (part : Term) : Erlang.maps.«put/3» (.atom "path") part (.map []) = .ok (.map [(.atom "path", part)]) := rfl
  by_cases slash : byte = 47
  · subst slash
    have whole : «calculate_parsed_part/2» (text rest) (text []) = .ok (text rest) := whole_part others
    cases rest with
    | nil =>
      simp only [«parse_relative_part/2», utf8_byte fact.ascii, utf8_nil, Term.Bitstring.extract_none,
        Term.Bitstring.extract_some, all_bytes, segment others]
      rfl
    | cons second rest =>
      have other : ¬(second.toNat : Int) = 47 := not_byte (number := 47) fun same => slashes ⟨rfl, congrArg some same⟩
      simp only [«parse_relative_part/2», utf8_byte fact.ascii, utf8_byte (others second (by simp)).ascii,
        Term.Bitstring.extract_some, all_bytes, segment others]
      change (match Term.integer second.toNat with | .integer 47 => _ | _ => _) = _
      split
      · exact absurd (Term.integer.inj (by assumption)) other
      · change («calculate_parsed_part/2» (text (second :: rest)) (text []) >>= _) = _
        rw [whole]
        simp only [Except.ok_bind, Term.Bitstring.binarySegment_aligned]
        rfl
  · have slash := not_byte slash
    have segment := (fact.slash.resolve_left ‹_›).2
    simp only [«parse_relative_part/2», utf8_byte fact.ascii, Term.Bitstring.extract_some, all_bytes,
      segment_nz_nc others, Term.Bitstring.utf8Segment_ascii byte fact.ascii, segment]
    split
    · exact absurd (Term.integer.inj (by assumption)) slash
    · split
      · exact absurd (Term.integer.inj (by assumption)) slash
      · split
        · exact absurd (Term.integer.inj (by assumption)) question
        · split
          · exact absurd (Term.integer.inj (by assumption)) hash
          · simp only [Except.ok_bind, whole_part others, Term.Bitstring.binarySegment_aligned]
            rfl

theorem parsed {bytes : List UInt8} (path : ∀ byte ∈ bytes, Known byte)
    (slashes : ¬ (bytes.head? = some 47 ∧ bytes.tail.head? = some 47)) :
    «parse/1» (text bytes) = .ok (.map [(.atom "path", text bytes)]) := by
  cases bytes with
  | nil => rfl
  | cons byte rest =>
    obtain ⟨part, start⟩ := scheme_start path (.map [])
    have relative := relative_part path fun both => slashes ⟨congrArg some both.1, both.2⟩
    simp only [«parse/1», «parse_uri_reference/2», start, relative]
    rfl

/-- The term that `URI.new/1` makes from a path. -/
abbrev uri (path : Term) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.URI"), (.atom "authority", .atom "nil"), (.atom "fragment", .atom "nil"),
    (.atom "host", .atom "nil"), (.atom "path", path), (.atom "port", .atom "nil"), (.atom "query", .atom "nil"),
    (.atom "scheme", .atom "nil"), (.atom "userinfo", .atom "nil")]

theorem from_map (bytes : List UInt8) :
    ∃ path, Elixir.URI.«uri_from_map/1» (.map [(.atom "path", text bytes)]) = .ok (uri path) := by
  cases bytes with
  | nil =>
    refine ⟨.atom "nil", ?_⟩
    rw [Elixir.URI.«uri_from_map/1»]
    change Elixir.URI.«uri_from_map/1» (.map [(.atom "path", .atom "nil")]) = _
    rw [Elixir.URI.«uri_from_map/1»]
    rfl
  | cons byte rest =>
    refine ⟨text (byte :: rest), ?_⟩
    rw [Elixir.URI.«uri_from_map/1»]
    rfl

theorem valid {bytes : List UInt8} (path : ∀ byte ∈ bytes, Known byte) :
    Elixir.String.«valid_utf8?/1» (text bytes) = .ok (.atom "true") := by
  induction bytes with
  | nil =>
    rw [Elixir.String.«valid_utf8?/1»]
    simp only [utf8_nil, Term.Bitstring.extract_none, Term.Bitstring.matchEnd_byte_nil]
    rfl
  | cons byte rest again =>
    have fact := path byte (.head _)
    rw [Elixir.String.«valid_utf8?/1»]
    simp only [utf8_byte fact.ascii, Term.Bitstring.extract_some, all_bits, again fun byte place => path byte (.tail _ place)]

theorem no_scheme {bytes : List UInt8} (path : ∀ byte ∈ bytes, Known byte)
    (slashes : ¬ (bytes.head? = some 47 ∧ bytes.tail.head? = some 47)) :
    Elixir.Shoddy.Parse.«uri/1» (text bytes) = .ok (.tuple #[.atom "error", .atom "no_scheme"]) := by
  obtain ⟨path, map⟩ := from_map bytes
  have new : Elixir.URI.«new/1» (text bytes) = .ok (.tuple #[.atom "ok", uri path]) := by
    change (do
      let parsed ← «parse/1» (text bytes)
      _) = _
    rw [parsed ‹_› slashes]
    change (Elixir.URI.«uri_from_map/1» (.map [(.atom "path", text bytes)]) >>= _) = _
    rw [map]
    rfl
  have checked : Elixir.String.«valid?/1» (text bytes) = .ok (.atom "true") := by
    simp [Elixir.String.«valid?/1», Elixir.String.«valid?/2», all_bytes, valid ‹_›]
  have made : Elixir.Shoddy.Parse.«new_uri/1» (text bytes) = .ok (.tuple #[.atom "ok", uri path]) := by
    simp [Elixir.Shoddy.Parse.«new_uri/1», checked, new, Term.isMember]
  change (Elixir.Shoddy.Parse.«new_uri/1» (text bytes) >>= _) = _
  rw [made]
  rfl

theorem listed : ∀ byte : Fin 256, (97 ≤ byte.val ∧ byte.val ≤ 122) ∨ (65 ≤ byte.val ∧ byte.val ≤ 90) ∨
    (48 ≤ byte.val ∧ byte.val ≤ 57) ∨
    byte.val ∈ [47, 45, 46, 95, 126, 37, 64, 33, 36, 38, 39, 40, 41, 42, 43, 44, 59, 61] →
      UInt8.ofNat byte.val ∈ characters := by
  decide +kernel

theorem of_test {test : Except Exception Term}
    (passed : Except.guardPassed (Except.tryWith (do Erlang.erlang.«=:=/2» (← test) (.atom "true"))
      (fun value => pure value) (fun _ => pure (.atom "false"))) = Bool.true) :
    test = .ok (.atom "true") := by
  cases test with
  | error raised => cases raised <;> simp [Except.guardPassed, Except.tryWith] at passed
  | ok value =>
    by_cases same : value = .atom "true"
    · rw [same]
    · simp [Except.guardPassed, Erlang.erlang.«=:=/2», same] at passed

theorem of_path {bytes : List UInt8}
    (path : Elixir.Shoddy.ParseLawsTest.«path?/1» (text bytes) = .ok (.atom "true")) :
    ∀ byte ∈ bytes, Known byte := by
  induction bytes with
  | nil => exact fun _ none => nomatch none
  | cons byte rest again =>
    rw [Elixir.Shoddy.ParseLawsTest.«path?/1»] at path
    simp only [Term.Bitstring.matchInteger_byte, Term.Bitstring.extract_some, all_bytes, Except.guard_wf] at path
    split at path
    · exact nomatch path
    · split at path
      · rename_i passed
        have test := of_test passed
        simp only [Except.orElse_eq_true, Except.andAlso_eq_true, Except.ok.injEq] at test
        have inside := listed ⟨byte.toNat, byte.toNat_lt⟩ (by
          simp at test ⊢
          omega)
        intro item place
        rcases List.mem_cons.mp place with rfl | place
        · simpa using known _ inside
        · exact again path item place
      · simp only [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide, decide_eq_true_eq,
          Term.binary_compareExact_eq] at path
        simp at path

theorem of_slashes {bytes : List UInt8}
    (slashes : Elixir.Shoddy.ParseLawsTest.«two_slashes_first?/1» (text bytes) ≠ .ok (.atom "true")) :
    ¬ (bytes.head? = some 47 ∧ bytes.tail.head? = some 47) := by
  rintro ⟨first, second⟩
  match bytes, first, second with
  | first :: second :: rest, same, equal =>
    cases Option.some.inj same
    cases Option.some.inj equal
    refine slashes ?_
    simp only [Elixir.Shoddy.ParseLawsTest.«two_slashes_first?/1», Term.Bitstring.matchInteger_byte,
      Term.Bitstring.extract_some, all_bytes]
    rfl

end Paths
