module

public import Whitespace
public import Binaries
public import Elixir.String

public section

namespace Trims

open Lynx Term.Bitstring Elixir.String.Break Whitespace

/-- The term of a binary with these bytes. -/
abbrev text (bytes : List UInt8) : Term := .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

/-- The integer that a pattern reads from the bytes. -/
@[expose] def value (bytes : List UInt8) : Int := (bytes.foldl (fun n byte => n * 256 + byte.toNat) 0 : Nat)

theorem read_few (bytes : List UInt8) (width : Int) (short : (bytes.length * 8 : Int) < width) :
    matchInteger (text bytes) (.integer width) 1 false false = none := by
  have : (toBits ⟨bytes.toArray⟩ 0).length = bytes.length * 8 := by
    rw [toBits_length_aligned]; simp [ByteArray.size]
  have wide : ¬ width.toNat ≤ bytes.length * 8 := by omega
  simp [matchInteger, this, wide]

theorem read_code (code rest : List UInt8) (width : Int) (exact : code.length * 8 = width) :
    matchInteger (text (code ++ rest)) (.integer width) 1 false false =
      some (.integer (value code), text rest) := matchInteger_bytes code rest (valid_aligned _) width exact

theorem tail (bytes : List UInt8) : matchTail (text bytes) (.atom "all") 1 = true := by
  simp [matchTail, Nat.mod_one]

abbrev wide : List Int :=
  [14909568, 14844319, 14844079, 14844073, 14844072, 14844032, 14844033, 14844034, 14844035, 14844036, 14844037,
    14844038, 14844039, 14844040, 14844041, 14844042, 14785152]

abbrev pairs : List Int := [49824, 49797]

abbrev narrow : List Int := [32, 9, 10, 11, 12, 13]

theorem known_code : ∀ code ∈ codes, (code.length = 3 ∧ value code ∈ wide) ∨
    (code.length = 2 ∧ value code ∈ pairs) ∨ (code.length = 1 ∧ value code ∈ narrow) := by
  decide +kernel

theorem of_nat {byte : UInt8} {n : Nat} (same : byte.toNat = n) : byte = UInt8.ofNat n := by
  subst same; simp

theorem of_wide {a b c : UInt8} (known : value [a, b, c] ∈ wide) : [a, b, c] ∈ codes := by
  have all : ∀ n ∈ wide, [UInt8.ofNat (n.toNat / 65536), UInt8.ofNat (n.toNat / 256 % 256),
    UInt8.ofNat (n.toNat % 256)] ∈ codes := by decide +kernel
  have listed := all _ known
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  rwa [← of_nat (byte := a) (by simp [value]; omega), ← of_nat (byte := b) (by simp [value]; omega),
    ← of_nat (byte := c) (by simp [value]; omega)] at listed

theorem of_pairs {a b : UInt8} (known : value [a, b] ∈ pairs) : [a, b] ∈ codes := by
  have all : ∀ n ∈ pairs, [UInt8.ofNat (n.toNat / 256), UInt8.ofNat (n.toNat % 256)] ∈ codes := by
    decide +kernel
  have listed := all _ known
  have := a.toNat_lt
  have := b.toNat_lt
  rwa [← of_nat (byte := a) (by simp [value]; omega), ← of_nat (byte := b) (by simp [value]; omega)] at listed

theorem of_narrow {a : UInt8} (known : value [a] ∈ narrow) : [a] ∈ codes := by
  have all : ∀ n ∈ narrow, [UInt8.ofNat n.toNat] ∈ codes := by decide +kernel
  have listed := all _ known
  rwa [← of_nat (byte := a) (by simp [value])] at listed

/-- The bytes at the start of the text do not make one of these integers. -/
def Avoids (bytes : List UInt8) (width : Int) (known : List Int) : Prop :=
  matchInteger (text bytes) (.integer width) 1 false false = none ∨
    ∃ n rest, matchInteger (text bytes) (.integer width) 1 false false = some (.integer n, rest) ∧ n ∉ known

theorem avoids {bytes : List UInt8} (size : Nat) (width : Int) (exact : size * 8 = width) (known : List Int)
    (absent : size ≤ bytes.length → value (bytes.take size) ∉ known) : Avoids bytes width known := by
  by_cases fits : size ≤ bytes.length
  · refine .inr ⟨_, text (bytes.drop size), ?_, absent fits⟩
    conv => lhs; rw [← List.take_append_drop size bytes]
    exact read_code _ _ _ (by simp [Nat.min_eq_left fits, exact])
  · exact .inl (read_few _ _ (by omega))

macro "pass " h:ident : tactic => `(tactic|
  (rcases $h:ident with absent | ⟨n, other, some, apart⟩ <;> first
    | simp only [absent, extract_none]
    | (simp only [wide, pairs, narrow, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
       simp only [some, extract_some, Term.integer.injEq, apart, imp_self, implies_true])))

theorem leading_wide {bytes rest : List UInt8} {n : Int}
    (found : matchInteger (text bytes) (.integer 24) 1 false false = some (.integer n, text rest))
    (known : n ∈ wide) : «do_trim_leading/1» (text bytes) = «do_trim_leading/1» (text rest) := by
  conv => lhs; rw [«do_trim_leading/1».eq_def]
  simp only [wide, List.mem_cons, List.not_mem_nil, or_false] at known
  repeat' rcases known with rfl | known
  all_goals try subst known
  all_goals simp only [found, extract_some, tail]

theorem leading_pairs {bytes rest : List UInt8} {n : Int} (first : Avoids bytes 24 wide)
    (found : matchInteger (text bytes) (.integer 16) 1 false false = some (.integer n, text rest))
    (known : n ∈ pairs) : «do_trim_leading/1» (text bytes) = «do_trim_leading/1» (text rest) := by
  conv => lhs; rw [«do_trim_leading/1».eq_def]
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl <;> pass first <;> simp only [found, extract_some, tail]

theorem leading_narrow {bytes rest : List UInt8} {n : Int} (first : Avoids bytes 24 wide)
    (second : Avoids bytes 16 pairs)
    (found : matchInteger (text bytes) (.integer 8) 1 false false = some (.integer n, text rest))
    (known : n ∈ narrow) : «do_trim_leading/1» (text bytes) = «do_trim_leading/1» (text rest) := by
  conv => lhs; rw [«do_trim_leading/1».eq_def]
  pass first <;> pass second <;> 
    simp only [narrow, List.mem_cons, List.not_mem_nil, or_false] at known <;>
    rcases known with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [found, extract_some, tail]

theorem leading_none {bytes : List UInt8} (first : Avoids bytes 24 wide) (second : Avoids bytes 16 pairs)
    (third : Avoids bytes 8 narrow) : «do_trim_leading/1» (text bytes) = .ok (text bytes) := by
  rw [«do_trim_leading/1».eq_def]
  pass first <;> pass second <;> pass third <;> simp only [tail, Except.pure_eq_ok]

theorem avoids_wide {bytes : List UInt8} (none : ∀ code ∈ codes, code.length = 3 → ¬ code <+: bytes) :
    Avoids bytes 24 wide := by
  refine avoids 3 _ rfl _ fun fits known => ?_
  rcases bytes with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> try simp at fits
  exact none _ (of_wide known) rfl (by simp)

theorem avoids_pairs {bytes : List UInt8} (none : ∀ code ∈ codes, code.length = 2 → ¬ code <+: bytes) :
    Avoids bytes 16 pairs := by
  refine avoids 2 _ rfl _ fun fits known => ?_
  rcases bytes with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> try simp at fits
  exact none _ (of_pairs known) rfl (by simp)

theorem avoids_narrow {bytes : List UInt8} (none : ∀ code ∈ codes, code.length = 1 → ¬ code <+: bytes) :
    Avoids bytes 8 narrow := by
  refine avoids 1 _ rfl _ fun fits known => ?_
  rcases bytes with _ | ⟨a, rest⟩ <;> try simp at fits
  exact none _ (of_narrow known) rfl (by simp)

theorem leading_step (bytes : List UInt8) :
    (∃ code ∈ codes, ∃ rest, bytes = code ++ rest ∧
      «do_trim_leading/1» (text bytes) = «do_trim_leading/1» (text rest)) ∨
    (Bare codes bytes ∧ «do_trim_leading/1» (text bytes) = .ok (text bytes)) := by
  by_cases start : ∃ code ∈ codes, code <+: bytes
  · obtain ⟨code, member, rest, rfl⟩ := start
    refine .inl ⟨code, member, rest, rfl, ?_⟩
    have other (size : Nat) (different : code.length ≠ size) :
        ∀ other ∈ codes, other.length = size → ¬ other <+: code ++ rest := fun other known same start =>
      different (same_code separable member known (List.prefix_append _ _) start ▸ same)
    rcases known_code code member with ⟨size, known⟩ | ⟨size, known⟩ | ⟨size, known⟩
    · exact leading_wide (read_code _ _ _ (by simp [size])) known
    · exact leading_pairs (avoids_wide (other 3 (by omega))) (read_code _ _ _ (by simp [size])) known
    · exact leading_narrow (avoids_wide (other 3 (by omega))) (avoids_pairs (other 2 (by omega)))
        (read_code _ _ _ (by simp [size])) known
  · have bare : Bare codes bytes := fun code member begins => start ⟨code, member, begins⟩
    exact .inr ⟨bare, leading_none (avoids_wide fun _ member _ => bare _ member)
      (avoids_pairs fun _ member _ => bare _ member) (avoids_narrow fun _ member _ => bare _ member)⟩

theorem leading (bytes : List UInt8) : ∃ first inner, Only codes first ∧ bytes = first ++ inner ∧
    Bare codes inner ∧ «do_trim_leading/1» (text bytes) = .ok (text inner) := by
  rcases leading_step bytes with ⟨code, member, rest, rfl, same⟩ | ⟨bare, returned⟩
  · have filled : code ≠ [] := (separable code member).1
    have := List.length_pos_iff.mpr filled
    obtain ⟨first, inner, only, rfl, bare, returned⟩ := leading rest
    exact ⟨code ++ first, inner, (Only.code member).append only, by simp, bare, same.trans returned⟩
  · exact ⟨[], bytes, .nil, rfl, bare, returned⟩
termination_by bytes.length
decreasing_by simp_all

theorem ended : matchEnd (text []) = true := rfl

theorem not_ended (a : UInt8) (rest : List UInt8) : matchEnd (text (a :: rest)) = false := matchEnd_byte a rest _

theorem read_byte (a : UInt8) (rest : List UInt8) :
    matchInteger (text (a :: rest)) (.integer 8) 1 false false = some (.integer a.toNat, text rest) :=
  matchInteger_byte a rest (valid_aligned _)

theorem read_none : matchInteger (text []) (.integer 8) 1 false false = none := matchInteger_byte_nil

theorem short_empty : «do_trim_trailing_s/1» (text []) = .ok (text []) := by
  rw [«do_trim_trailing_s/1».eq_def]
  simp only [read_few [] 16 (by simp), read_none, extract_none, Except.pure_eq_ok]

theorem short_one (a : UInt8) : «do_trim_trailing_s/1» (text [a]) =
    .ok (text (if value [a] ∈ narrow then [] else [a])) := by
  rw [«do_trim_trailing_s/1».eq_def]
  simp only [read_few [a] 16 (by simp), read_byte, read_none, extract_some, extract_none]
  have same : value [a] = a.toNat := by simp [value]
  by_cases known : value [a] ∈ narrow
  · simp only [ite_eq_left known]
    rw [same] at known
    generalize (a.toNat : Int) = n at known
    simp only [narrow, List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ended]
  · simp only [ite_eq_right known]
    rw [same] at known
    simp only [narrow, List.mem_cons, List.not_mem_nil, or_false, not_or] at known
    simp only [Term.integer.injEq, known, imp_self, Except.pure_eq_ok]

theorem long_none {bytes u v w : Term} {n m x y z : Int}
    (all : matchInteger bytes (.integer 24) 1 false false = some (.integer n, u))
    (first : matchInteger bytes (.integer 8) 1 false false = some (.integer x, v))
    (both : matchInteger v (.integer 16) 1 false false = some (.integer m, u))
    (second : matchInteger v (.integer 8) 1 false false = some (.integer y, w))
    (third : matchInteger w (.integer 8) 1 false false = some (.integer z, u))
    (h1 : n ∉ wide) (h2 : m ∉ pairs) (h3 : z ∉ narrow) : 
    «do_trim_trailing_l/1» bytes = .ok (.integer 0) := by
  rw [«do_trim_trailing_l/1».eq_def]
  simp only [wide, pairs, narrow, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h2 h3
  simp only [all, first, both, second, third, extract_some, Term.integer.injEq, h1, h2, h3, imp_self]
  by_cases one : x ∈ narrow <;> by_cases two : y ∈ narrow <;>
    simp only [narrow, List.mem_cons, List.not_mem_nil, or_false, not_or] at one two
  · rcases one with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases two with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Except.pure_eq_ok]
  · rcases one with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [two, Term.integer.injEq, imp_self, Except.pure_eq_ok]
  · rcases two with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [one, Term.integer.injEq, imp_self, Except.pure_eq_ok]
  · simp only [one, two, Term.integer.injEq, imp_self, Except.pure_eq_ok]

theorem long_narrow {bytes u v w : Term} {n m x y z : Int}
    (all : matchInteger bytes (.integer 24) 1 false false = some (.integer n, u))
    (first : matchInteger bytes (.integer 8) 1 false false = some (.integer x, v))
    (both : matchInteger v (.integer 16) 1 false false = some (.integer m, u))
    (second : matchInteger v (.integer 8) 1 false false = some (.integer y, w))
    (third : matchInteger w (.integer 8) 1 false false = some (.integer z, u)) (ends : matchEnd u = true)
    (h1 : n ∉ wide) (h2 : m ∉ pairs) (h3 : z ∈ narrow) : 
    «do_trim_trailing_l/1» bytes = .ok (.integer (if y = z then (if x = z then -3 else -2) else -1)) := by
  rw [«do_trim_trailing_l/1».eq_def]
  simp only [wide, pairs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h2
  simp only [narrow, List.mem_cons, List.not_mem_nil, or_false] at h3
  by_cases one : x ∈ narrow <;> by_cases two : y ∈ narrow <;>
    simp only [narrow, List.mem_cons, List.not_mem_nil, or_false, not_or] at one two
  all_goals rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [all, first, both, second, third, ends, extract_some, Term.integer.injEq, h1, h2, imp_self]
  all_goals clear all first both second third ends h1 h2
  iterate 6
    · rcases one with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases two with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  iterate 6
    · simp only [two, reduceIte]
      rcases one with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [two, Term.integer.injEq, imp_self, Except.pure_eq_ok]
  iterate 6
    · simp only [one, reduceIte]
      rcases two with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [one, Term.integer.injEq, imp_self, reduceIte, Int.reduceEq, Except.pure_eq_ok]
  all_goals simp only [one, two, Term.integer.injEq, imp_self, reduceIte, Except.pure_eq_ok]

theorem long_wide {bytes u : Term} {n : Int}
    (all : matchInteger bytes (.integer 24) 1 false false = some (.integer n, u)) (ends : matchEnd u = true)
    (h1 : n ∈ wide) : «do_trim_trailing_l/1» bytes = .ok (.integer (-3)) := by
  rw [«do_trim_trailing_l/1».eq_def]
  simp only [wide, List.mem_cons, List.not_mem_nil, or_false] at h1
  repeat' rcases h1 with rfl | h1
  all_goals try subst h1
  all_goals simp only [all, ends, extract_some, Except.pure_eq_ok]

theorem long_pairs {bytes u v : Term} {n m x : Int}
    (all : matchInteger bytes (.integer 24) 1 false false = some (.integer n, u))
    (first : matchInteger bytes (.integer 8) 1 false false = some (.integer x, v))
    (both : matchInteger v (.integer 16) 1 false false = some (.integer m, u)) (ends : matchEnd u = true)
    (h1 : n ∉ wide) (h2 : m ∈ pairs) : «do_trim_trailing_l/1» bytes = .ok (.integer (-2)) := by
  rw [«do_trim_trailing_l/1».eq_def]
  simp only [wide, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at h2
  rcases h2 with rfl | rfl <;>
    simp only [all, first, both, ends, extract_some, Term.integer.injEq, h1, imp_self, Except.pure_eq_ok]

/-- The function counts whitespace at the end of three bytes. -/
theorem long (a b c : UInt8) : ∃ count : Nat, count ≤ 3 ∧
    «do_trim_trailing_l/1» (text [a, b, c]) = .ok (.integer (-count)) ∧
    Only codes ([a, b, c].drop (3 - count)) ∧ (count = 0 → ∀ code ∈ codes, ¬ code <:+ [a, b, c]) := by
  have all := read_code [a, b, c] [] 24 rfl
  have both := read_code [b, c] [] 16 rfl
  have one (byte : UInt8) (rest : List UInt8) := read_code [byte] rest 8 rfl
  have first := one a [b, c]
  have second := one b [c]
  have third := one c []
  simp only [List.append_nil, List.cons_append, List.nil_append] at all both first second third
  by_cases h1 : value [a, b, c] ∈ wide
  · exact ⟨3, by omega, long_wide all ended h1, .code (of_wide h1), by simp⟩
  by_cases h2 : value [b, c] ∈ pairs
  · exact ⟨2, by omega, long_pairs all first both ended h1 h2, .code (of_pairs h2), by simp⟩
  have same {a b : UInt8} (equal : value [a] = value [b]) : a = b := by
    simp only [value, List.foldl_cons, List.foldl_nil] at equal
    exact UInt8.toNat_inj.mp (by omega)
  by_cases h3 : value [c] ∈ narrow
  · have narrow := long_narrow all first both second third ended h1 h2 h3
    have code := of_narrow h3
    by_cases equal : value [b] = value [c]
    · by_cases again : value [a] = value [c]
      · refine ⟨3, by omega, by simpa [equal, again] using narrow, ?_, by simp⟩
        cases same equal
        cases same again
        exact ⟨[[a], [a], [a]], by simpa using code, rfl⟩
      · refine ⟨2, by omega, by simpa [equal, again] using narrow, ?_, by simp⟩
        cases same equal
        exact ⟨[[b], [b]], by simpa using code, rfl⟩
    · exact ⟨1, by omega, by simpa [equal] using narrow, .code code, by simp⟩
  · refine ⟨0, by omega, long_none all first both second third h1 h2 h3, .nil, fun _ code member ends => ?_⟩
    rcases known_code code member with ⟨size, known⟩ | ⟨size, known⟩ | ⟨size, known⟩ <;>
      rw [List.suffix_iff_eq_drop, size] at ends <;> subst ends
    · exact h1 known
    · exact h2 known
    · exact h3 known

/-- `inner` is the text without the whitespace at its end. -/
def Ends (bytes inner : List UInt8) : Prop :=
  ∃ last, Only codes last ∧ bytes = inner ++ last ∧ ∀ code ∈ codes, ¬ code <:+ inner

theorem short_two {bytes u v w : Term} {m x y : Int}
    (first : matchInteger bytes (.integer 8) 1 false false = some (.integer x, v))
    (both : matchInteger bytes (.integer 16) 1 false false = some (.integer m, u))
    (second : matchInteger v (.integer 8) 1 false false = some (.integer y, u))
    (ends : matchEnd u = true) (more : matchEnd v = false)
    (built : integerSegment (.integer x) (.integer 8) 1 false = .ok w) :
    «do_trim_trailing_s/1» bytes = if m ∈ pairs then .ok (text []) else
      if y ∈ narrow then «do_trim_trailing_s/1» w else .ok bytes := by
  conv => lhs; rw [«do_trim_trailing_s/1».eq_def]
  by_cases h1 : m ∈ pairs
  · simp only [ite_eq_left h1]
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl <;> simp only [both, ends, extract_some, Except.pure_eq_ok]
  simp only [ite_eq_right h1]
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
  by_cases one : x ∈ narrow <;> by_cases h2 : y ∈ narrow <;> simp only [h2, reduceIte] <;>
    simp only [narrow, List.mem_cons, List.not_mem_nil, or_false, not_or] at one h2
  · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases one with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [both, first, second, ends, more, built, extract_some, Term.integer.injEq, h1, imp_self,
        Except.ok_bind]
  · rcases one with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [both, first, second, more, extract_some, Term.integer.injEq, h1, h2, imp_self, Except.pure_eq_ok]
  · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [both, first, second, ends, built, extract_some, Term.integer.injEq, h1, one, imp_self,
        Except.ok_bind]
  · simp only [both, first, second, extract_some, Term.integer.injEq, h1, h2, one, imp_self, Except.pure_eq_ok]

theorem of_suffix {code bytes : List UInt8} (ends : code <:+ bytes) (size : code.length = bytes.length) :
    code = bytes := ends.eq_of_length size

theorem short (bytes : List UInt8) (few : bytes.length < 3) :
    ∃ inner, Ends bytes inner ∧ «do_trim_trailing_s/1» (text bytes) = .ok (text inner) := by
  have empty : Ends [] [] := ⟨[], .nil, rfl, fun code member ends =>
    (separable code member).1 (List.suffix_nil.mp ends)⟩
  have single (a : UInt8) : ∃ inner, Ends [a] inner ∧ «do_trim_trailing_s/1» (text [a]) = .ok (text inner) := by
    refine ⟨_, ?_, short_one a⟩
    by_cases known : value [a] ∈ narrow
    · simp only [ite_eq_left known]
      exact ⟨[a], .code (of_narrow known), rfl, empty.choose_spec.2.2⟩
    · simp only [ite_eq_right known]
      refine ⟨[], .nil, rfl, fun code member ends => known ?_⟩
      have size := ends.length_le
      rcases known_code code member with ⟨size, known⟩ | ⟨size, known⟩ | ⟨size, known⟩
      · simp_all
      · simp_all
      · exact of_suffix ends size ▸ known
  rcases bytes with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact ⟨[], empty, short_empty⟩
  · exact single a
  · have same : value [b] = b.toNat := by simp [value]
    have returned := short_two (read_byte a [b]) (read_code [a, b] [] 16 rfl) (read_byte b []) ended (not_ended b [])
      (integerSegment_byte a)
    rw [← same] at returned
    by_cases h1 : value [a, b] ∈ pairs
    · rw [ite_eq_left h1] at returned
      exact ⟨[], ⟨[a, b], .code (of_pairs h1), rfl, empty.choose_spec.2.2⟩, returned⟩
    rw [ite_eq_right h1] at returned
    by_cases h2 : value [b] ∈ narrow
    · rw [ite_eq_left h2] at returned
      obtain ⟨inner, ⟨last, only, whole, bare⟩, again⟩ := single a
      refine ⟨inner, ⟨last ++ [b], only.append (.code (of_narrow h2)), ?_, bare⟩, returned.trans again⟩
      rw [← List.append_assoc, ← whole]
      rfl
    · rw [ite_eq_right h2] at returned
      refine ⟨[a, b], ⟨[], .nil, rfl, fun code member ends => ?_⟩, returned⟩
      have long := ends.length_le
      rcases known_code code member with ⟨size, known⟩ | ⟨size, known⟩ | ⟨size, known⟩
      · simp_all
      · exact h1 (of_suffix ends size ▸ known)
      · rw [List.suffix_iff_eq_drop, size] at ends
        subst ends
        exact h2 known
  · simp at few
    omega

theorem part (bytes : List UInt8) {first last : Int} {size stop : Nat} (order : size ≤ stop)
    (cut : stop ≤ bytes.length)
    (bounds : (0 ≤ last ∧ first = size ∧ first + last = stop) ∨
      (last < 0 ∧ first = stop ∧ first + last = size)) :
    Erlang.erlang.«binary_part/3» (text bytes) (.integer first) (.integer last) =
      .ok (text ((bytes.take stop).drop size)) := by
  have whole : (ByteArray.mk bytes.toArray).size = bytes.length := by simp [ByteArray.size]
  have cutting : (ByteArray.mk bytes.toArray).extract size stop = ⟨((bytes.take stop).drop size).toArray⟩ := by
    ext1
    simp [ByteArray.data_extract, List.drop_take]
  rcases bounds with ⟨sign, rfl, rest⟩ | ⟨sign, rfl, rest⟩
  · simp only [Erlang.erlang.«binary_part/3», show ¬ last < 0 by omega, reduceIte, rest, whole]
    simp [order, cut, cutting]
  · simp only [Erlang.erlang.«binary_part/3», sign, reduceIte, rest, whole]
    simp [order, cut, cutting]

theorem trailing (bytes : List UInt8) : ∃ inner, Ends bytes inner ∧
    «trim_trailing/2» (text bytes) (.integer bytes.length) = .ok (text inner) := by
  rw [«trim_trailing/2».eq_def]
  by_cases few : bytes.length < 3
  · obtain ⟨inner, ends, returned⟩ := short bytes few
    have test : (bytes.length : Int) < 3 := by omega
    exact ⟨inner, ends, by simp [test, returned]⟩
  have test : ¬ (bytes.length : Int) < 3 := by omega
  obtain ⟨a, b, c, last⟩ : ∃ a b c, bytes.drop (bytes.length - 3) = [a, b, c] := by
    have size : (bytes.drop (bytes.length - 3)).length = 3 := by simp; omega
    match bytes.drop (bytes.length - 3), size with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  obtain ⟨count, small, counted, only, none⟩ := long a b c
  have trail : Erlang.erlang.«binary_part/3» (text bytes) (.integer bytes.length) (.integer (-3)) =
      .ok (text [a, b, c]) := by
    rw [part bytes (size := bytes.length - 3) (stop := bytes.length) (by omega) (by omega) (by omega)]
    simp [last]
  by_cases zero : count = 0
  · subst zero
    refine ⟨bytes, ⟨[], .nil, by simp, fun code member ends => none rfl code member ?_⟩, ?_⟩
    · refine List.suffix_of_suffix_length_le ends (last ▸ List.drop_suffix _ _) ?_
      rcases known_code code member with ⟨size, -⟩ | ⟨size, -⟩ | ⟨size, -⟩ <;> simp [size]
    · simp [test, trail, counted]
  have shorter := part bytes (first := 0) (last := bytes.length + -count) (size := 0) (stop := bytes.length - count)
    (by omega) (by omega) (by omega)
  obtain ⟨inner, ⟨more, rest, whole, bare⟩, returned⟩ := trailing (bytes.take (bytes.length - count))
  have size : ((bytes.take (bytes.length - count)).length : Int) = bytes.length + -count := by simp; omega
  rw [size] at returned
  rw [List.drop_zero] at shorter
  refine ⟨inner, ⟨more ++ bytes.drop (bytes.length - count), rest.append ?_, ?_, bare⟩, ?_⟩
  · rw [← last, List.drop_drop, show bytes.length - 3 + (3 - count) = bytes.length - count by omega] at only
    exact only
  · rw [← List.append_assoc, ← whole, List.take_append_drop]
  · simp [test, trail, counted, zero, shorter, returned]
termination_by bytes.length
decreasing_by simp; omega

/-- `String.trim/1` removes the whitespace at the ends, and it returns a text for each binary. -/
theorem trims (bytes : List UInt8) :
    ∃ inner, Whitespace.Trims bytes inner ∧ Elixir.String.«trim/1» (text bytes) = .ok (text inner) := by
  obtain ⟨first, middle, one, rfl, bare, returned⟩ := leading bytes
  obtain ⟨inner, ⟨last, two, rfl, ends⟩, again⟩ := trailing middle
  refine ⟨inner, ⟨first, last, one, two, by simp, fun code member begins => bare code member ?_, ?_⟩, ?_⟩
  · exact begins.trans (List.prefix_append _ _)
  · intro _ member begins
    obtain ⟨code, listed, rfl⟩ := List.mem_map.mp member
    exact ends code listed (List.reverse_prefix.mp begins)
  · simp only [Elixir.String.«trim/1», Elixir.String.«trim_leading/1», «trim_leading/1»,
      Elixir.String.«trim_trailing/1»,
      «trim_trailing/1», returned, Except.ok_bind, Erlang.erlang.«byte_size/1»]
    exact again

end Trims

end
