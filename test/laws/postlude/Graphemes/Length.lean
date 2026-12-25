module

public import Graphemes.Cut
public import Graphemes.Skip

@[expose] public section

namespace Graphemes

open Lynx Lynx.Term.Bitstring Erlang.unicode_util Elixir.String

theorem decode_ascii (b : UInt8) (t : List UInt8) (small : b.toNat < 128) :
    matchUtf8 (B (b :: t)) = some (.integer b.toNat, B t) := by
  have split := (matchInteger_prefix ((bits (b :: t)).take 8) ((bits (b :: t)).drop 8)).symm
  have eight : 8 ≤ (bits (b :: t)).length := by rw [bits_length]; simp; omega
  rw [List.take_append_drop, ← B_bits, List.length_take, Nat.min_eq_left eight] at split
  have both := split.trans (take_byte b t)
  simp only [Option.some.injEq, Prod.mk.injEq, Term.integer.injEq] at both
  have first : byteAt (bits (b :: t)) 0 = b.toNat := by
    simp only [byteAt, Nat.zero_mul, List.drop_zero]; omega
  have top : b.toNat ≤ 1114111 := by omega
  rw [B_bits, utf8_code, first]
  simp [countOf, small, code, first, eight, both.2]
  omega

theorem plain_cut {b c : UInt8} {t : List UInt8} (hb : Plain b.toNat) (hc : Plain c.toNat) :
    Cut (b :: c :: t) (c :: t) := by
  have low : Low (c :: t) := ⟨c.toNat, t, decode_ascii c t hc.1, by have := hc.1; omega⟩
  rcases gc_some (decode_ascii b (c :: t) hb.1) with ⟨no, -⟩ | ⟨-, first⟩
  · refine absurd ⟨low, ?_, ?_⟩ no
    · have := hb.1; omega
    · have := hb.2; omega
  · exact .inl ⟨_, _, first, .bytes _⟩

theorem plain_run : ∀ (k : Nat) (y : List UInt8), k + 1 ≤ y.length → (∀ b ∈ y.take (k + 1), Plain b.toNat) →
    (∀ m, Count (y.drop k) m → Count y (m + k)) ∧ ∀ n u, Chain n (y.drop k) u → Chain (n + k) y u
  | 0, y, _, _ => ⟨fun _ h => h, fun _ _ h => h⟩
  | k + 1, b :: c :: t, fits, plain => by
    have cut : Cut (b :: c :: t) (c :: t) := plain_cut (plain b (by simp)) (plain c (by simp))
    obtain ⟨count, chain⟩ := plain_run k (c :: t) (by simpa using fits)
      fun x m => plain x (by rw [List.take_succ_cons]; exact .tail _ m)
    exact ⟨fun m h => .cut cut (count m h), fun n u h => .cut cut (chain n u h)⟩
  | k + 1, [_], fits, _ => by simp at fits
  | k + 1, [], fits, _ => by simp at fits

theorem part_drop (y : List UInt8) (k : Nat) (fits : k ≤ y.length) :
    Erlang.erlang.«binary_part/3» (B y) (.integer k)
      (.integer ((y.length : Int) - k)) = .ok (B (y.drop k)) := by
  have positive : ¬ (y.length : Int) - k < 0 := by omega
  have stop : ((k : Int) + ((y.length : Int) - k)).toNat = y.length := by omega
  have inside : (k : Int) ≤ k + ((y.length : Int) - k) ∧ (k : Int) + ((y.length : Int) - k) ≤ y.length :=
    by omega
  simp only [Erlang.erlang.«binary_part/3», positive, ↓reduceIte, ByteArray.size, List.size_toArray, inside,
    stop,
    and_self, Int.natCast_nonneg, Int.toNat_natCast]
  have : (⟨y.toArray⟩ : ByteArray).extract k y.length = ⟨(y.drop k).toArray⟩ := by
    ext1; simp [ByteArray.data_extract, List.extract_toArray, List.take_of_length_le]
  simp only [this]

theorem part_take (y : List UInt8) (k : Nat) (fits : k ≤ y.length) :
    Erlang.erlang.«binary_part/3» (B y) (.integer 0) (.integer k) = .ok (B (y.take k)) := by
  have positive : ¬ (k : Int) < 0 := by omega
  have : (⟨y.toArray⟩ : ByteArray).extract 0 k = ⟨(y.take k).toArray⟩ := by
    ext1; simp [ByteArray.data_extract, List.extract_toArray]
  simp [Erlang.erlang.«binary_part/3», positive, ByteArray.size, fits, this]

theorem gc_bad {t : List UInt8} (some_t : t ≠ []) (h : matchUtf8 (B t) = none) :
    «gc/1» (.cons (B t) .nil) = .ok (.tuple #[.atom "error", B t]) := by
  have no lo hi : Erlang.erlang.«is_integer/3» (B t) (.integer lo) (.integer hi) = .ok (.atom "false") := rfl
  have read : «cp/1» (.cons (B t) .nil) = «cp/1» (B t) := by
    rw [«cp/1».eq_def]; simp [no]
  rw [«gc/1».eq_def]
  simp [no, read, cp_none some_t h, matchEnd, matchUtf8]

theorem no_byte_nil : matchInteger .nil (.integer 8) 1 Bool.false Bool.false = none := rfl
theorem no_byte_cons (g r : Term) : matchInteger (.cons g r) (.integer 8) 1 Bool.false Bool.false = none :=
    rfl
theorem gc_empty : «gc/1» .nil = .ok .nil := by rw [«gc/1».eq_def]; rfl

theorem not_plain {b : UInt8} {t : List UInt8} (none : matchUtf8 (B (b :: t)) = none) : ¬ b.toNat < 128 :=
  fun small => by rw [decode_ascii b t small] at none; cases none

theorem length_rest {r : Term} {t : List UInt8} (rest : Rest r t) (a : Term) :
    «length/2» r a = «length/2» (B t) a := by
  cases rest with
  | bytes => rfl
  | nil =>
    rw [«length/2».eq_def .nil, «length/2».eq_def (B [])]
    simp [gc_nil, matchInteger_byte_nil, no_byte_nil, gc_empty]
  | bad _ some_t none =>
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil some_t
    have big := not_plain none
    rw [«length/2».eq_def (.cons _ _), «length/2».eq_def (B (b :: bs))]
    simp only [gc_bad some_t none, gc_none some_t none, take_byte, no_byte_cons]
    rcases bs with _ | ⟨c, bs⟩
    · simp [matchInteger_byte_nil]
    · simp [take_byte, tail_B, ascii_eq, big, Except.andAlso]

/-- The function `gc/1` raises, or it leaves a text that is shorter. -/
theorem gc_stops {y r : List UInt8} {c : Int} (found : matchUtf8 (B y) = some (.integer c, B r)) :
    (∃ e, «gc/1» (B y) = .error e) ∨ ∃ g rest t, «gc/1» (B y) = .ok (.cons g rest) ∧ Rest rest t ∧
      t.length < y.length := by
  have : ∃ t, Stops («gc/1» (B y)) t := by
    obtain ⟨v, eq, low, high⟩ := decode_value found
    cases eq
    rcases gc_some found with ⟨-, first⟩ | ⟨-, first⟩
    · have loc := Act.local (a := fun y => «gc_1/2» y (.integer c))
        (first_act (prepend_local (r.length + 1)) c low high)
      rcases loc.2.2 r (Nat.lt_succ_self _) with ⟨e, h⟩ | ⟨_, t, -, -, stops, -⟩
      · exact ⟨[], .inl ⟨e, first.trans h⟩⟩
      · exact ⟨t, first ▸ stops⟩
    · exact ⟨r, .inr ⟨_, _, first, .bytes _⟩⟩
  obtain ⟨t, h | ⟨g, rest, first, shape⟩⟩ := this
  · exact .inl h
  · obtain ⟨h, rfl, some_h, -⟩ := Cut.local (t := t) (.inl ⟨g, rest, first, shape⟩)
    exact .inr ⟨g, rest, t, first, shape, by simp [List.length_pos_iff, some_h]⟩

theorem plain_guard (b c : UInt8) :
    (Except.andAlso (Erlang.erlang.«=</2» (.integer b.toNat) (.integer 127))
      (Except.andAlso (Erlang.erlang.«/=/2» (.integer b.toNat) (.integer 13))
        (Except.andAlso (Erlang.erlang.«=</2» (.integer c.toNat) (.integer 127))
          (Erlang.erlang.«/=/2» (.integer c.toNat) (.integer 13))))) =
      .ok (.atom (if Plain b.toNat ∧ Plain c.toNat then "true" else "false")) := by
  by_cases b1 : b.toNat < 128 <;> by_cases b2 : b.toNat = 13 <;>
    by_cases c1 : c.toNat < 128 <;> by_cases c2 : c.toNat = 13 <;>
    simp [Plain, ascii_eq, return_eq, b1, b2, c1, c2, Except.andAlso]

/-- Each byte that the fast path skips is one grapheme. -/
theorem skip_run {b c : UInt8} {t : List UInt8} (hb : Plain b.toNat) (hc : Plain c.toNat) :
    ∃ k, «skip_length/2» (B t) (.integer 1) = .ok (.integer (k + 1 : Nat)) ∧ k + 1 < (b :: c :: t).length ∧
      ∀ j ≤ k + 1, (∀ m, Count ((b :: c :: t).drop j) m → Count (b :: c :: t) (m + j)) ∧
        ∀ n u, Chain n ((b :: c :: t).drop j) u → Chain (n + j) (b :: c :: t) u := by
  obtain ⟨k, run, fits, plain⟩ := skip_plain t 1
  refine ⟨k, by rw [Nat.add_comm]; exact run, by simp; omega,
    fun j le => plain_run j _ (by simp; omega) fun x m => ?_⟩
  rcases j with _ | j
  · simp at m; subst m; exact hb
  · simp only [List.take_succ_cons, List.mem_cons] at m
    rcases m with rfl | rfl | m
    · exact hb
    · exact hc
    · exact plain x (List.take_subset_take_left _ (by omega) m)

/-- The function cuts one grapheme from the text, and then it calls `k`. -/
def cutThen (y : Term) (done : Term) (k : Term → Result) : Result := do
  let result ← «gc/1» y
  match result with
  | .cons _ rest => k rest
  | .nil => .ok done
  | other =>
    let missing : Unit → Result := fun _ => .error (.error (.tuple #[.atom "case_clause", other]))
    match other with
    | .tuple ⟨[.atom "error", bits]⟩ =>
      extract (matchInteger bits (.integer 8) 1 Bool.false Bool.false)
        (fun _ rest => match matchTail rest (.atom "all") 1 with
          | Bool.true => k rest
          | _ => missing ()) missing
    | _ => missing ()

theorem tail_bits (y : List UInt8) : matchTail (B y) (.atom "all") 1 = Bool.true := by
  simp [matchTail, size_B, Nat.mod_one]

theorem cutThen_ok {y : List UInt8} {done v : Term} {k : Term → Result}
    (made : cutThen (B y) done k = .ok v) :
    (y = [] ∧ v = done) ∨ ∃ r t, Cut y t ∧ t.length < y.length ∧ Rest r t ∧ k r = .ok v := by
  unfold cutThen at made
  cases found : matchUtf8 (B y) with
  | none =>
    rcases y with _ | ⟨b, t⟩
    · rw [gc_nil] at made; cases made; exact .inl ⟨rfl, rfl⟩
    · rw [gc_none (by simp) found] at made
      simp only [Except.ok_bind, take_byte, extract_some, tail_bits] at made
      exact .inr ⟨_, t, .inr ⟨b, rfl, found⟩, by simp, .bytes t, made⟩
  | some p =>
    obtain ⟨c, r⟩ := p
    obtain ⟨c, rfl, -⟩ := decode_value found
    obtain ⟨_, _, r, _, rfl, -⟩ := head_split found
    rcases gc_stops found with ⟨e, h⟩ | ⟨g, r, t, h, rest, short⟩
    · rw [h] at made; cases made
    · rw [h] at made
      exact .inr ⟨r, t, .inl ⟨g, r, h, rest⟩, short, rest, made⟩

/-- The function `length/2` counts the graphemes. -/
theorem length_count (y : List UInt8) (a : Nat) (v : Term) (made : «length/2» (B y) (.integer a) = .ok v) :
    ∃ m, v = .integer (a + m : Nat) ∧ Count y m := by
  generalize size : y.length = n
  induction n using Nat.strongRecOn generalizing y a with
  | _ n ih =>
  have slow (made : cutThen (B y) (.integer a) (fun r => «length/2» r (.integer (a + 1 : Nat))) = .ok v) :
      ∃ m, v = .integer (a + m : Nat) ∧ Count y m := by
    rcases cutThen_ok made with ⟨rfl, rfl⟩ | ⟨r, t, cut, short, rest, made⟩
    · exact ⟨0, rfl, .nil⟩
    · obtain ⟨m, rfl, count⟩ := ih _ (by omega) t _ ((length_rest rest _).symm.trans made) rfl
      exact ⟨m + 1, by congr 2; omega, .cut cut count⟩
  rw [«length/2».eq_def] at made
  rcases y with _ | ⟨b, _ | ⟨c, t⟩⟩
  · simp only [matchInteger_byte_nil] at made
    exact slow made
  · simp only [take_byte] at made
    exact slow made
  · simp only [take_byte, extract_some, tail_B, plain_guard] at made
    by_cases plain : Plain b.toNat ∧ Plain c.toNat
    · obtain ⟨k, run, fits, count⟩ := skip_run (t := t) plain.1 plain.2
      have size : Erlang.erlang.«byte_size/1» (B (b :: c :: t)) = .ok (.integer (b :: c :: t).length) := rfl
      have part := part_drop (b :: c :: t) (k + 1) (by omega)
      simp only [plain, and_self, ↓reduceIte, Except.guard, Except.tryWith, run, Except.ok_bind, size,
        Erlang.erlang.«-/2», part, Erlang.erlang.«+/2»] at made
      obtain ⟨m, rfl, counts⟩ := ih _ (by simp only [List.length_drop]; omega) ((b :: c :: t).drop (k + 1))
        (a + (k + 1)) made rfl
      exact ⟨m + (k + 1), by congr 2; omega, (count (k + 1) (Nat.le_refl _)).1 m counts⟩
    · simp only [plain, ↓reduceIte] at made
      exact slow made

theorem remaining_zero (y : List UInt8) : «byte_size_remaining_at/2» (B y)
    (.integer 0) = .ok (.integer y.length) := by
  rw [«byte_size_remaining_at/2».eq_def]
  simp only
  rw [«byte_size_unicode/1».eq_def]
  rfl

theorem greater (n : Nat) : Erlang.erlang.«>/2» (.integer (n + 1 : Nat)) (.integer 0) = .ok (.atom "true") := by
  have : (0 : Int) < (n + 1 : Nat) := by omega
  simp

theorem less_one (n : Nat) : Erlang.erlang.«-/2» (.integer (n + 1 : Nat)) (.integer 1) = .ok (.integer n) := by
  simp

/-- The function `byte_size_remaining_at/2` after it cuts one grapheme. -/
def remainingRest (n : Nat) : Term → Result
  | .nil => .ok (.integer 0)
  | r => «byte_size_remaining_at/2» r (.integer n)

/-- The function `byte_size_remaining_at/2` without its fast path. -/
def slowRemaining (y : Term) (n : Nat) : Result := do
  let result ← «gc/1» y
  match result with
  | .cons _ .nil => .ok (.integer 0)
  | .cons _ rest => do
    let next ← Erlang.erlang.«-/2» (.integer (n + 1 : Nat)) (.integer 1)
    «byte_size_remaining_at/2» rest next
  | .nil => .ok (.integer 0)
  | other =>
    let missing : Unit → Result := fun _ => .error (.error (.tuple #[.atom "case_clause", other]))
    match other with
    | .tuple ⟨[.atom "error", bits]⟩ =>
      extract (matchInteger bits (.integer 8) 1 Bool.false Bool.false)
        (fun _ rest => match matchTail rest (.atom "all") 1 with
          | Bool.true => do
            let next ← Erlang.erlang.«-/2» (.integer (n + 1 : Nat)) (.integer 1)
            «byte_size_remaining_at/2» rest next
          | _ => missing ()) missing
    | _ => missing ()

theorem slow_remaining (y : List UInt8) (n : Nat) {v : Term} (made : slowRemaining (B y) n = .ok v) :
    cutThen (B y) (.integer 0) (remainingRest n) = .ok v := by
  unfold slowRemaining at made
  unfold cutThen
  cases found : matchUtf8 (B y) with
  | none =>
    rcases y with _ | ⟨b, t⟩
    · rw [gc_nil] at made ⊢; exact made
    · rw [gc_none (by simp) found] at made ⊢
      simp only [Except.ok_bind, take_byte, extract_some, tail_bits, less_one] at made ⊢
      exact made
  | some p =>
    obtain ⟨c, r⟩ := p
    obtain ⟨c, rfl, -⟩ := decode_value found
    obtain ⟨_, _, r, _, rfl, -⟩ := head_split found
    rcases gc_stops found with ⟨e, h⟩ | ⟨g, r, t, h, rest, short⟩
    · rw [h] at made; cases made
    · rw [h] at made ⊢
      cases rest <;> simp only [Except.ok_bind, less_one] at made ⊢ <;> exact made

theorem remaining_slow (y : Term) (n : Nat)
    (no : matchInteger y (.integer 8) 1 Bool.false Bool.false = none ∨ ∃ b bs, y = B (b :: bs) ∧
      (bs = [] ∨ ∃ c t, bs = c :: t ∧ ¬ (Plain b.toNat ∧ Plain c.toNat))) :
    «byte_size_remaining_at/2» y (.integer (n + 1 : Nat)) = slowRemaining y n := by
  rw [«byte_size_remaining_at/2».eq_def]
  have some_n : ((n + 1 : Nat) : Int) ≠ 0 := by omega
  rcases no with no | ⟨b, bs, rfl, rfl | ⟨c, t, rfl, not⟩⟩
  · simp only [no, extract_none, greater, Except.guard, Except.tryWith]
    rfl
  · simp only [take_byte, extract_some, matchInteger_byte_nil, extract_none, greater, Except.guard,
      Except.tryWith]
    rfl
  · simp only [take_byte, extract_some, tail_B, greater, Except.andAlso, Except.ok_bind]
    have guard := plain_guard b c
    simp only [Except.andAlso, not, ↓reduceIte] at guard
    simp only [guard, Except.guard, Except.tryWith]
    rfl

theorem remaining_rest {r : Term} {t : List UInt8} (rest : Rest r t) (n : Nat) {v : Term}
    (made : remainingRest n r = .ok v) : «byte_size_remaining_at/2» (B t) (.integer n) = .ok v ∨
      (t = [] ∧ v = .integer 0) := by
  cases rest with
  | bytes => exact .inl made
  | nil => cases made; exact .inr ⟨rfl, rfl⟩
  | bad _ some_t none =>
    left
    rcases n with _ | n
    · rw [show ((0 : Nat) : Int) = 0 from rfl, remaining_zero]
      rw [← made]
      show _ = «byte_size_remaining_at/2» (.cons (B t) .nil) (.integer 0)
      rw [«byte_size_remaining_at/2».eq_def]
      simp only
      rw [«byte_size_unicode/1».eq_def]
      simp only
      rw [«byte_size_unicode/1».eq_def]
      rfl
    · obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil some_t
      have big := not_plain none
      have slow : «byte_size_remaining_at/2» (.cons (B (b :: bs)) .nil) (.integer (n + 1 : Nat)) = .ok v :=
        made
      rw [remaining_slow _ _ (.inl rfl)] at slow
      rw [remaining_slow _ _ (.inr ⟨b, bs, rfl, ?_⟩), ← slow, slowRemaining, slowRemaining,
        gc_bad some_t none,
        gc_none some_t none]
      rcases bs with _ | ⟨c, t⟩
      · exact .inl rfl
      · exact .inr ⟨c, t, rfl, fun plain => big plain.1.1⟩

/-- The function `byte_size_remaining_at/2` cuts at most `n` graphemes. -/
theorem remaining_chain (y : List UInt8) (n : Nat) (v : Term)
    (made : «byte_size_remaining_at/2» (B y) (.integer n) = .ok v) :
    ∃ u, v = .integer (u.length : Nat) ∧ Chain n y u := by
  generalize size : y.length = l
  induction l using Nat.strongRecOn generalizing y n with
  | _ l ih =>
  rcases n with _ | n
  · rw [show ((0 : Nat) : Int) = 0 from rfl, remaining_zero] at made
    cases made; exact ⟨y, rfl, .here⟩
  have slow (made : slowRemaining (B y) n = .ok v) : ∃ u, v = .integer (u.length : Nat) ∧
    Chain (n + 1) y u := by
    rcases cutThen_ok (slow_remaining y n made) with ⟨rfl, rfl⟩ | ⟨r, t, cut, short, rest, made⟩
    · exact ⟨[], rfl, .here⟩
    · rcases remaining_rest rest n made with made | ⟨rfl, rfl⟩
      · obtain ⟨u, eq, chain⟩ := ih _ (by omega) t n made rfl
        exact ⟨u, eq, .cut cut chain⟩
      · exact ⟨[], rfl, .cut cut .here⟩
  rcases y with _ | ⟨b, _ | ⟨c, t⟩⟩
  · exact slow (by rwa [remaining_slow _ _ (.inl matchInteger_byte_nil)] at made)
  · exact slow (by rwa [remaining_slow _ _ (.inr ⟨b, [], rfl, .inl rfl⟩)] at made)
  · by_cases plain : Plain b.toNat ∧ Plain c.toNat
    · obtain ⟨k, run, fits, count⟩ := skip_run (t := t) plain.1 plain.2
      have size : Erlang.erlang.«byte_size/1» (B (b :: c :: t)) = .ok (.integer (b :: c :: t).length) := rfl
      obtain ⟨j, least, le, small, some_j⟩ : ∃ j : Nat, Erlang.erlang.«min/2» (.integer (k + 1 : Nat))
        (.integer (n + 1 : Nat)) = .ok (.integer j) ∧
          j ≤ k + 1 ∧ j ≤ n + 1 ∧ 0 < j :=
        ⟨min (k + 1) (n + 1), by rw [Erlang.erlang.«min/2_integers»]; congr 2; omega, by omega, by omega,
          by omega⟩
      have left : ((n + 1 : Nat) : Int) - j = (n + 1 - j : Nat) := by omega
      have guard := plain_guard b c
      simp only [Except.andAlso, plain, and_self, ↓reduceIte] at guard
      rw [«byte_size_remaining_at/2».eq_def] at made
      have some_n : ((n + 1 : Nat) : Int) ≠ 0 := by omega
      simp only [take_byte, extract_some, tail_B, greater, Except.andAlso, Except.ok_bind] at made
      simp only [guard, Except.guard, Except.tryWith, run, Except.ok_bind, least, size, Erlang.erlang.«-/2»,
        part_drop (b :: c :: t) j (by omega), left] at made
      obtain ⟨u, eq, chain⟩ := ih _ (by simp only [List.length_drop]; omega) ((b :: c :: t).drop j)
        (n + 1 - j) made rfl
      have := (count j le).2 _ _ chain
      rw [Nat.sub_add_cancel small] at this
      exact ⟨u, eq, this⟩
    · exact slow (by rwa [remaining_slow _ _ (.inr ⟨b, _, rfl, .inr ⟨c, t, rfl, plain⟩⟩)] at made)

end Graphemes
