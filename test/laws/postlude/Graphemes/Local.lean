module

public import Graphemes.Decode
public import Erlang.unicode_util

@[expose] public section

namespace Graphemes

open Lynx Lynx.Term.Bitstring Erlang.unicode_util

abbrev Result := Except Lynx.Exception Term

/-- The text that a grapheme function leaves. -/
inductive Rest : Term → List UInt8 → Prop
  | bytes (t : List UInt8) : Rest (B t) t
  | nil : Rest .nil []
  | bad (t : List UInt8) : t ≠ [] → matchUtf8 (B t) = none → Rest (.cons (B t) .nil) t

theorem Rest.unique {r : Term} {t u : List UInt8} (a : Rest r t) (b : Rest r u) : t = u := by
  cases a <;> cases b <;> simp_all [B]

/-- The function raises, or it returns a grapheme and leaves the text `t`. -/
def Stops (x : Result) (t : List UInt8) : Prop :=
  (∃ e, x = .error e) ∨ ∃ g r, x = .ok (.cons g r) ∧ Rest r t

/-- The function leaves the omission or no text. -/
def Near (x : Result) : Prop := Stops x E ∨ Stops x []

/-- Two texts start with the same code point, or with bytes that are not valid. -/
def SameNext (t t' : List UInt8) : Prop :=
  (∃ c r r', matchUtf8 (B t) = some (c, B r) ∧ matchUtf8 (B t') = some (c, B r')) ∨
    (t ≠ [] ∧ t' ≠ [] ∧ matchUtf8 (B t) = none ∧ matchUtf8 (B t') = none)

/-- The bytes are empty, or they start with a complete code point. -/
def Whole (h : List UInt8) : Prop :=
  h = [] ∨ ∃ c q h', h = q ++ h' ∧ ∀ x, matchUtf8 (B (q ++ x)) = some (c, B x)

/-- The end of the grapheme does not depend on the text after the next code point. -/
def Local (n : Nat) (k : Term → Result) : Prop :=
  Stops (k (B [])) [] ∧ (0 < n → Near (k (B E))) ∧
    ∀ y : List UInt8, y.length < n → (∃ e, k (B y) = .error e) ∨
      ∃ h t, y = h ++ t ∧ Whole h ∧ Stops (k (B y)) t ∧
        (∀ t', SameNext t t' → Stops (k (B (h ++ t'))) t') ∧ Near (k (B (h ++ E)))

/-- After the function reads a code point, it continues, it returns a grapheme, or it raises. -/
def Act (n : Nat) (d : List UInt8 → Term → Result) : Prop :=
  (∃ k, Local n k ∧ ∀ r y, d r y = k (B r)) ∨ (∃ g, ∀ r y, d r y = .ok (.cons g y)) ∨
    ∀ r y, ∃ e, d r y = .error e

theorem Local.read {n : Nat} {k : Term → Result} (d : Int → List UInt8 → Term → Result)
    (acts : ∀ c, 0 ≤ c → c ≤ 1114111 → Act n (d c))
    (some_ : ∀ y c r, matchUtf8 (B y) = some (.integer c, B r) → k (B y) = d c r (B y))
    (nil : Stops (k (B [])) [])
    (none_ : ∀ y, y ≠ [] → matchUtf8 (B y) = none → Stops (k (B y)) y) : Local (n + 1) k := by
  have near : Near (k (B E)) := by
    rw [some_ _ _ _ decode_E]
    rcases acts 8230 (by decide) (by decide) with ⟨k', loc, h⟩ | ⟨g, h⟩ | h
    · rw [h]; exact .inr loc.1
    · rw [h]; exact .inl (.inr ⟨g, _, rfl, .bytes _⟩)
    · exact .inl (.inl (h _ _))
  refine ⟨nil, fun _ => near, fun y short => ?_⟩
  cases found : matchUtf8 (B y) with
  | none =>
    cases y with
    | nil =>
      refine .inr ⟨[], [], rfl, .inl rfl, nil, fun t' same => ?_, near⟩
      rcases same with ⟨c, r, r', h, -⟩ | ⟨h, -⟩
      · rw [found] at h; contradiction
      · contradiction
    | cons b bs =>
      refine .inr ⟨[], _, rfl, .inl rfl, none_ _ (by simp) found, fun t' same => ?_, near⟩
      rcases same with ⟨c, r, r', h, -⟩ | ⟨-, some_t, -, h⟩
      · rw [found] at h; contradiction
      · exact none_ _ some_t h
  | some p =>
    obtain ⟨c, r'⟩ := p
    obtain ⟨v, rfl, low, high⟩ := decode_value found
    obtain ⟨b, h, u, rfl, rfl, -⟩ := head_split found
    have any := decode_local (h := b :: h) found
    rw [some_ _ _ _ found]
    rcases acts v low high with ⟨k', loc, same⟩ | ⟨g', same⟩ | same
    · rw [same]
      refine (loc.2.2 u (by simp at short; omega)).imp id fun ⟨h', t, eq, _, stops, cut, tail⟩ => ?_
      subst eq
      refine ⟨b :: h ++ h', t, by simp, .inr ⟨_, _, _, rfl, any⟩, stops, fun t' next => ?_, ?_⟩
      · rw [List.append_assoc, some_ _ _ _ (any _), same]; exact cut _ next
      · rw [List.append_assoc, some_ _ _ _ (any _), same]; exact tail
    · rw [same]
      refine .inr ⟨[], _, rfl, .inl rfl, .inr ⟨_, _, rfl, .bytes _⟩, fun t' next => ?_, near⟩
      rcases next with ⟨c, r, r', h, h'⟩ | ⟨-, -, h, -⟩
      · cases found.symm.trans h
        rw [List.nil_append, some_ _ _ _ h', same]
        exact .inr ⟨_, _, rfl, .bytes _⟩
      · cases found.symm.trans h
    · exact .inl (same u (B (b :: h ++ u)))

/-! The reader of code points -/

theorem size_B (y : List UInt8) : bitSize ⟨y.toArray⟩ 0 = y.length * 8 := by
  have := congrArg List.length (show bits y = _ from rfl)
  rw [bits_length] at this
  have h := bitstring_sizeOf ⟨y.toArray⟩ 0 (valid_aligned _)
  rw [show Term.bitstring ⟨y.toArray⟩ 0 (valid_aligned _) = B y from rfl, B_bits, ofBits_sizeOf,
    bits_length] at h
  omega

theorem tail_B (y : List UInt8) : matchTail (B y) (.atom "all") 8 = Bool.true := by
  simp [matchTail, size_B]

theorem end_B (y : List UInt8) : matchEnd (B y) = (y.length == 0) := by
  simp [matchEnd, size_B]; cases y <;> simp

theorem cp_some {y r : List UInt8} {c : Term} (h : matchUtf8 (B y) = some (c, B r)) :
    «cp/1» (B y) = .ok (.cons c (B r)) := by
  rw [«cp/1».eq_def]; simp [h, tail_B]

theorem cp_nil : «cp/1» (B []) = .ok .nil := by
  rw [«cp/1».eq_def]; simp only [decode_nil, end_B]; rfl

theorem cp_none {y : List UInt8} (some_y : y ≠ []) (h : matchUtf8 (B y) = none) :
    «cp/1» (B y) = .ok (.tuple #[.atom "error", B y]) := by
  have : (y.length == 0) = false := by simpa using some_y
  rw [«cp/1».eq_def]; simp [h, end_B, tail_B, this]

/-- The function reads a code point, and then it calls `k`. -/
def reads (k : Term → Term → Result) (y : Term) : Result := «cp/1» y >>= fun p => k p y

theorem Local.step {n : Nat} {k : Term → Term → Result}
    (acts : ∀ c : Int, 0 ≤ c → c ≤ 1114111 → Act n fun r y => k (.cons (.integer c) (B r)) y)
    (nil : ∀ y, Stops (k .nil (B y)) y)
    (bad : ∀ y, y ≠ [] → matchUtf8 (B y) = none → Stops (k (.tuple #[.atom "error", B y]) (B y)) y) :
    Local (n + 1) (reads k) := by
  apply Local.read (fun c r y => k (.cons (.integer c) (B r)) y) acts
  · intro y c r h; simp [reads, cp_some h]
  · simpa [reads, cp_nil] using nil []
  · intro y some_y h; simpa [reads, cp_none some_y h] using bad y some_y h

theorem Local.zero {k : Term → Term → Result} (nil : ∀ y, Stops (k .nil (B y)) y) : Local 0 (reads k) :=
  ⟨by simpa [reads, cp_nil] using nil [], fun h => absurd h (Nat.lt_irrefl _),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem reverse_total (acc : Term) :
    (∃ g, Erlang.lists.«reverse/1» acc = .ok g) ∨ ∃ e, Erlang.lists.«reverse/1» acc = .error e := by
  cases Erlang.lists.«reverse/1» acc with
  | ok g => exact .inl ⟨g, rfl⟩
  | error e => exact .inr ⟨e, rfl⟩

theorem add_acc_act (acc : Term) :
    (∃ g, ∀ y, «add_acc/2» acc y = .ok (.cons g y)) ∨ ∃ e, ∀ y, «add_acc/2» acc y = .error e := by
  unfold «add_acc/2»
  split
  · exact .inl ⟨_, fun _ => rfl⟩
  · rcases reverse_total acc with ⟨g, h⟩ | ⟨e, h⟩ <;> simp only [h]
    · exact .inl ⟨g, fun _ => rfl⟩
    · exact .inr ⟨e, fun _ => rfl⟩

theorem add_acc_stops (acc : Term) (y : List UInt8) : Stops («add_acc/2» acc (B y)) y := by
  rcases add_acc_act acc with ⟨g, h⟩ | ⟨e, h⟩ <;> rw [h]
  · exact .inr ⟨_, _, rfl, .bytes _⟩
  · exact .inl ⟨_, rfl⟩

theorem add_acc_Act (n : Nat) (acc : Term) : Act n fun _ y => «add_acc/2» acc y := by
  rcases add_acc_act acc with ⟨g, h⟩ | ⟨e, h⟩ <;> simp only [h]
  · exact .inr (.inl ⟨g, fun _ _ => rfl⟩)
  · exact .inr (.inr fun _ _ => ⟨e, rfl⟩)

theorem Act.go {n : Nat} {k : Term → Result} (h : Local n k) : Act n fun r _ => k (B r) :=
  .inl ⟨k, h, fun _ _ => rfl⟩

theorem Act.raise (n : Nat) (e : Lynx.Exception) : Act n fun _ _ => .error e :=
  .inr (.inr fun _ _ => ⟨e, rfl⟩)

theorem extend2_local (n : Nat) : ∀ acc, Local n (reads fun p y => «gc_extend2/3» p y acc) := by
  have nil acc y : Stops («gc_extend2/3» .nil (B y) acc) y := by
    rw [«gc_extend2/3».eq_def]
    rcases reverse_total acc with ⟨g, h⟩ | ⟨e, h⟩ <;> simp [h]
    · exact .inr ⟨_, _, rfl, .bytes _⟩
    · exact .inl ⟨_, rfl⟩
  induction n with
  | zero => exact fun acc => Local.zero (nil acc)
  | succ n ih =>
    intro acc
    refine Local.step (fun c _ _ => ?_) (nil acc) (fun y some_y bad => ?_)
    · simp only [«gc_extend2/3».eq_def (.cons _ _)]
      cases extend : «is_extend/1» (.integer c) with
      | error e => exact .raise n e
      | ok v =>
        simp only [Lynx.Except.ok_bind]
        split
        · rcases reverse_total acc with ⟨g, h⟩ | ⟨e, h⟩ <;> simp only [h, Lynx.Except.ok_bind]
          · exact .inr (.inl ⟨g, fun _ _ => rfl⟩)
          · exact .raise n e
        · exact .go (ih _)
    · rw [«gc_extend2/3».eq_def]
      rcases reverse_total acc with ⟨g, h⟩ | ⟨e, h⟩ <;> simp [h]
      · exact .inr ⟨_, _, rfl, .bad _ some_y bad⟩
      · exact .inl ⟨_, rfl⟩

structure Step (n : Nat) (k : Term → Term → Result) : Prop where
  acts : ∀ c : Int, 0 ≤ c → c ≤ 1114111 → Act n fun r y => k (.cons (.integer c) (B r)) y
  nil : ∀ y, Stops (k .nil (B y)) y
  bad : ∀ y, y ≠ [] → matchUtf8 (B y) = none → Stops (k (.tuple #[.atom "error", B y]) (B y)) y

theorem Step.run {n : Nat} {k : Term → Term → Result} (s : Step n k) : Local (n + 1) (reads k) :=
  Local.step s.acts s.nil s.bad

theorem extend2_step (n : Nat) (acc : Term) : Step n fun p y => «gc_extend2/3» p y acc := by
  refine ⟨fun c _ _ => ?_, fun y => ?_, fun y some_y bad => ?_⟩
  · simp only [«gc_extend2/3».eq_def (.cons _ _)]
    cases extend : «is_extend/1» (.integer c) with
    | error e => exact .raise n e
    | ok v =>
      simp only [Lynx.Except.ok_bind]
      split
      · rcases reverse_total acc with ⟨g, h⟩ | ⟨e, h⟩ <;> simp only [h, Lynx.Except.ok_bind]
        · exact .inr (.inl ⟨g, fun _ _ => rfl⟩)
        · exact .raise n e
      · exact .go (extend2_local n _)
  · rw [«gc_extend2/3».eq_def]
    rcases reverse_total acc with ⟨g, h⟩ | ⟨e, h⟩ <;> simp [h]
    · exact .inr ⟨_, _, rfl, .bytes _⟩
    · exact .inl ⟨_, rfl⟩
  · rw [«gc_extend2/3».eq_def]
    rcases reverse_total acc with ⟨g, h⟩ | ⟨e, h⟩ <;> simp [h]
    · exact .inr ⟨_, _, rfl, .bad _ some_y bad⟩
    · exact .inl ⟨_, rfl⟩

theorem extend_step (n : Nat) (first : Term) : Step n fun p y => «gc_extend/3» p y first := by
  refine ⟨fun c _ _ => ?_, fun y => ?_, fun y some_y bad => ?_⟩
  · simp only [«gc_extend/3»]
    cases extend : «is_extend/1» (.integer c) with
    | error e => exact .raise n e
    | ok v =>
      simp only [Lynx.Except.ok_bind]
      split
      · exact .inr (.inl ⟨_, fun _ _ => rfl⟩)
      · exact .go (extend2_local n _)
  · exact .inr ⟨_, _, rfl, .bytes _⟩
  · exact .inr ⟨_, _, rfl, .bytes _⟩

/-- The code that each Hangul function runs last. -/
theorem hangul_end (n : Nat) (acc : Term) : Step n fun p y =>
    match acc with
    | .cons c .nil => «gc_extend/3» p y c
    | _ => «gc_extend2/3» p y acc := by
  split
  · exact extend_step n _
  · exact extend2_step n _

theorem guard_range {c lo hi : Int} {a : Unit → Result} {b : Unit → Result} :
    Lynx.Except.guard (Erlang.erlang.«is_integer/3» (.integer c) (.integer lo) (.integer hi)) a b =
      if lo ≤ c ∧ c ≤ hi then a () else b () := by
  unfold Erlang.erlang.«is_integer/3»
  by_cases h : lo ≤ c ∧ c ≤ hi <;> simp [h, Lynx.Term.true, Lynx.Term.false]

theorem pict_local (n : Nat) : ∀ acc, Local n (reads fun p y => «gc_ext_pict/3» p y acc) ∧
    Local n (reads fun p y => «gc_ext_pict_zwj/3» p y acc) := by
  have pict_nil acc (y : Term) : «gc_ext_pict/3» .nil y acc = «add_acc/2» acc y :=
    by rw [«gc_ext_pict/3».eq_def]
  have zwj_nil acc (y : Term) : «gc_ext_pict_zwj/3» .nil y acc = «add_acc/2» acc y :=
    by rw [«gc_ext_pict_zwj/3».eq_def]
  induction n with
  | zero =>
    exact fun acc => ⟨Local.zero fun y => by rw [pict_nil]; exact add_acc_stops acc y,
      Local.zero fun y => by rw [zwj_nil]; exact add_acc_stops acc y⟩
  | succ n ih =>
    have pict acc : Local n fun y => «gc_ext_pict/2» y acc := by
      rw [show (fun y => «gc_ext_pict/2» y acc) = _ from funext fun y => «gc_ext_pict/2».eq_def y acc]
      exact (ih acc).1
    refine fun acc => ⟨Step.run ⟨fun c _ _ => ?_, fun y => ?_, fun y some_y no => ?_⟩,
      Step.run ⟨fun c _ _ => ?_, fun y => ?_, fun y some_y no => ?_⟩⟩
    · simp only [«gc_ext_pict/3».eq_def (.cons _ _)]
      cases «is_extend/1» (.integer c) with
      | error e => exact .raise n e
      | ok v =>
        simp only [Lynx.Except.ok_bind]
        split
        · exact .go (ih _).2
        · cases «is_spacing_mark/1» (.integer c) with
          | error e => exact .raise n e
          | ok mark =>
            simp only [Lynx.Except.ok_bind]
            split
            · exact .go (extend2_local n _)
            · exact .go (pict _)
            · exact .raise n _
        · exact add_acc_Act n acc
        · exact .raise n _
    · rw [pict_nil]; exact add_acc_stops acc y
    · rw [«gc_ext_pict/3».eq_def]; exact add_acc_stops acc y
    · simp only [«gc_ext_pict_zwj/3».eq_def (.cons _ _)]
      cases «is_ext_pict/1» (.integer c) with
      | error e => exact .raise n e
      | ok v =>
        simp only [Lynx.Except.ok_bind]
        split
        · exact .go (pict _)
        · cases «is_extend/1» (.integer c) with
          | error e => exact .raise n e
          | ok extend =>
            simp only [Lynx.Except.ok_bind]
            split
            · exact add_acc_Act n acc
            · exact .go (extend2_local n _)
        · exact .raise n _
    · rw [zwj_nil]; exact add_acc_stops acc y
    · rw [«gc_ext_pict_zwj/3».eq_def]; exact add_acc_stops acc y

theorem ext_pict_local (n : Nat) (acc : Term) : Local n fun y => «gc_ext_pict/2» y acc := by
  rw [show (fun y => «gc_ext_pict/2» y acc) = _ from funext fun y => «gc_ext_pict/2».eq_def y acc]
  exact (pict_local n acc).1

theorem indic_local (n : Nat) : ∀ linker acc, Local n (reads fun p y => «gc_indic/4» p y linker acc) := by
  have nil linker acc (y : Term) : «gc_indic/4» .nil y linker acc = «add_acc/2» acc y :=
    by rw [«gc_indic/4».eq_def]
  induction n with
  | zero => exact fun linker acc => Local.zero fun y => by rw [nil]; exact add_acc_stops acc y
  | succ n ih =>
    refine fun linker acc => Step.run ⟨fun c _ _ => ?_, fun y => ?_, fun y some_y no => ?_⟩
    · simp only [«gc_indic/4».eq_def (.cons _ _)]
      cases «is_indic_linker/1» (.integer c) with
      | error e => exact .raise n e
      | ok v =>
        simp only [Lynx.Except.ok_bind]
        split
        · exact .go (ih _ _)
        · cases «is_extend/1» (.integer c) with
          | error e => exact .raise n e
          | ok w =>
            simp only [Lynx.Except.ok_bind]
            by_cases extend : w = .atom "false"
            · subst extend
              simp only [Lynx.Except.guard_eq]
              cases test : Erlang.erlang.«=:=/2» linker (.atom "true") with
              | error e => simp [Erlang.erlang.«=:=/2»] at test
              | ok x =>
                by_cases linked : x = .atom "true"
                · subst linked
                  simp only [Lynx.Except.tryWith]
                  cases «is_indic_consonant/1» (.integer c) with
                  | error e => exact .raise n e
                  | ok v =>
                    simp only [Lynx.Except.ok_bind]
                    split
                    · exact .go (ih _ _)
                    · exact add_acc_Act n acc
                    · exact .raise n _
                · simp only [Lynx.Except.tryWith]
                  exact add_acc_Act n acc
            · simp
              split
              · exact add_acc_Act n acc
              · exact .go (ih _ _)
              · generalize (if c = 8204 then Except.ok (Term.atom "true") else «is_spacing_mark/1» (.integer c)) = mark
                cases mark with
                | error e => exact .raise n e
                | ok mark =>
                  simp only [Lynx.Except.ok_bind]
                  split
                  · exact .go (ih _ _)
                  · exact .go (extend2_local n _)
                  · exact .raise n _
              · exact .raise n _
        · exact .raise n _
    · rw [nil]; exact add_acc_stops acc y
    · rw [«gc_indic/4».eq_def]; exact add_acc_stops acc y

theorem regional_local (n : Nat) (first : Term) : Local n fun y => «gc_regional/2» y first := by
  cases n with
  | zero => 
    refine ⟨?_, fun h => absurd h (Nat.lt_irrefl _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    show Stops («gc_regional/2» (B []) first) []
    rw [«gc_regional/2».eq_def, cp_nil]
    exact .inr ⟨_, _, rfl, .bytes _⟩
  | succ n =>
  rw [show (fun y => «gc_regional/2» y first) = _ from funext fun y => «gc_regional/2».eq_def y first]
  change Local (n + 1) (reads fun p y => _)
  refine Step.run ⟨fun c low high => ?_, fun y => (extend_step n first).nil y,
    fun y some_y no => (extend_step n first).bad y some_y no⟩
  simp only [guard_range]
  by_cases h : 127462 ≤ c ∧ c ≤ 127487
  · simp only [h, and_self, ↓reduceIte]
    exact .go (extend2_local n _)
  · simp only [h, ↓reduceIte]
    exact (extend_step n first).acts c low high

theorem hangul_T (n : Nat) : ∀ acc, Local n fun y => «gc_h_T/2» y acc := by
  induction n with
  | zero =>
    refine fun acc => ⟨?_, fun h => absurd h (Nat.lt_irrefl _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    show Stops («gc_h_T/2» (B []) acc) []
    rw [«gc_h_T/2».eq_def, cp_nil]
    exact (hangul_end 0 acc).nil []
  | succ n ih =>
    intro acc
    rw [show (fun y => «gc_h_T/2» y acc) = _ from funext fun y => «gc_h_T/2».eq_def y acc]
    change Local (n + 1) (reads fun p y => _)
    refine Step.run ⟨fun c low high => ?_, fun y => (hangul_end n acc).nil y,
      fun y some_y no => (hangul_end n acc).bad y some_y no⟩
    simp only [guard_range]
    by_cases h : 4520 ≤ c ∧ c ≤ 4607
    · simp only [h, and_self, ↓reduceIte]; exact .go (ih _)
    by_cases h' : 55243 ≤ c ∧ c ≤ 55291
    · simp only [h, h', and_self, ↓reduceIte]; exact .go (ih _)
    · simp only [h, h', ↓reduceIte]
      exact (hangul_end n acc).acts c low high

theorem hangul_V (n : Nat) : ∀ acc, Local n fun y => «gc_h_V/2» y acc := by
  induction n with
  | zero =>
    refine fun acc => ⟨?_, fun h => absurd h (Nat.lt_irrefl _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    show Stops («gc_h_V/2» (B []) acc) []
    rw [«gc_h_V/2».eq_def, cp_nil]
    exact (hangul_end 0 acc).nil []
  | succ n ih =>
    intro acc
    rw [show (fun y => «gc_h_V/2» y acc) = _ from funext fun y => «gc_h_V/2».eq_def y acc]
    change Local (n + 1) (reads fun p y => _)
    refine Step.run ⟨fun c low high => ?_, fun y => (hangul_end n acc).nil y,
      fun y some_y no => (hangul_end n acc).bad y some_y no⟩
    by_cases one : c = 93539
    · subst one; exact .go (ih _)
    simp only [Term.cons.injEq, Term.integer.injEq, one, false_and, imp_self, implies_true, guard_range]
    by_cases h : 4448 ≤ c ∧ c ≤ 4519
    · simp only [h, and_self, ↓reduceIte]; exact .go (ih _)
    by_cases h2 : 55216 ≤ c ∧ c ≤ 55238
    · simp only [h, h2, and_self, ↓reduceIte]; exact .go (ih _)
    by_cases h3 : 93543 ≤ c ∧ c ≤ 93546
    · simp only [h, h2, h3, and_self, ↓reduceIte]; exact .go (ih _)
    by_cases h4 : 4520 ≤ c ∧ c ≤ 4607
    · simp only [h, h2, h3, h4, and_self, ↓reduceIte]; exact .go (hangul_T n _)
    by_cases h5 : 55243 ≤ c ∧ c ≤ 55291
    · simp only [h, h2, h3, h4, h5, and_self, ↓reduceIte]; exact .go (hangul_T n _)
    simp only [h, h2, h3, h4, h5, ↓reduceIte]
    exact (hangul_end n acc).acts c low high

end Graphemes
