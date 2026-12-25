module

public import Graphemes.First

@[expose] public section

namespace Graphemes

open Lynx Lynx.Term.Bitstring Erlang.unicode_util

theorem gc_nil : «gc/1» (B []) = .ok .nil := by
  rw [«gc/1».eq_def]
  simp [end_B]

theorem gc_none {y : List UInt8} (some_y : y ≠ []) (h : matchUtf8 (B y) = none) :
    «gc/1» (B y) = .ok (.tuple #[.atom "error", B y]) := by
  have : (y.length == 0) = false := by simpa using some_y
  rw [«gc/1».eq_def]
  simp [end_B, h, cp_none some_y h, this]

/-- The first code point of the text is less than 256. -/
def Low (r : List UInt8) : Prop := ∃ d r', matchUtf8 (B r) = some (.integer d, B r') ∧ d < 256

theorem gc_some {y r : List UInt8} {c : Int} (h : matchUtf8 (B y) = some (.integer c, B r)) :
    (¬ (Low r ∧ c < 256 ∧ c ≠ 13) ∧ «gc/1» (B y) = «gc_1/2» (B r) (.integer c)) ∨
    ((Low r ∧ c < 256 ∧ c ≠ 13) ∧ «gc/1» (B y) = .ok (.cons (.integer c) (B r))) := by
  have : (y.length == 0) = false := by
    cases y with
    | nil => rw [decode_nil] at h; contradiction
    | cons => rfl
  rw [«gc/1».eq_def]
  simp [end_B, h, this, tail_B]
  by_cases small : c < 256
  · by_cases cr : c = 13
    · subst cr; exact .inl ⟨by simp, rfl⟩
    · cases next : matchUtf8 (B r) with
      | none => left; simp [Low, next, small, cr, Erlang.erlang.«and/2», Except.tryWith]
      | some p =>
        obtain ⟨d, r'⟩ := p
        obtain ⟨d, rfl, -⟩ := decode_value next
        obtain ⟨_, _, r', _, rfl, -⟩ := head_split next
        by_cases also : d < 256
        · right
          exact ⟨⟨⟨d, r', next, also⟩, small, cr⟩,
            by simp [small, cr, also, tail_B, Erlang.erlang.«and/2», Except.tryWith]⟩
        · left
          refine ⟨?_, by simp [small, cr, also, tail_B, Erlang.erlang.«and/2», Except.tryWith]⟩
          rintro ⟨d', r', h, low⟩
          rw [next] at h; cases h; contradiction
  · have cr : c ≠ 13 := by omega
    left; simp [small, cr, Erlang.erlang.«and/2»]

/-- The function `gc/1` cuts one grapheme from the text `y`, and it leaves the text `t`. -/
def Cut (y t : List UInt8) : Prop :=
  (∃ g r, «gc/1» (B y) = .ok (.cons g r) ∧ Rest r t) ∨ ∃ b, y = b :: t ∧ matchUtf8 (B y) = none

theorem Cut.unique {y t u : List UInt8} (a : Cut y t) (b : Cut y u) : t = u := by
  have mixed {t u : List UInt8} {g r : Term} {b : UInt8} (h : «gc/1» (B y) = .ok (.cons g r))
    (eq : y = b :: t)
      (none : matchUtf8 (B y) = none) : t = u := by
    subst eq; rw [gc_none (by simp) none] at h; cases h
  rcases a with ⟨g, r, a, rest⟩ | ⟨b', eq, a⟩ <;> rcases b with ⟨g', r', b, rest'⟩ | ⟨b'', eq', b⟩
  · rw [a] at b; cases b; exact rest.unique rest'
  · exact (mixed a eq' b).symm
  · exact mixed b eq a
  · rw [eq] at eq'; cases eq'; rfl

theorem Stops.cut {y t v : List UInt8} {x : Result} (h : Stops x t) (eq : «gc/1» (B y) = x) (cut : Cut y v) :
    v = t := by
  rcases h with ⟨e, rfl⟩ | ⟨g, r, rfl, rest⟩
  · rcases cut with ⟨g, r, h, -⟩ | ⟨b, rfl, h⟩
    · rw [eq] at h; cases h
    · rw [gc_none (by simp) h] at eq; cases eq
  · exact cut.unique (.inl ⟨g, r, eq, rest⟩)

theorem Near.cut {y v : List UInt8} {x : Result} (h : Near x) (eq : «gc/1» (B y) = x) (cut : Cut y v) :
    v = E ∨ v = [] :=
  h.imp (·.cut eq cut) (·.cut eq cut)

theorem SameNext.low {t t' : List UInt8} (h : SameNext t t') : Low t ↔ Low t' := by
  rcases h with ⟨c, r, r', h, h'⟩ | ⟨-, -, h, h'⟩ <;> simp [Low, h, h']

theorem low_E : ¬ Low E := by
  rintro ⟨d, r, h, low⟩
  rw [decode_E] at h; cases h; omega

theorem Whole.low {h : List UInt8} (whole : Whole h) (some_h : h ≠ []) (t t' : List UInt8) :
    Low (h ++ t) ↔ Low (h ++ t') := by
  rcases whole with rfl | ⟨c, q, h', rfl, any⟩
  · contradiction
  · simp [Low, List.append_assoc, any]

/-- A cut removes the same grapheme after a change to the text that follows the grapheme. -/
theorem Cut.local {y t : List UInt8} (cut : Cut y t) :
    ∃ h, y = h ++ t ∧ h ≠ [] ∧ (Whole h ∨ matchUtf8 (B y) = none) ∧
      (∀ p u v, t = p ++ u → p ≠ [] → SameNext t (p ++ E) → Cut (h ++ (p ++ E)) v → v = p ++ E) ∧
      ∀ v, Cut (h ++ E) v → v = E ∨ v = [] := by
  cases found : matchUtf8 (B y) with
  | none =>
    by_cases empty : y = []
    · subst empty
      rcases cut with ⟨g, r, h, -⟩ | ⟨b, h, -⟩
      · rw [gc_nil] at h; cases h
      · cases h
    rcases cut with ⟨g, r, h, -⟩ | ⟨b, rfl, -⟩
    · rw [gc_none empty found] at h; cases h
    have bad {p u v : List UInt8} (eq : t = p ++ u) (cut : Cut ([b] ++ (p ++ E)) v) : v = p ++ E := by
      subst eq
      have := decode_none (p := b :: p) (u := u) (by simp) found
      exact cut.unique (.inr ⟨b, rfl, this⟩)
    exact ⟨[b], rfl, by simp, .inr rfl, fun p u v eq _ _ cut => bad eq cut,
      fun v cut => .inl (bad (p := []) rfl cut)⟩
  | some m =>
    obtain ⟨c, r⟩ := m
    obtain ⟨c, rfl, low, high⟩ := decode_value found
    obtain ⟨b, h, r, rfl, rfl, -⟩ := head_split found
    have any := decode_local (h := b :: h) found
    have whole (h' : List UInt8) : Whole (b :: h ++ h') := .inr ⟨_, _, h', rfl, any⟩
    have loc := Act.local (a := fun y => «gc_1/2» y (.integer c))
      (first_act (prepend_local (r.length + 1)) c low high)
    have last {v : List UInt8} (cut : Cut (b :: h ++ E) v) : v = E ∨ v = [] := by
      rcases gc_some (any E) with ⟨-, first⟩ | ⟨⟨no, -⟩, -⟩
      · exact (loc.2.1 (Nat.succ_pos _)).cut first cut
      · exact absurd no low_E
    rcases gc_some found with ⟨not, first⟩ | ⟨cond, first⟩
    · rcases loc.2.2 r (Nat.lt_succ_self _) with ⟨e, raises⟩ | ⟨h', t', rfl, whole', stops, same, near⟩
      · cases Stops.cut (t := b :: t) (.inl ⟨e, raises⟩) first cut
      cases stops.cut first cut
      refine ⟨b :: h ++ h', by simp, by simp, .inl (whole h'), fun p u v split some_p next cut => ?_,
        fun v cut => ?_⟩
      · rw [List.append_assoc] at cut
        rcases gc_some (any (h' ++ (p ++ E))) with ⟨-, first⟩ | ⟨⟨yes, rest⟩, -⟩
        · exact (same _ next).cut first cut
        · refine absurd ⟨?_, rest⟩ not
          by_cases empty : h' = []
          · subst empty; exact next.low.mpr yes
          · exact (whole'.low empty _ _).mpr yes
      · rw [List.append_assoc] at cut
        by_cases empty : h' = []
        · subst empty; exact last cut
        rcases gc_some (any (h' ++ E)) with ⟨-, first⟩ | ⟨⟨yes, rest⟩, -⟩
        · exact near.cut first cut
        · exact absurd ⟨(whole'.low empty _ _).mpr yes, rest⟩ not
    · cases Stops.cut (.inr ⟨_, _, rfl, .bytes r⟩) first cut
      refine ⟨b :: h, rfl, by simp, .inl (by simpa using whole []), fun p u v split some_p next cut => ?_,
        fun v => last⟩
      rcases gc_some (any (p ++ E)) with ⟨no, -⟩ | ⟨-, first⟩
      · exact absurd ⟨next.low.mp cond.1, cond.2⟩ no
      · exact Stops.cut (.inr ⟨_, _, rfl, .bytes _⟩) first cut

/-- The text has `n` graphemes. -/
inductive Count : List UInt8 → Nat → Prop
  | nil : Count [] 0
  | cut {y t : List UInt8} {n : Nat} : Cut y t → Count t n → Count y (n + 1)

/-- At most `n` cuts change the text `y` into the text `u`. -/
inductive Chain : Nat → List UInt8 → List UInt8 → Prop
  | here {n : Nat} {u : List UInt8} : Chain n u u
  | cut {n : Nat} {y t u : List UInt8} : Cut y t → Chain n t u → Chain (n + 1) y u

theorem Chain.suffix {n : Nat} {y u : List UInt8} (chain : Chain n y u) : ∃ p, y = p ++ u := by
  induction chain with
  | here => exact ⟨[], rfl⟩
  | cut cut _ ih =>
    obtain ⟨p, rfl⟩ := ih
    obtain ⟨h, eq, -⟩ := cut.local
    exact ⟨h ++ p, by simpa using eq⟩

theorem Cut.not_nil {t : List UInt8} (cut : Cut [] t) : False := by
  obtain ⟨h, eq, some_h, -⟩ := cut.local
  simp_all

theorem Count.zero {n : Nat} (count : Count [] n) : n = 0 := by
  cases count with
  | nil => rfl
  | cut cut _ => exact cut.not_nil.elim

theorem Cut.last {v : List UInt8} (cut : Cut E v) : v = [] := by
  have loc := Act.local (a := fun y => «gc_1/2» y (.integer 8230))
    (first_act (prepend_local 0) 8230 (by decide) (by decide))
  rcases gc_some decode_E with ⟨-, first⟩ | ⟨⟨⟨d, r, h, -⟩, -⟩, -⟩
  · exact loc.1.cut first cut
  · rw [decode_nil] at h; cases h

theorem Chain.same_next {n : Nat} {q u : List UInt8} (chain : Chain n (q ++ u) u) (some_q : q ≠ []) :
    SameNext (q ++ u) (q ++ E) := by
  generalize eq : q ++ u = y at chain
  cases chain with
  | here => simp_all
  | cut cut rest =>
    obtain ⟨q', rfl⟩ := rest.suffix
    obtain ⟨h, rfl, some_h, start, -⟩ := cut.local
    rw [← List.append_assoc] at eq
    cases List.append_cancel_right eq
    rcases start with (rfl | ⟨c, a, h', rfl, any⟩) | none
    · contradiction
    · simp only [List.append_assoc]
      exact .inl ⟨c, _, _, any _, any _⟩
    · rw [← List.append_assoc] at none ⊢
      exact .inr ⟨by simp [some_h], by simp [some_h], none, decode_none (by simp [some_h]) none⟩

theorem Chain.count {n : Nat} {y u : List UInt8} (chain : Chain n y u) :
    ∀ {p : List UInt8} {m : Nat}, y = p ++ u → Count (p ++ E) m → m ≤ n + 1 := by
  induction chain with
  | here =>
    intro p m eq count
    obtain rfl : p = [] := by simpa using eq
    generalize eq : [] ++ E = e at count
    cases count with
    | nil => cases eq
    | cut cut rest =>
      cases eq; cases cut.last; have := rest.zero; omega
  | cut cut chain ih =>
    intro p m eq count
    obtain ⟨q, rfl⟩ := chain.suffix
    obtain ⟨h, eq', some_h, -, same, near⟩ := cut.local
    rw [eq', ← List.append_assoc] at eq
    cases List.append_cancel_right eq
    rw [List.append_assoc] at count
    generalize eq : h ++ (q ++ E) = z at count
    cases count with
    | nil => simp_all
    | cut again rest =>
      subst eq
      by_cases empty : q = []
      · subst empty
        rcases near _ again with rfl | rfl
        · have := ih (p := []) (m := _) (by simp) rest
          omega
        · have := rest.zero; omega
      · cases same _ _ _ rfl empty (chain.same_next empty) again
        have := ih rfl rest
        omega

end Graphemes
