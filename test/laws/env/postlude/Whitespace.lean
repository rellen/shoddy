module

public section

/-- No code is the start of another code, and no end of a code starts another code. A list with this property
separates each text in only one manner. -/
@[expose] def Separable (codes : List (List UInt8)) : Prop :=
  ∀ code ∈ codes, code ≠ [] ∧ ∀ other ∈ codes, (code.isPrefixOf other → code = other) ∧
    ∀ cut ∈ List.range code.length, cut = 0 ∨
      ((code.drop cut).isPrefixOf other = false ∧ other.isPrefixOf (code.drop cut) = false)

instance (codes : List (List UInt8)) : Decidable (Separable codes) := by
  unfold Separable; infer_instance

namespace Whitespace

/-- The UTF-8 bytes of each character that `String.trim/1` removes. -/
@[expose] def codes : List (List UInt8) :=
  [[0xE3, 0x80, 0x80], [0xE2, 0x81, 0x9F], [0xE2, 0x80, 0xAF], [0xE2, 0x80, 0xA9], [0xE2, 0x80, 0xA8],
    [0xE2, 0x80, 0x80], [0xE2, 0x80, 0x81], [0xE2, 0x80, 0x82], [0xE2, 0x80, 0x83], [0xE2, 0x80, 0x84],
    [0xE2, 0x80, 0x85], [0xE2, 0x80, 0x86], [0xE2, 0x80, 0x87], [0xE2, 0x80, 0x88], [0xE2, 0x80, 0x89],
    [0xE2, 0x80, 0x8A], [0xE1, 0x9A, 0x80], [0xC2, 0xA0], [0xC2, 0x85], [32], [9], [10], [11], [12], [13]]

/-- The text contains only codes of the list. -/
@[expose] def Only (codes : List (List UInt8)) (text : List UInt8) : Prop :=
  ∃ parts : List (List UInt8), (∀ part ∈ parts, part ∈ codes) ∧ text = parts.flatten

/-- No code of the list is at the start of the text. -/
@[expose] def Bare (codes : List (List UInt8)) (text : List UInt8) : Prop := ∀ code ∈ codes, ¬ code <+: text

theorem separable : Separable codes := by decide +kernel

theorem separable_reversed : Separable (codes.map List.reverse) := by decide +kernel

variable {codes : List (List UInt8)}

theorem Only.nil : Only codes [] := ⟨[], by simp, rfl⟩

theorem Only.append {first second : List UInt8} (one : Only codes first) (two : Only codes second) :
    Only codes (first ++ second) := by
  obtain ⟨parts, all, rfl⟩ := one
  obtain ⟨others, each, rfl⟩ := two
  exact ⟨parts ++ others, by simpa [or_imp, forall_and] using ⟨all, each⟩, by simp⟩

theorem Only.code {code : List UInt8} (member : code ∈ codes) : Only codes code := ⟨[code], by simpa, by simp⟩

theorem Only.reverse {text : List UInt8} (only : Only codes text) :
    Only (codes.map List.reverse) text.reverse := by
  obtain ⟨parts, all, rfl⟩ := only
  refine ⟨(parts.map List.reverse).reverse, ?_, by simp [List.reverse_flatten]⟩
  intro part member
  simp only [List.mem_reverse, List.mem_map] at member ⊢
  obtain ⟨other, member, rfl⟩ := member
  exact ⟨other, all other member, rfl⟩

/-- Two codes at the start of one text are the same code. -/
theorem same_code (separable : Separable codes) {first second text : List UInt8} (one : first ∈ codes)
    (two : second ∈ codes) (left : first <+: text) (right : second <+: text) : first = second := by
  rcases List.prefix_or_prefix_of_prefix left right with shorter | shorter
  · exact ((separable first one).2 second two).1 (List.isPrefixOf_iff_prefix.mpr shorter)
  · exact (((separable second two).2 first one).1 (List.isPrefixOf_iff_prefix.mpr shorter)).symm

/-- Codes after a text do not make a new code at the start of the text. -/
theorem Bare.append (separable : Separable codes) {text more : List UInt8} (filled : text ≠ [])
    (bare : Bare codes text) (only : Only codes more) : Bare codes (text ++ more) := by
  obtain ⟨parts, all, rfl⟩ := only
  intro code member start
  by_cases fits : code.length ≤ text.length
  · exact bare code member (List.prefix_of_prefix_length_le start (List.prefix_append _ _) fits)
  obtain ⟨rest, rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append text _) start (by omega)
  rw [List.prefix_append_right_inj] at start
  have some_rest : rest ≠ [] := by rintro rfl; simp at fits
  have positive : text.length ≠ 0 := by simpa using filled
  cases parts with
  | nil => exact some_rest (List.prefix_nil.mp start)
  | cons part parts =>
    have apart := ((separable _ member).2 part (all part (by simp))).2 text.length (by
      have := List.length_pos_iff.mpr some_rest
      simp; omega)
    simp only [positive, false_or, List.drop_left, Bool.eq_false_iff, ne_eq, List.isPrefixOf_iff_prefix] at apart
    rcases List.prefix_or_prefix_of_prefix start (by simp : part <+: (part :: parts).flatten) with one | one
    · exact apart.1 one
    · exact apart.2 one

/-- The text after the codes is the same for each separation. -/
theorem same_rest (separable : Separable codes) {first second x y : List UInt8} (one : Only codes first)
    (two : Only codes second) (left : Bare codes x) (right : Bare codes y) (same : first ++ x = second ++ y) :
    x = y := by
  obtain ⟨parts, all, rfl⟩ := one
  obtain ⟨others, each, rfl⟩ := two
  induction parts generalizing others with
  | nil =>
    cases others with
    | nil => simpa using same
    | cons other others =>
      refine absurd ?_ (left other (each other (by simp)))
      simp only [List.flatten_nil, List.nil_append] at same
      simp [same]
  | cons part parts ih =>
    cases others with
    | nil =>
      refine absurd ?_ (right part (all part (by simp)))
      simp only [List.flatten_nil, List.nil_append] at same
      simp [← same]
    | cons other others =>
      have equal := same_code separable (all part (by simp)) (each other (by simp))
        (text := (part :: parts).flatten ++ x) (by simp) (by rw [same]; simp)
      subst equal
      exact ih (fun p m => all p (by simp [m])) others (fun p m => each p (by simp [m]))
        (by simpa using same)

/-- The text is the inner text, with whitespace at the start and at the end. The inner text has no whitespace
at its ends. -/
@[expose] def Trims (text inner : List UInt8) : Prop :=
  ∃ first last, Only Whitespace.codes first ∧ Only Whitespace.codes last ∧ text = first ++ inner ++ last ∧
    Bare Whitespace.codes inner ∧ Bare (Whitespace.codes.map List.reverse) inner.reverse

theorem bare_nil : Bare Whitespace.codes [] := by
  intro code member start
  exact (separable code member).1 (List.prefix_nil.mp start)

theorem Trims.unique {text x y : List UInt8} (one : Trims text x) (two : Trims text y) : x = y := by
  obtain ⟨a, b, a_only, b_only, whole, x_first, x_last⟩ := one
  obtain ⟨c, d, c_only, d_only, again, y_first, y_last⟩ := two
  have start {x b : List UInt8} (only : Only Whitespace.codes b) (bare : Bare Whitespace.codes x)
      (filled : x ≠ []) : Bare Whitespace.codes (x ++ b) := bare.append separable filled only
  have never {a b c d x : List UInt8} (a_only : Only Whitespace.codes a) (b_only : Only Whitespace.codes b)
      (c_only : Only Whitespace.codes c) (d_only : Only Whitespace.codes d) (bare : Bare Whitespace.codes x)
      (same : a ++ x ++ b = c ++ [] ++ d) : x = [] := by
    by_cases filled : x = []
    · exact filled
    have rest := same_rest separable a_only (c_only.append d_only) (start b_only bare filled) bare_nil
      (by simpa using same)
    simp_all
  by_cases empty : x = []
  · subst empty
    exact (never c_only d_only a_only b_only y_first (again.symm.trans whole)).symm
  by_cases other : y = []
  · subst other
    exact never a_only b_only c_only d_only x_first (whole.symm.trans again)
  have middle := same_rest separable a_only c_only (start b_only x_first empty) (start d_only y_first other)
    (by simpa using whole.symm.trans again)
  have turned := congrArg List.reverse middle
  simp only [List.reverse_append] at turned
  simpa using same_rest separable_reversed b_only.reverse d_only.reverse x_last y_last turned

theorem Trims.self {text inner : List UInt8} (trims : Trims text inner) : Trims inner inner := by
  obtain ⟨_, _, _, _, _, first, last⟩ := trims
  exact ⟨[], [], .nil, .nil, by simp, first, last⟩

theorem Trims.pad {before text later inner : List UInt8} (one : Trims before []) (two : Trims later [])
    (trims : Trims text inner) : Trims (before ++ text ++ later) inner := by
  obtain ⟨a, b, a_only, b_only, rfl, -⟩ := one
  obtain ⟨c, d, c_only, d_only, rfl, -⟩ := two
  obtain ⟨e, f, e_only, f_only, rfl, first, last⟩ := trims
  exact ⟨a ++ b ++ e, f ++ (c ++ d), (a_only.append b_only).append e_only, f_only.append (c_only.append d_only),
    by simp, first, last⟩

end Whitespace

end
