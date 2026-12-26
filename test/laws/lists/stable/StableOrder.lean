module

public import Lynx

@[expose] public section

namespace ListTerms

universe u

variable {α : Type u} {le : α → α → Bool}

/-- The test puts each two elements in an order, but it can tie two elements. -/
structure Preorder (le : α → α → Bool) : Prop where
  trans : ∀ {a b c}, le a b = true → le b c = true → le a c = true
  total : ∀ {a b}, le a b = false → le b a = true

/-- The test permits each order of the two elements. -/
def tied (le : α → α → Bool) (a b : α) : Bool := le a b && le b a

abbrev Ordered (le : α → α → Bool) (xs : List α) : Prop := xs.Pairwise fun a b => le a b = true

/-- In the two lists, the elements that are tied with an element are the same and in the same order. -/
def Stable (le : α → α → Bool) (xs ys : List α) : Prop :=
  ∀ z, xs.filter (tied le z) = ys.filter (tied le z)

theorem Stable.refl (xs : List α) : Stable le xs xs := fun _ => rfl

theorem Stable.trans {xs ys zs : List α} (first : Stable le xs ys) (second : Stable le ys zs) : Stable le xs zs :=
  fun z => (first z).trans (second z)

theorem Stable.symm {xs ys : List α} (stable : Stable le xs ys) : Stable le ys xs := fun z => (stable z).symm

theorem Stable.append {xs ys as bs : List α} (first : Stable le xs as) (second : Stable le ys bs) :
    Stable le (xs ++ ys) (as ++ bs) := fun z => by simp [first z, second z]

theorem Preorder.flip (order : Preorder le) : Preorder fun a b => le b a where
  trans first second := order.trans second first
  total first := order.total first

theorem Preorder.refl (order : Preorder le) (a : α) : le a a = true := by
  cases same : le a a
  · exact same ▸ order.total same
  · rfl

theorem tied_iff {a b : α} : tied le a b = true ↔ le a b = true ∧ le b a = true := by simp [tied]

theorem tied_flip (a b : α) : tied (fun a b => le b a) a b = tied le a b := by simp [tied, Bool.and_comm]

/-- An element can move before elements that are not tied with it. -/
theorem Stable.move (order : Preorder le) {xs : List α} {x : α} (apart : ∀ y ∈ xs, tied le y x = false) :
    Stable le (xs ++ [x]) (x :: xs) := by
  intro z
  cases same : tied le z x
  · simp [same]
  · have none : xs.filter (tied le z) = [] := by
      simp only [List.filter_eq_nil_iff, Bool.not_eq_true]
      intro y member
      cases other : tied le z y
      · rfl
      · have found := apart y member
        rw [tied_iff] at same other
        simp [tied, order.trans other.2 same.1, order.trans same.2 other.1] at found
    simp [same, none]

theorem merge_filter (order : Preorder le) (z : α) (xs ys : List α) (sorted : Ordered le xs) :
    (List.merge xs ys le).filter (tied le z) = xs.filter (tied le z) ++ ys.filter (tied le z) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs outer =>
    induction ys with
    | nil => simp
    | cons y ys inner =>
      rw [List.cons_merge_cons]
      cases first : le x y
      · simp only [Bool.false_eq_true, ite_false, List.filter_cons (x := y), inner]
        cases same : tied le z y
        · simp
        · have none : (x :: xs).filter (tied le z) = [] := by
            simp only [List.filter_eq_nil_iff, Bool.not_eq_true]
            intro w member
            cases other : tied le z w
            · rfl
            · rw [tied_iff] at same other
              have least : le x w = true := by
                rcases List.mem_cons.mp member with rfl | member
                · exact order.refl _
                · exact (List.pairwise_cons.mp sorted).1 w member
              simp [order.trans least (order.trans other.2 same.1)] at first
          simp [none]
      · simp only [ite_true, List.filter_cons (x := x), outer (y :: ys) (List.pairwise_cons.mp sorted).2]
        cases tied le z x <;> simp

theorem merge_ordered (order : Preorder le) {xs ys : List α} (first : Ordered le xs) (second : Ordered le ys) :
    Ordered le (List.merge xs ys le) :=
  List.pairwise_merge (le := le) (fun _ _ _ => order.trans) (fun a b => by
    cases before : le a b
    · simp [order.total before]
    · rfl) xs ys first second

/-- The first element of a list is in the other list, after elements that are not tied with it. -/
theorem Stable.split (order : Preorder le) {x : α} {xs ys : List α} (stable : Stable le (x :: xs) ys) :
    ∃ before after, ys = before ++ x :: after ∧ (∀ y ∈ before, tied le x y = false) ∧
      Stable le xs (before ++ after) := by
  have self : tied le x x = true := by simp [tied, order.refl]
  have found := (stable x).symm
  rw [List.filter_cons, self] at found
  obtain ⟨before, after, rfl, none, -, rest⟩ := List.filter_eq_cons_iff.mp found
  simp only [Bool.not_eq_true] at none
  refine ⟨before, after, rfl, none, fun z => ?_⟩
  have all := stable z
  cases same : tied le z x
  · simpa [same] using all
  · have none : before.filter (tied le z) = [] := by
      simp only [List.filter_eq_nil_iff, Bool.not_eq_true]
      intro y member
      cases other : tied le z y
      · rfl
      · have found := none y member
        rw [tied_iff] at same other
        simp [tied, order.trans same.2 other.1, order.trans other.2 same.1] at found
    simpa [same, none] using all

theorem Stable.perm (order : Preorder le) {xs ys : List α} (stable : Stable le xs ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .refl _
    | cons y ys => simpa [tied, order.refl] using stable y
  | cons x xs ih =>
    obtain ⟨before, after, rfl, -, rest⟩ := stable.split order
    exact ((ih rest).cons x).trans List.perm_middle.symm

/-- Only one list is in order and keeps the order of tied elements. -/
theorem Stable.unique (order : Preorder le) {xs ys : List α} (stable : Stable le xs ys)
    (first : Ordered le xs) (second : Ordered le ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (stable.perm order).nil_eq
  | cons x xs ih =>
    have perm := stable.perm order
    obtain ⟨before, after, rfl, apart, rest⟩ := stable.split order
    cases before with
    | nil => rw [ih rest (List.pairwise_cons.mp first).2 (List.pairwise_cons.mp second).2]; rfl
    | cons y before =>
      have low : le y x = true := (List.pairwise_cons.mp second).1 x (by simp)
      have high : le x y = true := by
        rcases List.mem_cons.mp (perm.mem_iff.mpr (.head _)) with rfl | member
        · exact order.refl _
        · exact (List.pairwise_cons.mp first).1 y member
      simp [tied, low, high] at apart

end ListTerms
