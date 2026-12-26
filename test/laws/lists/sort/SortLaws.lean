module

public import SortKeys

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang

/-- The values of the keys do not depend on the call depth. -/
def Steady (bound : Nat) (keys xs : List Term) : Prop :=
  ∀ depth, bound ≤ depth → Answers depth keys xs ∧
    ∀ x ∈ xs, ∀ key ∈ keys, Same (valueAt depth (keyFun key) x) (valueAt bound (keyFun key) x)

theorem Steady.fits {bound : Nat} {keys xs : List Term} (steady : Steady bound keys xs) {one two : Nat}
    (first : bound ≤ one) (second : bound ≤ two) {a b : Term} (left : a ∈ xs) (right : b ∈ xs) :
    fits (valueAt one) keys a b = fits (valueAt two) keys a b := by
  have same {x : Term} (member : x ∈ xs) (key : Term) (inside : key ∈ keys) :
      Same (valueAt one (keyFun key) x) (valueAt two (keyFun key) x) :=
    ((steady one first).2 x member key inside).trans ((steady two second).2 x member key inside).symm
  simp only [ListTerms.fits, rank_same (f := valueAt one) (g := valueAt two) (same left) (same right)]

theorem Steady.ordered {bound : Nat} {keys xs ys : List Term} (steady : Steady bound keys xs) {one two : Nat}
    (first : bound ≤ one) (second : bound ≤ two) (inside : ∀ y ∈ ys, y ∈ xs)
    (ordered : Ordered (ListTerms.fits (valueAt one) keys) ys) : Ordered (ListTerms.fits (valueAt two) keys) ys :=
  ordered.imp_of_mem fun left right before => by rwa [← steady.fits first second (inside _ left) (inside _ right)]

theorem chain_fits (value : Term → Term → Term) (keys xs : List Term) :
    chain (fits value keys) xs = true ↔ Ordered (fits value keys) xs :=
  chain_iff (le := fits value keys) (fun _ _ _ => (fits_order value keys).trans) xs

theorem in_order_keys (depth : Nat) {keys xs : List Term} (some : keys ≠ []) (accepted : Accepted keys)
    (answers : Answers depth keys xs) :
    Elixir.Shoddy.ListsLawsTest.«in_order?/2» (table (depth + 2)) (.list xs) (.list keys) =
      .ok (bool (chain (fits (valueAt depth) keys) xs)) := by
  let fn := Term.function false "Elixir.Shoddy.ListsLawsTest" "-in_order?/2-fun-0-" 2 #[.list keys]
  have tested := in_order_list (table (depth + 2)) fn (fits (valueAt depth) keys) xs (fun a left b right => by
    have compared := compare_by_keys_list depth some accepted (answers a left) (answers b right)
    cases order : rank (valueAt depth) keys a b <;> rw [order] at compared <;>
      simp [fn, Elixir.Shoddy.ListsLawsTest.«-in_order?/2-fun-0-/3», compared, orderTerm, not_exact, same_atom, fits, order])
  have chosen : Elixir.Shoddy.Lists.«in_order_fun!/1» (table (depth + 2)) fn = .ok fn := by
    rw [Elixir.Shoddy.Lists.«in_order_fun!/1».eq_def]
    rfl
  simp [Elixir.Shoddy.ListsLawsTest.«in_order?/2», Elixir.Shoddy.Lists.«sorted?/2», fn] at tested chosen ⊢
  simp [chosen, tested]

theorem equal_keys (depth : Nat) {keys xs : List Term} {z : Term} (some : keys ≠ []) (accepted : Accepted keys)
    (answers : Answers depth keys (z :: xs)) :
    Elixir.Shoddy.ListsLawsTest.«equal_by_keys/3» (table (depth + 2)) (.list xs) z (.list keys) =
      .ok (.list (xs.filter (tied (fits (valueAt depth) keys) z))) := by
  have filtered := filter_list (table (depth + 2))
    (.function false "Elixir.Shoddy.ListsLawsTest" "-equal_by_keys/3-fun-0-" 1 #[z, .list keys])
    (tied (fits (valueAt depth) keys) z) xs (fun x member => by
      have compared := compare_by_keys_list depth some accepted (answers x (.tail _ member)) (answers z (.head _))
      rw [tied_fits]
      cases order : rank (valueAt depth) keys x z <;> rw [order] at compared <;>
        simp [Elixir.Shoddy.ListsLawsTest.«-equal_by_keys/3-fun-0-/3», compared, orderTerm, exact, same_atom])
  simp [Elixir.Shoddy.ListsLawsTest.«equal_by_keys/3», filtered]

theorem count_element (depth : Nat) (xs : List Term) (z : Term) :
    Elixir.Shoddy.ListsLawsTest.«count/2» (table (depth + 1)) (.list xs) z =
      .ok (.integer (xs.countP fun x => decide (Same x z))) := by
  have counted := count_list depth (.function false "Elixir.Shoddy.ListsLawsTest" "-count/2-fun-0-" 1 #[z])
    (fun x => decide (Same x z)) xs (fun x _ => by
      simp [Elixir.Shoddy.ListsLawsTest.«-count/2-fun-0-/2», exact])
  simp [Elixir.Shoddy.ListsLawsTest.«count/2», counted]

theorem canonical_elements {xs : List Term} (canonical : Term.Canonical (.list xs)) : ∀ x ∈ xs, Term.Canonical x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases canonical
    rename_i head tail
    simpa using ⟨head, ih tail⟩

theorem same_canonical {xs ys : List Term} (first : ∀ x ∈ xs, Term.Canonical x) (second : ∀ y ∈ ys, Term.Canonical y)
    (same : SameAll xs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [SameAll]
  | cons x xs ih =>
    cases ys with
    | nil => simp [SameAll] at same
    | cons y ys =>
      rw [Term.eq_of_canonical (first x (.head _)) (second y (.head _)) same.1,
        ih (fun x member => first x (.tail _ member)) (fun y member => second y (.tail _ member)) same.2]

end ListTerms
