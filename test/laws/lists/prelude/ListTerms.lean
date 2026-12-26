module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Lynx.Modules.Erlang.lists
public import Lynx.Modules.Erlang.maps

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang

/-- The two terms are equal with the operator `===/2`. -/
def Same (a b : Term) : Prop := Term.compareExact (Term.fuel a b) a b = .eq

instance (a b : Term) : Decidable (Same a b) := inferInstanceAs (Decidable (_ = _))

@[simp] theorem Same.refl (a : Term) : Same a a := Term.compareExact_self a

theorem Same.symm {a b : Term} (same : Same a b) : Same b a := Term.compareExact_eq_symm same

theorem Same.trans {a b c : Term} (first : Same a b) (second : Same b c) : Same a c :=
  Term.compareExact_eq_trans first second

theorem same_comm (a b : Term) : Same a b ↔ Same b a := ⟨Same.symm, Same.symm⟩

theorem Same.left {a b : Term} (same : Same a b) (c : Term) : Same a c ↔ Same b c :=
  ⟨same.symm.trans, same.trans⟩

theorem Same.right {a b : Term} (same : Same a b) (c : Term) : Same c a ↔ Same c b :=
  ⟨(·.trans same), (·.trans same.symm)⟩

/-- The atom for a boolean value. -/
def bool (value : Bool) : Term := .atom (if value then "true" else "false")

@[simp] theorem bool_true : bool true = .atom "true" := rfl

@[simp] theorem bool_false : bool false = .atom "false" := rfl

theorem exact (a b : Term) : «=:=/2» a b = .ok (bool (decide (Same a b))) := by
  by_cases same : Same a b <;> simp [«=:=/2», Term.equalExact_eq_decide, Same] at * <;> simp [same] <;> rfl

theorem not_exact (a b : Term) : «=/=/2» a b = .ok (bool (decide (¬ Same a b))) := by
  by_cases same : Same a b <;> simp [«=/=/2», Term.equalExact_eq_decide, Same] at * <;> simp [same] <;> rfl

theorem same_nil (a : Term) : Same a .nil ↔ a = .nil := Term.compareExact_eq_nil a

theorem same_atom (a : Term) (name : String) : Same a (.atom name) ↔ a = .atom name :=
  Term.compareExact_eq_atom a name

theorem same_cons (a as b bs : Term) : Same (.cons a as) (.cons b bs) ↔ Same a b ∧ Same as bs := by
  simp only [Same, Term.compareExact_cons, Ordering.then_eq_eq]

theorem same_tuple (a b c d : Term) :
    Same (.tuple #[a, b]) (.tuple #[c, d]) ↔ Same a c ∧ Same b d := by
  simp [Same, Term.compareExact_tuple, List.compareLex_cons_cons, List.compareLex_nil_nil,
    Ordering.then_eq_eq]

/-- The two lists have the same elements in the same order. -/
def SameAll : List Term → List Term → Prop
  | [], [] => True
  | x :: xs, y :: ys => Same x y ∧ SameAll xs ys
  | _, _ => False

theorem same_list {xs ys : List Term} : Same (.list xs) (.list ys) ↔ SameAll xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Term.list, SameAll, same_comm .nil, same_nil]
  | cons x xs ih => cases ys <;> simp [Term.list, same_cons, ih, SameAll, same_nil]

theorem list_inj {xs ys : List Term} (equal : Term.list xs = Term.list ys) : xs = ys := by
  have := congrArg Term.properList? equal
  simpa using this

/-- A value that has a length is a proper list. -/
theorem of_list {value : Term} {count : Term} (counted : «length/1» value = .ok count) :
    ∃ xs, value = .list xs := by
  obtain ⟨xs, rfl, -⟩ := «length/1_eq_ok».mp counted
  exact ⟨xs, rfl⟩

/-- The value is `nil`. -/
def isNil (value : Term) : Bool := decide (Same value (.atom "nil"))

theorem equal_nil (value : Term) : «==/2» value (.atom "nil") = .ok (bool (isNil value)) := by
  by_cases absent : value = .atom "nil" <;> simp [«==/2», isNil, same_atom, absent] <;> rfl

/-- The rest of a list, and the elements that `filter` removes, have the length of the list. -/
theorem length_split (test : Term → Bool) (xs : List Term) :
    (xs.filter (!test ·)).length + xs.countP test = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases kept : test x <;> simp [kept] <;> omega

theorem list_of_same {xs : List Term} {value : Term} (same : Same (.list xs) value) :
    ∃ ys, value = .list ys ∧ SameAll xs ys := by
  induction xs generalizing value with
  | nil => exact ⟨[], (same_nil value).mp same.symm, trivial⟩
  | cons x xs ih =>
    obtain ⟨y, rest, rfl⟩ := Term.cons_compareExact_eq _ _ _ same
    obtain ⟨first, others⟩ := (same_cons _ _ _ _).mp same
    obtain ⟨ys, rfl, all⟩ := ih others
    exact ⟨y :: ys, rfl, first, all⟩

theorem SameAll.filter {test : Term → Bool} (respects : ∀ {x y}, Same x y → test x = test y)
    {xs ys : List Term} (same : SameAll xs ys) : SameAll (xs.filter test) (ys.filter test) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [SameAll]
  | cons x xs ih =>
    cases ys with
    | nil => simp [SameAll] at same
    | cons y ys =>
      have equal := respects same.1
      cases kept : test x <;> simp_all [SameAll]

theorem isNil_respects {x y : Term} (same : Same x y) : isNil x = isNil y := by
  simp [isNil, same.left]

/-- Two functions that return the same keys agree on each element. -/
theorem agree {f g : Term → Term} {xs keys : List Term} (first : SameAll (xs.map f) keys)
    (second : SameAll (xs.map g) keys) : ∀ x ∈ xs, Same (f x) (g x) := by
  induction xs generalizing keys with
  | nil => simp
  | cons x xs ih =>
    cases keys with
    | nil => simp [SameAll] at first
    | cons key keys =>
      intro y member
      rcases List.mem_cons.mp member with rfl | member
      · exact first.1.trans second.1.symm
      · exact ih first.2 second.2 y member

end ListTerms
