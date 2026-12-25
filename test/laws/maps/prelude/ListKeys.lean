module

public import Entries

@[expose] public section

/-! Facts about a list of keys, without translated code. -/

namespace Elixir.Shoddy.MapsLawsTest

open Lynx Lynx.Term

/-- A key of the list is equal to `q`. -/
def among (keys : List Term) (q : Term) : Bool := keys.any fun k => decide (k ≐ q)

theorem among_iff (keys : List Term) (q : Term) : among keys q = Bool.true ↔ ∃ k ∈ keys, k ≐ q := by
  simp [among]

/-- The test has the same result for equal keys. -/
def Respects (test : Term → Bool) : Prop := ∀ {a b}, a ≐ b → test a = test b

theorem among_keys (es : List (Term × Term)) (q : Term) :
    among ((mapEntries es).map Prod.fst) q = (mapLookup es q).isSome := by
  rw [Bool.eq_iff_iff, among_iff, ← mapLookup_mapEntries, mapLookup_isSome]
  constructor
  · rintro ⟨_, member, same⟩
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
    exact ⟨e, inside, compareExact_eq_symm same⟩
  · rintro ⟨e, member, same⟩
    exact ⟨e.1, List.mem_map_of_mem member, compareExact_eq_symm same⟩

/-- The first key of each group of equal keys, without the keys that `seen` accepts. -/
def uniq (seen : Term → Bool) : List Term → List Term
  | [] => []
  | k :: rest => if seen k then uniq seen rest else k :: uniq (fun q => seen q || decide (q ≐ k)) rest

theorem uniq_eq_nil {seen : Term → Bool} {keys : List Term} (none : uniq seen keys = []) : ∀ k ∈ keys, seen k := by
  induction keys with
  | nil => simp
  | cons k rest ih => cases there : seen k <;> simp_all [uniq]

theorem unseen {seen : Term → Bool} {keys : List Term} {q : Term} (member : q ∈ uniq seen keys) : seen q = Bool.false := by
  induction keys generalizing seen with
  | nil => simp [uniq] at member
  | cons k rest ih =>
    cases there : seen k <;> simp only [uniq, there, Bool.false_eq_true, ite_false, ite_true] at member
    · rcases List.mem_cons.mp member with rfl | member
      · exact there
      · exact (Bool.or_eq_false_iff.mp (ih member)).1
    · exact ih member

theorem uniq_apart (seen : Term → Bool) (keys : List Term) : (uniq seen keys).Pairwise fun a b => ¬ (b ≐ a) := by
  induction keys generalizing seen with
  | nil => simp [uniq]
  | cons k rest ih =>
    cases there : seen k <;> simp only [uniq, there, Bool.false_eq_true, ite_false, ite_true]
    · exact List.pairwise_cons.mpr ⟨fun q member => by simpa using (Bool.or_eq_false_iff.mp (unseen member)).2, ih _⟩
    · exact ih _

theorem filter_uniq {test : Term → Bool} (respects : Respects test) (keys : List Term) {seen other : Term → Bool}
    (agree : ∀ q, test q → seen q = other q) : (uniq seen keys).filter test = (uniq other keys).filter test := by
  induction keys generalizing seen other with
  | nil => rfl
  | cons k rest ih =>
    cases kept : test k with
    | true =>
      have next := ih (seen := fun q => seen q || decide (q ≐ k)) (other := fun q => other q || decide (q ≐ k))
        fun q there => by rw [agree q there]
      have same := agree k kept
      cases there : other k <;> simp [uniq, same, there, kept, next, ih agree]
    | false =>
      have apart (q : Term) (there : test q) : ¬ (q ≐ k) := fun same => by simp [respects same, kept] at there
      cases one : seen k <;> cases two : other k <;> simp [uniq, one, two, kept] <;> apply ih <;>
        intro q there <;> simp [apart q there, agree q there]

theorem uniq_filter {test : Term → Bool} (respects : Respects test) (seen : Term → Bool) (keys : List Term) :
    uniq seen (keys.filter test) = (uniq seen keys).filter test := by
  induction keys generalizing seen with
  | nil => rfl
  | cons k rest ih =>
    cases kept : test k with
    | true => cases there : seen k <;> simp [uniq, there, kept, ih]
    | false =>
      have apart (q : Term) (there : test q) : ¬ (q ≐ k) := fun same => by simp [respects same, kept] at there
      have same := filter_uniq respects rest (seen := fun q => seen q || decide (q ≐ k)) (other := seen)
        fun q there => by simp [apart q there]
      cases there : seen k <;> simp [uniq, there, kept, ih, same]

/-- The subtraction of a list from distinct keys removes each key of `others`. -/
theorem subtract_distinct {keys : List Term} (distinct : keys.Pairwise fun a b => ¬ (b ≐ a)) (others : List Term) :
    others.foldl (fun left k => left.eraseP fun q => equalExact (fuel q k) q k) keys = keys.filter fun q => !among others q := by
  induction others generalizing keys with
  | nil => exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
  | cons k rest ih =>
    have one : keys.eraseP (fun q => equalExact (fuel q k) q k) = keys.filter fun q => !decide (q ≐ k) := by
      clear ih
      induction keys with
      | nil => rfl
      | cons q keys ih =>
        obtain ⟨apart, distinct⟩ := List.pairwise_cons.mp distinct
        by_cases same : q ≐ k
        · have others : keys.filter (fun q => !decide (q ≐ k)) = keys := List.filter_eq_self.mpr fun r member => by
            simpa using fun hit => apart r member (compareExact_eq_trans hit (compareExact_eq_symm same))
          simp [equalExact_eq_decide, same, others]
        · simp [equalExact_eq_decide, same] at ih ⊢
          exact ih distinct
    rw [List.foldl_cons, one, ih (distinct.filter _), List.filter_filter]
    refine List.filter_congr fun q _ => ?_
    have flip : decide (k ≐ q) = decide (q ≐ k) := by
      rw [decide_eq_decide]; exact ⟨compareExact_eq_symm, compareExact_eq_symm⟩
    simp [among, flip, Bool.and_comm]

/-- The entries of the keys that are in the map. -/
def taken (es : List (Term × Term)) (keys : List Term) : List (Term × Term) :=
  keys.filterMap fun k => (mapLookup es k).map (k, ·)

theorem lookup_taken (es : List (Term × Term)) (keys : List Term) (q : Term) :
    mapLookup (taken es keys) q = if among keys q then mapLookup es q else none := by
  induction keys with
  | nil => rfl
  | cons k rest ih =>
    have flip : (k ≐ q) ↔ (q ≐ k) := ⟨compareExact_eq_symm, compareExact_eq_symm⟩
    by_cases same : q ≐ k
    · have equal := mapLookup_congr same es
      cases there : mapLookup es k with
      | none =>
        rw [there] at equal
        rw [equal] at ih ⊢
        simp [taken, there] at ih ⊢
        exact ih
      | some v => simp [taken, there, lookup_cons, among, same, flip, equal]
    · cases there : mapLookup es k <;> simp [taken, there, lookup_cons, among, same, flip] at ih ⊢ <;> exact ih

end Elixir.Shoddy.MapsLawsTest
