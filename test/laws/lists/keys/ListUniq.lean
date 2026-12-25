module

public import ListTerms

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang

/-- The first element of each group of equal elements, without the elements that `seen` accepts. -/
def uniq (seen : Term → Bool) : List Term → List Term
  | [] => []
  | x :: xs => if seen x then uniq seen xs else x :: uniq (fun y => seen y || decide (Same y x)) xs

/-- The test has the same result for equal terms. -/
def Respects (test : Term → Bool) : Prop := ∀ {x y}, Same x y → test x = test y

theorem respects_same (x : Term) : Respects fun y => decide (Same y x) :=
  fun same => by simp [same.left]

theorem Respects.or {f g : Term → Bool} (first : Respects f) (second : Respects g) :
    Respects fun y => f y || g y := fun same => by simp [first same, second same]

theorem Respects.countP {test : Term → Bool} (respects : Respects test) {xs ys : List Term}
    (same : SameAll xs ys) : xs.countP test = ys.countP test := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [SameAll]
  | cons x xs ih =>
    cases ys with
    | nil => simp [SameAll] at same
    | cons y ys => simp [List.countP_cons, ih same.2, respects same.1]

theorem SameAll.length {xs ys : List Term} (same : SameAll xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [SameAll]
  | cons x xs ih =>
    cases ys with
    | nil => simp [SameAll] at same
    | cons y ys => simp [ih same.2]

theorem mem_uniq {seen : Term → Bool} {xs : List Term} {x : Term} (member : x ∈ uniq seen xs) : x ∈ xs := by
  induction xs generalizing seen with
  | nil => simp [uniq] at member
  | cons y ys ih =>
    unfold uniq at member
    split at member
    · exact .tail _ (ih member)
    · rcases List.mem_cons.mp member with rfl | member
      · exact .head _
      · exact .tail _ (ih member)

theorem uniq_eq_nil (seen : Term → Bool) (xs : List Term) : uniq seen xs = [] ↔ ∀ x ∈ xs, seen x := by
  induction xs with
  | nil => simp [uniq]
  | cons x xs ih => cases found : seen x <;> simp [uniq, found, ih]

theorem SameAll.uniq {seen : Term → Bool} (respects : Respects seen) {xs ys : List Term}
    (same : SameAll xs ys) : SameAll (uniq seen xs) (uniq seen ys) := by
  induction xs generalizing ys seen with
  | nil => cases ys <;> simp_all [SameAll, ListTerms.uniq]
  | cons x xs ih =>
    cases ys with
    | nil => simp [SameAll] at same
    | cons y ys =>
      have equal := respects same.1
      have tests : (fun z => seen z || decide (Same z x)) = fun z => seen z || decide (Same z y) := by
        funext z
        simp [same.1.right]
      cases found : seen y
      · have rest := ih (respects.or (respects_same y)) same.2
        simp [ListTerms.uniq, equal, found, SameAll, same.1, tests, rest]
      · simpa [ListTerms.uniq, equal, found] using ih respects same.2

/-- No two elements of the list are equal. -/
def Distinct (xs : List Term) : Prop := xs.Pairwise fun x y => ¬ Same y x

instance (xs : List Term) : Decidable (Distinct xs) := inferInstanceAs (Decidable (List.Pairwise _ _))

theorem length_uniq_le (seen : Term → Bool) (xs : List Term) : (uniq seen xs).length ≤ xs.length := by
  induction xs generalizing seen with
  | nil => simp [uniq]
  | cons x xs ih =>
    unfold uniq
    split
    · exact Nat.le_succ_of_le (ih seen)
    · exact Nat.succ_le_succ (ih _)

theorem length_uniq (seen : Term → Bool) (xs : List Term) :
    (uniq seen xs).length = xs.length ↔ Distinct xs ∧ ∀ x ∈ xs, seen x = false := by
  induction xs generalizing seen with
  | nil => simp [uniq, Distinct]
  | cons x xs ih =>
    have short := length_uniq_le seen xs
    simp only [Distinct] at ih ⊢
    cases found : seen x
    · simp only [uniq, found, Bool.false_eq_true, ite_false, List.length_cons, Nat.add_right_cancel_iff, ih,
        List.pairwise_cons, List.forall_mem_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor
      · exact fun ⟨distinct, others⟩ => ⟨⟨fun y member => (others y member).2, distinct⟩, trivial,
          fun y member => (others y member).1⟩
      · exact fun ⟨⟨others, distinct⟩, _, unseen⟩ => ⟨distinct, fun y member => ⟨unseen y member, others y member⟩⟩
    · simp [uniq, found]
      omega

theorem distinct_iff_count (xs : List Term) :
    Distinct xs ↔ ∀ x ∈ xs, xs.countP (fun y => decide (Same y x)) ≤ 1 := by
  induction xs with
  | nil => simp [Distinct]
  | cons x xs ih =>
    simp only [Distinct] at ih ⊢
    rw [List.pairwise_cons, ih]
    simp only [List.forall_mem_cons, List.countP_cons, Same.refl, decide_true, ite_true]
    constructor
    · rintro ⟨others, counts⟩
      have none : xs.countP (fun y => decide (Same y x)) = 0 := by simpa [List.countP_eq_zero] using others
      refine ⟨by omega, fun y member => ?_⟩
      have different : ¬ Same x y := fun same => others y member same.symm
      simpa [different] using counts y member
    · rintro ⟨first, counts⟩
      have none : xs.countP (fun y => decide (Same y x)) = 0 := by omega
      exact ⟨by simpa [List.countP_eq_zero] using none, fun y member => by have := counts y member; omega⟩

/-- The elements that occur more than one time, in the order of the first occurrence. -/
def repeated (xs : List Term) : List Term :=
  (uniq (fun _ => false) xs).filter fun x => decide (1 < xs.countP fun y => decide (Same y x))

theorem mem_of_uniq {xs : List Term} {x : Term} (member : x ∈ xs) : ∃ y ∈ uniq (fun _ => false) xs, Same y x := by
  have general (seen : Term → Bool) (respects : Respects seen) (unseen : seen x = false) :
      ∃ y ∈ uniq seen xs, Same y x := by
    induction xs generalizing seen with
    | nil => simp at member
    | cons z zs ih =>
      unfold uniq
      by_cases same : Same z x
      · simp [respects same, unseen]
        exact .inl same
      · have later : x ∈ zs := by
          rcases List.mem_cons.mp member with rfl | member
          · exact absurd (Same.refl _) same
          · exact member
        split
        · exact ih later seen respects unseen
        · obtain ⟨y, found, equal⟩ := ih later _ (respects.or (respects_same z))
            (by simp [unseen]; exact fun other => same other.symm)
          exact ⟨y, .tail _ found, equal⟩
  exact general _ (fun _ => rfl) rfl

theorem repeated_eq_nil (xs : List Term) : repeated xs = [] ↔ Distinct xs := by
  rw [distinct_iff_count]
  simp only [repeated, List.filter_eq_nil_iff, decide_eq_true_eq, Nat.not_lt]
  constructor
  · intro counts x member
    obtain ⟨y, found, same⟩ := mem_of_uniq member
    simpa [same.right] using counts y found
  · exact fun counts x member => counts x (mem_uniq member)

theorem SameAll.distinct {xs ys : List Term} (same : SameAll xs ys) : Distinct xs ↔ Distinct ys := by
  have lengths := (same.uniq (seen := fun _ => false) fun _ => rfl).length
  have left := length_uniq (fun _ => false) xs
  have right := length_uniq (fun _ => false) ys
  simp only [implies_true, and_true] at left right
  rw [← left, ← right, lengths, same.length]

/-- The map has the key. -/
def has (entries : List (Term × Term)) (key : Term) : Bool := (Term.mapLookup entries key).isSome

theorem has_respects (entries : List (Term × Term)) : Respects (has entries) :=
  fun same => by simp [has, Term.mapLookup_congr same]

theorem lookup_cons (entry : Term × Term) (entries : List (Term × Term)) (key : Term) :
    Term.mapLookup (entry :: entries) key = if Same key entry.1 then some entry.2 else Term.mapLookup entries key := by
  by_cases same : Same key entry.1 <;> simp only [Same] at same <;> simp [Term.mapLookup, Same, same]

theorem lookup_put (entries : List (Term × Term)) (key value other : Term) :
    Term.mapLookup (Term.mapPut key value entries) other =
      if Same other key then some value else Term.mapLookup entries other := by
  rw [Term.mapLookup_mapPut]
  rfl

theorem has_put (entries : List (Term × Term)) (key value : Term) :
    has (Term.mapPut key value entries) = fun other => has entries other || decide (Same other key) := by
  funext other
  by_cases same : Same other key <;> simp only [has, lookup_put, same] <;> simp

theorem length_put (entries : List (Term × Term)) (key value : Term) :
    (Term.mapPut key value entries).length = if has entries key then entries.length else entries.length + 1 := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    have test : Term.equalExact (Term.fuel key entry.1) key entry.1 = decide (Same key entry.1) :=
      Term.equalExact_eq_decide _ _ _
    simp only [has] at ih ⊢
    by_cases same : Same key entry.1
    · simp only [Term.mapPut, lookup_cons, test, same, decide_true, ite_true, Option.isSome_some, List.length_cons]
    · simp only [Term.mapPut, lookup_cons, test, same, decide_false, Bool.false_eq_true, ite_false, List.length_cons, ih]
      by_cases found : (Term.mapLookup entries key).isSome = true <;> simp only [found, ite_true, ite_false, Bool.false_eq_true]

theorem length_put_all (entries pairs : List (Term × Term)) :
    (Term.mapPutAll entries pairs).length = entries.length + (uniq (has entries) (pairs.map Prod.fst)).length := by
  induction pairs generalizing entries with
  | nil => rfl
  | cons pair pairs ih =>
    have next : Term.mapPutAll entries (pair :: pairs) = Term.mapPutAll (Term.mapPut pair.1 pair.2 entries) pairs := rfl
    rw [next, ih, has_put, length_put]
    cases found : has entries pair.1
    · simp [uniq, found]
      omega
    · have tests : (fun other => has entries other || decide (Same other pair.1)) = has entries := by
        funext other
        by_cases same : Same other pair.1
        · simp [has_respects entries same, found]
        · simp [same]
      simp [uniq, found, tests]

theorem size_of_distinct (entries : List (Term × Term)) (distinct : Term.keysDistinct entries = true) :
    «map_size/1» (.map entries) = .ok (.integer entries.length) := by
  have apart : ∀ keys : List Term, Distinct keys →
      keys.eraseDupsBy (fun a b => Term.equalExact (Term.fuel a b) a b) = keys := by
    intro keys distinct
    induction keys with
    | nil => rfl
    | cons key keys ih =>
      simp only [Distinct, List.pairwise_cons] at distinct ih
      rw [List.eraseDupsBy_cons, List.filter_eq_self.mpr, ih distinct.2]
      intro other member
      simp [Term.equalExact_eq_decide]
      exact distinct.1 other member
  have keys : Distinct (entries.map Prod.fst) := by
    induction entries with
    | nil => simp [Distinct]
    | cons entry entries ih =>
      simp [Term.keysDistinct, Term.equalExact_eq_decide] at distinct
      simp only [Distinct, List.map_cons, List.pairwise_cons, List.forall_mem_map] at ih ⊢
      exact ⟨fun other member same => distinct.1 _ _ member same.symm, ih distinct.2⟩
  simp only [«map_size/1», apart _ keys, List.length_map]

theorem size_of_pairs (pairs : List (Term × Term)) :
    «map_size/1» (.map (Term.mapPutAll [] pairs)) =
      .ok (.integer (uniq (fun _ => false) (pairs.map Prod.fst)).length) := by
  rw [size_of_distinct _ (Term.keysDistinct_mapPutAll [] pairs rfl), length_put_all]
  simp [show has [] = fun _ => false from rfl]

/-- The map from the pairs has as many keys as the list of pairs only if the keys are distinct. -/
theorem full_size (pairs : List (Term × Term)) :
    (uniq (fun _ => false) (pairs.map Prod.fst)).length = pairs.length ↔ Distinct (pairs.map Prod.fst) := by
  have := length_uniq (fun _ => false) (pairs.map Prod.fst)
  simpa using this

theorem lookup_reverse {pairs : List (Term × Term)} (distinct : Distinct (pairs.map Prod.fst)) (key : Term) :
    Term.mapLookup pairs.reverse key = Term.mapLookup pairs key := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    simp only [Distinct, List.map_cons, List.pairwise_cons] at distinct ih
    rw [List.reverse_cons, Term.mapLookup_append, ih distinct.2]
    by_cases same : Same key pair.1
    · have none : Term.mapLookup pairs key = none := by
        rw [Term.mapLookup_congr same]
        apply Option.not_isSome_iff_eq_none.mp
        rw [Term.mapLookup_isSome]
        rintro ⟨entry, member, equal⟩
        exact distinct.1 entry.1 (List.mem_map_of_mem member) (Same.symm equal)
      simp [none, lookup_cons, same]
    · simp [lookup_cons, same, show Term.mapLookup [] key = none from rfl]

theorem Respects.all {test : Term → Bool} (respects : Respects test) {xs ys : List Term}
    (same : SameAll xs ys) : xs.all test = ys.all test := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [SameAll]
  | cons x xs ih =>
    cases ys with
    | nil => simp [SameAll] at same
    | cons y ys => simp [ih same.2, respects same.1]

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

theorem SameAll.map {f g : Term → Term} {xs ys : List Term} (same : SameAll xs ys)
    (agree : ∀ x ∈ xs, ∀ y, Same x y → Same (f x) (g y)) : SameAll (xs.map f) (ys.map g) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [SameAll]
  | cons x xs ih =>
    cases ys with
    | nil => simp [SameAll] at same
    | cons y ys => exact ⟨agree x (.head _) y same.1, ih same.2 fun z member => agree z (.tail _ member)⟩

theorem SameAll.of_eq {xs ys : List Term} (equal : xs = ys) : SameAll xs ys := by
  subst equal
  induction xs <;> simp_all [SameAll]

theorem SameAll.append {as bs xs ys : List Term} (first : SameAll as xs) (second : SameAll bs ys) :
    SameAll (as ++ bs) (xs ++ ys) := by
  induction as generalizing xs with
  | nil => cases xs <;> simp_all [SameAll]
  | cons a as ih =>
    cases xs with
    | nil => simp [SameAll] at first
    | cons x xs => exact ⟨first.1, ih first.2⟩

/-- The result of `upsert_by/4` as a Lean list. -/
def upserted (f : Term → Term) (key element : Term) (start : Bool) (xs : List Term) : List Term :=
  match xs.findIdx? (fun x => decide (Same (f x) key)) with
  | some index => xs.set index element
  | none => if start then element :: xs else xs ++ [element]

theorem mem_upserted {f : Term → Term} {key element : Term} {start : Bool} {xs : List Term} {x : Term}
    (member : x ∈ upserted f key element start xs) : x = element ∨ x ∈ xs := by
  unfold upserted at member
  split at member
  · exact (List.mem_or_eq_of_mem_set member).symm
  · cases start <;> simp at member
    · exact member.symm
    · exact member

theorem set_first {test : Term → Bool} {xs : List Term} {index : Nat} {element : Term}
    (found : xs.findIdx? test = some index) (accepted : test element = true) :
    (xs.set index element).findIdx? test = some index := by
  induction xs generalizing index with
  | nil => simp at found
  | cons x xs ih =>
    cases first : test x
    · simp only [List.findIdx?_cons, first, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at found
      obtain ⟨index, found, rfl⟩ := found
      simp [List.findIdx?_cons, first, ih found]
    · simp only [List.findIdx?_cons, first, ite_true, Option.some.injEq] at found
      subst found
      simp [List.findIdx?_cons, accepted]

theorem upserted_twice {f : Term → Term} {key element : Term} (same : Same (f element) key) (start : Bool)
    (xs : List Term) :
    upserted f key element start (upserted f key element start xs) = upserted f key element start xs := by
  cases found : xs.findIdx? (fun x => decide (Same (f x) key)) with
  | some index =>
    have again := set_first (element := element) found (by simpa using same)
    simp [upserted, found, again]
  | none =>
    cases start
    · simp [upserted, found, List.findIdx?_append, List.findIdx?_cons, same]
    · simp [upserted, found, List.findIdx?_cons, same]

theorem set_keys {f g : Term → Term} {key element : Term} {xs : List Term} {index : Nat}
    (agree : ∀ x ∈ xs, Same (f x) (g x)) (found : xs.findIdx? (fun x => decide (Same (f x) key)) = some index)
    (same : Same (g element) key) :
    SameAll ((xs.set index element).map g) (xs.map g) ∧ ∃ x ∈ xs, Same (g x) key := by
  induction xs generalizing index with
  | nil => simp at found
  | cons x xs ih =>
    have equal := agree x (.head _)
    by_cases first : Same (f x) key
    · simp only [List.findIdx?_cons, first, decide_true, ite_true, Option.some.injEq] at found
      subst found
      have there := equal.symm.trans first
      exact ⟨⟨same.trans there.symm, .of_eq rfl⟩, x, .head _, there⟩
    · simp only [List.findIdx?_cons, first, decide_false, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at found
      obtain ⟨index, found, rfl⟩ := found
      obtain ⟨all, y, member, there⟩ := ih (fun y member => agree y (.tail _ member)) found
      exact ⟨⟨Same.refl _, all⟩, y, .tail _ member, there⟩

theorem SameAll.member {xs ys : List Term} (same : SameAll xs ys) (key : Term) :
    (∃ x ∈ xs, Same x key) ↔ ∃ y ∈ ys, Same y key := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [SameAll]
  | cons x xs ih =>
    cases ys with
    | nil => simp [SameAll] at same
    | cons y ys => simp [ih same.2, same.1.left]

theorem find_congr {f g : Term → Bool} {xs : List Term} (equal : ∀ x ∈ xs, f x = g x) : xs.find? f = xs.find? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.find?_cons, equal x (.head _), ih fun y member => equal y (.tail _ member)]

end ListTerms
