module

public import Lynx
public import Lynx.Modules.Erlang.erlang
public import Lynx.Modules.Erlang.maps

@[expose] public section

/-! Facts about the entries of a map, without translated code. -/

namespace Elixir.Shoddy.MapsLawsTest

open Lynx Lynx.Term

/-- The operator `===/2` returns `true` for the two terms. -/
notation:50 a:51 " ≐ " b:51 => compareExact (fuel a b) a b = Ordering.eq

/-- No two entries have the same key. -/
abbrev Distinct (es : List (Term × Term)) : Prop := es.Pairwise fun a b => ¬ (a.1 ≐ b.1)

theorem keysDistinct_iff (es : List (Term × Term)) : keysDistinct es = Bool.true ↔ Distinct es := by
  induction es with
  | nil => simp [keysDistinct]
  | cons e es ih => simp [keysDistinct, ih, Distinct]

/-- The entries of an argument of a law have distinct keys. -/
theorem distinct_of_canonical {es : List (Term × Term)} (canonical : Canonical (.map es)) : Distinct es := by
  cases canonical with
  | map _ sorted _ _ => exact sorted.imp fun less same => by rw [same] at less; contradiction

theorem distinct_putAll (es : List (Term × Term)) : Distinct (mapPutAll [] es) :=
  (keysDistinct_iff _).mp (keysDistinct_mapPutAll [] es rfl)

/-- Two maps are equal if each key has the same value in them. -/
theorem equal_maps {a b : List (Term × Term)} (same : ∀ q, Option.Rel (· ≐ ·) (mapLookup a q) (mapLookup b q)) :
    Erlang.erlang.«=:=/2» (.map a) (.map b) = .ok (.atom "true") := by
  have equal := map_compareExact_eq_of_lookup a b same
  simp [Erlang.erlang.«=:=/2», equal]

theorem rel_of_eq {a b : Option Term} (same : a = b) : Option.Rel (· ≐ ·) a b := by
  subst same
  cases a with
  | none => exact .none
  | some value => exact .some (compareExact_self value)

theorem lookup_cons (e : Term × Term) (es : List (Term × Term)) (q : Term) :
    mapLookup (e :: es) q = if q ≐ e.1 then some e.2 else mapLookup es q := by
  by_cases same : q ≐ e.1 <;> simp [mapLookup, same]

theorem eq_nil {es : List (Term × Term)} (absent : ∀ q, mapLookup es q = none) : es = [] := by
  cases es with
  | nil => rfl
  | cons e rest => have found := absent e.1; simp [lookup_cons] at found

theorem lookup_none {es : List (Term × Term)} {q : Term} (absent : ∀ e ∈ es, ¬ (q ≐ e.1)) :
    mapLookup es q = none := by
  rw [← Option.not_isSome_iff_eq_none, mapLookup_isSome]
  rintro ⟨e, member, same⟩
  exact absent e member same

theorem lookup_of_mem {es : List (Term × Term)} (distinct : Distinct es) {e : Term × Term} (member : e ∈ es) :
    mapLookup es e.1 = some e.2 := by
  induction es with
  | nil => simp at member
  | cons r rest ih =>
    rw [lookup_cons]
    rcases List.mem_cons.mp member with rfl | member
    · simp
    · have apart := (List.pairwise_cons.mp distinct).1 e member
      have other : ¬ (e.1 ≐ r.1) := fun same => apart (compareExact_eq_symm same)
      rw [ite_eq_right other]
      exact ih (List.pairwise_cons.mp distinct).2 member

/-- A key that has a value is the key of an entry. -/
theorem mem_of_lookup {es : List (Term × Term)} {q v : Term} (found : mapLookup es q = some v) :
    ∃ e ∈ es, q ≐ e.1 ∧ e.2 = v := by
  induction es with
  | nil => simp [mapLookup] at found
  | cons r rest ih =>
    rw [lookup_cons] at found
    by_cases same : q ≐ r.1
    · simp only [same, ite_true, Option.some.injEq] at found
      exact ⟨r, by simp, same, found⟩
    · rw [ite_eq_right same] at found
      obtain ⟨e, member, rest⟩ := ih found
      exact ⟨e, by simp [member], rest⟩

theorem lookup_putAll {es : List (Term × Term)} (distinct : Distinct es) (q : Term) :
    mapLookup (mapPutAll [] es) q = mapLookup es q := by
  rw [mapLookup_mapPutAll, mapLookup_reverse es ((keysDistinct_iff es).mpr distinct)]
  cases mapLookup es q <;> rfl

/-- Keeps each entry for which `f` has a value, and puts that value into it. -/
def collect (f : Term × Term → Option Term) (es : List (Term × Term)) : List (Term × Term) :=
  es.filterMap fun e => (f e).map (e.1, ·)

theorem mem_collect {f : Term × Term → Option Term} {es : List (Term × Term)} {e : Term × Term}
    (member : e ∈ collect f es) : ∃ r ∈ es, r.1 = e.1 ∧ f r = some e.2 := by
  obtain ⟨r, there, made⟩ := List.mem_filterMap.mp member
  obtain ⟨v, value, rfl⟩ := Option.map_eq_some_iff.mp made
  exact ⟨r, there, rfl, value⟩

theorem distinct_collect (f : Term × Term → Option Term) {es : List (Term × Term)} (distinct : Distinct es) :
    Distinct (collect f es) := by
  induction es with
  | nil => simp [collect]
  | cons r rest ih =>
    obtain ⟨apart, distinct⟩ := List.pairwise_cons.mp distinct
    cases value : f r with
    | none => simpa [collect, value] using ih distinct
    | some v =>
      have shape : collect f (r :: rest) = (r.1, v) :: collect f rest := by simp [collect, value]
      rw [shape]
      refine List.pairwise_cons.mpr ⟨fun e member => ?_, ih distinct⟩
      obtain ⟨s, there, same, -⟩ := mem_collect member
      rw [← same]
      exact apart s there

/-- `f` can use the key only if it returns the same result for equal keys. -/
theorem lookup_collect (f : Term × Term → Option Term) {es : List (Term × Term)} (distinct : Distinct es) (q : Term)
    (respects : ∀ k v, q ≐ k → f (k, v) = f (q, v)) :
    mapLookup (collect f es) q = (mapLookup es q).bind fun v => f (q, v) := by
  induction es with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨apart, distinct⟩ := List.pairwise_cons.mp distinct
    have rest_eq := ih distinct
    rw [lookup_cons]
    by_cases same : q ≐ r.1
    · have none : mapLookup (collect f rest) q = none := lookup_none fun e member hit => by
        obtain ⟨s, there, key, -⟩ := mem_collect member
        rw [← key] at hit
        exact apart s there (compareExact_eq_trans (compareExact_eq_symm same) hit)
      have value := respects r.1 r.2 same
      cases made : f r <;> simp_all [collect, mapLookup]
    · cases made : f r <;> simp_all [collect, mapLookup]

/-- The entries that a comprehension over a map puts into a new map. -/
theorem lookup_collected (f : Term × Term → Option Term) (es : List (Term × Term)) (q : Term)
    (respects : ∀ k v, q ≐ k → f (k, v) = f (q, v)) :
    mapLookup (mapPutAll [] (collect f (mapEntries es))) q = (mapLookup es q).bind fun v => f (q, v) := by
  have distinct : Distinct (mapEntries es) := mapEntries_distinct es
  rw [lookup_putAll (distinct_collect f distinct), lookup_collect f distinct q respects, mapLookup_mapEntries]

/-! The number of the entries. -/

theorem length_put (k v : Term) (es : List (Term × Term)) :
    (mapPut k v es).length = es.length + if (mapLookup es k).isSome then 0 else 1 := by
  induction es with
  | nil => simp [mapPut, mapLookup]
  | cons r rest ih =>
    rw [lookup_cons]
    by_cases same : k ≐ r.1
    · simp [mapPut, same]
    · simp only [mapPut, equalExact_eq_decide, same, decide_false, Bool.false_eq_true, ite_false, List.length_cons, ih]
      omega

theorem length_putAll_le (ps es : List (Term × Term)) :
    (mapPutAll es ps).length ≤ es.length + ps.length := by
  induction ps generalizing es with
  | nil => simp [mapPutAll]
  | cons p ps ih =>
    have step := ih (mapPut p.1 p.2 es)
    rw [length_put] at step
    simp only [mapPutAll, List.foldl_cons, List.length_cons] at step ⊢
    split at step <;> omega

/-- If no entry replaces another entry, then the keys are distinct. -/
theorem distinct_of_length (ps es : List (Term × Term))
    (length : (mapPutAll es ps).length = es.length + ps.length) :
    Distinct ps ∧ ∀ p ∈ ps, mapLookup es p.1 = none := by
  induction ps generalizing es with
  | nil => simp
  | cons p ps ih =>
    have bound := length_putAll_le ps (mapPut p.1 p.2 es)
    have size := length_put p.1 p.2 es
    simp only [mapPutAll, List.foldl_cons, List.length_cons] at length bound
    have absent : mapLookup es p.1 = none := by
      cases found : mapLookup es p.1 with
      | none => rfl
      | some => simp [found] at size; omega
    simp only [absent, Option.isSome_none, Bool.false_eq_true, ite_false] at size
    obtain ⟨distinct, free⟩ := ih (mapPut p.1 p.2 es) (by simp only [mapPutAll]; omega)
    have apart (r : Term × Term) (member : r ∈ ps) : ¬ (r.1 ≐ p.1) ∧ mapLookup es r.1 = none := by
      have none := free r member
      rw [mapLookup_mapPut] at none
      by_cases same : r.1 ≐ p.1
      · simp [same] at none
      · exact ⟨same, by simpa [same] using none⟩
    refine ⟨List.pairwise_cons.mpr ⟨fun r member same => (apart r member).1 (compareExact_eq_symm same), distinct⟩, ?_⟩
    intro r member
    rcases List.mem_cons.mp member with rfl | member
    · exact absent
    · exact (apart r member).2

theorem length_le_of_lookup {a b : List (Term × Term)} (distinct : Distinct a)
    (there : ∀ e ∈ a, (mapLookup b e.1).isSome) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨apart, distinct⟩ := List.pairwise_cons.mp distinct
    have smaller : (b.filter fun r => !decide (e.1 ≐ r.1)).length < b.length := by
      obtain ⟨r, member, same⟩ := (mapLookup_isSome b e.1).mp (there e (by simp))
      exact List.length_filter_lt_length_iff_exists.mpr ⟨r, member, by simp [same]⟩
    have bound := ih (b := b.filter fun r => !decide (e.1 ≐ r.1)) distinct fun r member => by
      rw [mapLookup_filter]
      have other : ¬ (r.1 ≐ e.1) := fun same => apart r member (compareExact_eq_symm same)
      rw [ite_eq_right other]
      exact there r (by simp [member])
    simp only [List.length_cons]
    omega

theorem length_entries {es : List (Term × Term)} (distinct : Distinct es) : (mapEntries es).length = es.length := by
  have shown : Distinct (mapEntries es) := mapEntries_distinct es
  refine Nat.le_antisymm (length_le_of_lookup shown fun e member => ?_) (length_le_of_lookup distinct fun e member => ?_)
  · rw [mapLookup_of_mem_mapEntries member]; rfl
  · rw [mapLookup_mapEntries, lookup_of_mem distinct member]; rfl

theorem size_distinct {es : List (Term × Term)} (distinct : Distinct es) :
    Erlang.erlang.«map_size/1» (.map es) = .ok (.integer es.length) := by
  have kept : ∀ (es : List (Term × Term)), Distinct es → ∀ seen : List Term,
      (∀ e ∈ es, ∀ s ∈ seen, ¬ (e.1 ≐ s) ∧ ¬ (s ≐ e.1)) →
      (List.eraseDupsBy.loop (fun a b => equalExact (fuel a b) a b) (es.map Prod.fst) seen).length =
        es.length + seen.length := by
    intro es distinct
    induction es with
    | nil => intro seen _; simp [List.eraseDupsBy.loop]
    | cons e rest ih =>
      intro seen new
      obtain ⟨apart, distinct⟩ := List.pairwise_cons.mp distinct
      have fresh : seen.any (fun s => equalExact (fuel e.1 s) e.1 s) = Bool.false := by
        simp only [List.any_eq_false, equalExact_eq_decide, decide_eq_true_eq]
        exact fun s member => (new e (by simp) s member).1
      simp only [List.map_cons, List.eraseDupsBy.loop, fresh]
      rw [ih distinct]
      · simp; omega
      · intro r member s there
        rcases List.mem_cons.mp there with rfl | there
        · exact ⟨fun same => apart r member (compareExact_eq_symm same), apart r member⟩
        · exact new r (by simp [member]) s there
  have size := kept es distinct [] (by simp)
  simp only [Erlang.erlang.«map_size/1», List.eraseDupsBy, size]
  simp

theorem length_putAll {es : List (Term × Term)} (distinct : Distinct es) : (mapPutAll [] es).length = es.length := by
  refine Nat.le_antisymm (by simpa using length_putAll_le es [])
    (length_le_of_lookup distinct fun e member => ?_)
  rw [lookup_putAll distinct, lookup_of_mem distinct member]
  rfl

end Elixir.Shoddy.MapsLawsTest
