module

public import ListUniq
public import ListEnum
public import Elixir.Shoddy.ListsLawsTest

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang

theorem uniq_list (depth : Nat) (xs : List Term) :
    Elixir.Enum.«uniq/1» (table (depth + 1)) (.list xs) = .ok (.list (uniq (fun _ => false) xs)) := by
  have loop (entries : List (Term × Term))
      (marked : ∀ key value, Term.mapLookup entries key = some value → value = .atom "true") :
      Elixir.Enum.«uniq_list/3» (table (depth + 1)) (.list xs) (.map entries)
        (.function false "Elixir.Enum" "-uniq/1-fun-0-" 1 #[]) = .ok (.list (uniq (has entries) xs)) := by
    induction xs generalizing entries with
    | nil => rfl
    | cons x xs ih =>
      have next := ih (Term.mapPut x (.atom "true") entries) (by
        intro key value
        rw [lookup_put]
        split
        · simpa using Eq.symm
        · exact marked key value)
      rw [has_put] at next
      cases found : Term.mapLookup entries x with
      | none =>
        simp [Elixir.Enum.«uniq_list/3», Elixir.Enum.«-uniq/1-fun-0-/1», Term.getMapKeys_single, found, uniq, has,
          Erlang.maps.«put/3»] at next ⊢
        simp [next]
      | some value =>
        obtain rfl := marked x value found
        simp [Elixir.Enum.«uniq_list/3», Elixir.Enum.«-uniq/1-fun-0-/1», Term.getMapKeys_single, found, uniq, has,
          ih entries marked]
  have start := loop [] (by simp [Term.mapLookup])
  simp [Elixir.Enum.«uniq/1», Elixir.Enum.«uniq_by/2», start, show has [] = fun _ => false from rfl]

theorem filter_list (d : Dispatcher) (fn : Term) (test : Term → Bool) (xs : List Term)
    (decides : Decides d fn test xs) :
    Elixir.Enum.«filter/2» d (.list xs) fn = .ok (.list (xs.filter test)) := by
  have loop : Elixir.Enum.«filter_list/2» d (.list xs) fn = .ok (.list (xs.filter test)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have rest := ih fun y member => decides y (.tail _ member)
      have first := decides x (.head _)
      cases kept : test x <;> simp_all [Elixir.Enum.«filter_list/2»]
  simp [Elixir.Enum.«filter/2», loop]

theorem all_list (d : Dispatcher) (fn : Term) (test : Term → Bool) (xs : List Term)
    (decides : Decides d fn test xs) :
    Elixir.Enum.«all?/2» d (.list xs) fn = .ok (bool (xs.all test)) := by
  have loop : Elixir.Enum.«predicate_list/3» d (.list xs) (.atom "true") fn = .ok (bool (xs.all test)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have rest := ih fun y member => decides y (.tail _ member)
      have first := decides x (.head _)
      cases kept : test x <;> simp_all [Elixir.Enum.«predicate_list/3», «==/2», «not/1»]
  simp [Elixir.Enum.«all?/2», loop]

theorem reverse_list (d : Dispatcher) (xs : List Term) :
    Elixir.Enum.«reverse/1» d (.list xs) = .ok (.list xs.reverse) := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, xs⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · have turned := Erlang.lists.«reverse/2_lists» (z :: xs) [y, x]
    simp [Elixir.Enum.«reverse/1»] at turned ⊢
    exact turned

/-- `Enum.reduce/3` is a fold, if the function agrees with `step` on each state. -/
theorem reduce_list {State : Type} (d : Dispatcher) (fn : Term) (encode : State → Term)
    (step : State → Term → State) (xs : List Term) (state : State)
    (arity : «is_function/2» fn (.integer 2) = .ok (.atom "true"))
    (steps : ∀ x ∈ xs, ∀ state, d.pure fn #[x, encode state] = .ok (encode (step state x))) :
    Elixir.Enum.«reduce/3» d (.list xs) (encode state) fn = .ok (encode (xs.foldl step state)) := by
  have loop : Elixir.Enum.«-reduce/3-lists^foldl/2-/3» d (.list xs) (encode state) fn =
      .ok (encode (xs.foldl step state)) := by
    induction xs generalizing state with
    | nil => simp [Elixir.Enum.«-reduce/3-lists^foldl/2-/3», arity]
    | cons x xs ih =>
      have rest := ih (step state x) fun y member => steps y (.tail _ member)
      simp [Elixir.Enum.«-reduce/3-lists^foldl/2-/3», steps x (.head _) state, rest]
  simp [Elixir.Enum.«reduce/3», loop]

/-- A `MapSet` whose elements are the keys of the entries. -/
def mapSet (entries : List (Term × Term)) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.MapSet"), (.atom "map", .map entries)]

/-- The entries without the key. -/
def erase (key : Term) (entries : List (Term × Term)) : List (Term × Term) :=
  entries.filter fun entry => !Term.equalExact (Term.fuel key entry.1) key entry.1

theorem has_erase (entries : List (Term × Term)) (key other : Term) :
    has (erase key entries) other = (has entries other && !decide (Same other key)) := by
  have found := Term.mapLookup_filter entries key other
  simp only [← Term.equalExact_eq_decide] at found
  rw [has, erase, found]
  by_cases same : Same other key
  · have equal := same
    simp only [Same] at equal
    simp [same, equal]
  · have equal := same
    simp only [Same] at equal
    simp [same, equal, has]

theorem set_member (entries : List (Term × Term)) (x : Term) :
    Elixir.MapSet.«member?/2» (mapSet entries) x = .ok (bool (has entries x)) := by
  cases found : has entries x <;>
    simp [has] at found <;> simp [Elixir.MapSet.«member?/2», mapSet, Term.getMapKeys, Erlang.sets.«is_element/2», found]

theorem set_put (entries : List (Term × Term)) (x : Term) :
    Elixir.MapSet.«put/2» (mapSet entries) x = .ok (mapSet (Term.mapPut x .nil entries)) := by
  simp [Elixir.MapSet.«put/2», mapSet, Term.getMapKeys, Erlang.sets.«add_element/2», Erlang.maps.«update/3», Term.mapPut]

theorem set_delete (entries : List (Term × Term)) (x : Term) :
    Elixir.MapSet.«delete/2» (mapSet entries) x = .ok (mapSet (erase x entries)) := by
  simp [Elixir.MapSet.«delete/2», mapSet, erase, Term.getMapKeys, Erlang.sets.«del_element/2», Erlang.maps.«update/3», Term.mapPut]

/-- One step of the first pass of `duplicates/1`. -/
def markStep (state : List (Term × Term) × List (Term × Term)) (x : Term) : List (Term × Term) × List (Term × Term) :=
  if has state.1 x then (state.1, Term.mapPut x .nil state.2) else (Term.mapPut x .nil state.1, state.2)

/-- One step of the second pass of `duplicates/1`. -/
def takeStep (state : List Term × List (Term × Term)) (x : Term) : List Term × List (Term × Term) :=
  if has state.2 x then (x :: state.1, erase x state.2) else state

theorem marked (xs : List Term) (state : List (Term × Term) × List (Term × Term)) (y : Term) :
    has (xs.foldl markStep state).2 y =
      (has state.2 y || (has state.1 y && decide (0 < xs.countP fun x => decide (Same x y))) ||
        decide (1 < xs.countP fun x => decide (Same x y))) := by
  induction xs generalizing state with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.countP_cons]
    unfold markStep
    generalize (xs.countP fun x => decide (Same x y)) = count
    by_cases same : Same y x
    · have equal := has_respects state.1 same
      cases found : has state.1 x <;>
        simp [found, has_put, same, same.symm, equal]
      omega
    · have different : ¬ Same x y := fun other => same other.symm
      cases found : has state.1 x <;> simp [has_put, same, different]

theorem taken (xs : List Term) {seen test : Term → Bool} (respects : Respects test) (result : List Term)
    (pending : List (Term × Term)) (rest : ∀ y, has pending y = (test y && !seen y)) :
    (xs.foldl takeStep (result, pending)).1 = ((uniq seen xs).filter test).reverse ++ result := by
  induction xs generalizing seen result pending with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    have step : takeStep (result, pending) x = if has pending x then (x :: result, erase x pending) else (result, pending) := rfl
    rw [step]
    unfold uniq
    have first := rest x
    cases old : seen x <;> cases kept : test x <;> simp [old, kept] at first <;> simp [first, kept]
    · refine ih result pending fun y => ?_
      rw [rest]
      by_cases same : Same y x
      · simp [respects same, kept]
      · simp [same]
    · have others : ∀ y, has (erase x pending) y = (test y && !(seen y || decide (Same y x))) := by
        intro y
        rw [has_erase, rest]
        cases test y <;> cases seen y <;> simp
      simpa using ih (x :: result) (erase x pending) others
    · exact ih result pending rest
    · exact ih result pending rest

theorem empty_set : Term.map [(.atom "__struct__", .atom "Elixir.MapSet"), (.atom "map", .map [])] = mapSet [] := rfl

theorem duplicates_list (depth : Nat) (xs : List Term) :
    Elixir.Shoddy.Lists.«duplicates/1» (table (depth + 1)) (.list xs) = .ok (.list (repeated xs)) := by
  let marks := xs.foldl markStep ([], [])
  let takes := xs.foldl takeStep ([], marks.2)
  have first : Elixir.Enum.«reduce/3» (table (depth + 1)) (.list xs) (.tuple #[mapSet [], mapSet []])
      (.function false "Elixir.Shoddy.Lists" "-duplicates/1-fun-0-" 2 #[]) =
        .ok (.tuple #[mapSet marks.1, mapSet marks.2]) :=
    reduce_list _ _ (fun state => .tuple #[mapSet state.1, mapSet state.2]) markStep xs ([], []) rfl
      (fun x _ state => by
        cases found : has state.1 x <;>
          simp [Elixir.Shoddy.Lists.«-duplicates/1-fun-0-/2», set_member, set_put, markStep, found])
  have second : Elixir.Enum.«reduce/3» (table (depth + 1)) (.list xs) (.tuple #[.nil, mapSet marks.2])
      (.function false "Elixir.Shoddy.Lists" "-duplicates/1-fun-1-" 2 #[]) =
        .ok (.tuple #[.list takes.1, mapSet takes.2]) :=
    reduce_list _ _ (fun state => .tuple #[.list state.1, mapSet state.2]) takeStep xs ([], marks.2) rfl
      (fun x _ state => by
        cases found : has state.2 x <;>
          simp [Elixir.Shoddy.Lists.«-duplicates/1-fun-1-/2», set_member, set_delete, takeStep, found])
  have respects : Respects fun x => decide (1 < xs.countP fun y => decide (Same y x)) :=
    fun same => by simp [same.right]
  have result : takes.1 = (repeated xs).reverse := by
    simpa [repeated] using taken xs (seen := fun _ => false) respects [] marks.2
      (fun y => by simp [marks, marked, show has [] = fun _ => false from rfl])
  simp [Elixir.Shoddy.Lists.«duplicates/1», empty_set, first, second, result, reverse_list]

theorem scan_list (full xs : List Term) (entries : List (Term × Term)) (remaining : Nat)
    (rest : Distinct full ↔ Distinct xs ∧ ∀ x ∈ xs, has entries x = false) :
    Elixir.Shoddy.Lists.«scan/4» (.list xs) (.map entries) (.integer remaining) (.list full) =
      .ok (bool (!decide (Distinct full))) := by
  induction xs generalizing entries remaining with
  | nil =>
    have distinct : Distinct full := rest.mpr (by simp [Distinct])
    simp [Elixir.Shoddy.Lists.«scan/4», distinct]
  | cons x xs ih =>
    cases remaining with
    | zero =>
      have size := size_of_pairs (full.map (·, .nil))
      have total := full_size (full.map (·, .nil))
      simp only [List.map_map, List.length_map, Function.comp_def, List.map_id'] at size total
      simp [Elixir.Shoddy.Lists.«scan/4», Erlang.maps.«from_keys/2», size]
      by_cases distinct : Distinct full <;> simp [distinct, total, Int.natCast_inj]
    | succ remaining =>
      have positive : ((remaining + 1 : Nat) : Int) ≠ 0 := by omega
      cases found : has entries x
      · have next := ih (Term.mapPut x .nil entries) remaining (by
          rw [rest, has_put]
          simp only [Distinct, List.pairwise_cons, List.forall_mem_cons, found, Bool.or_eq_false_iff,
            decide_eq_false_iff_not, true_and]
          constructor
          · exact fun ⟨⟨apart, distinct⟩, unseen⟩ => ⟨distinct, fun y member => ⟨unseen y member, apart y member⟩⟩
          · exact fun ⟨distinct, others⟩ =>
              ⟨⟨fun y member => (others y member).2, distinct⟩, fun y member => (others y member).1⟩)
        simp only [has, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at found
        simp only [Elixir.Shoddy.Lists.«scan/4»]
        simp [«is_map_key/2», found, Erlang.maps.«put/3», next]
      · have distinct : ¬ Distinct full := by simp [rest, found]
        simp only [has] at found
        simp only [Elixir.Shoddy.Lists.«scan/4»]
        simp [«is_map_key/2», found, distinct]

theorem has_duplicates_list (xs : List Term) :
    Elixir.Shoddy.Lists.«has_duplicates?/1» (.list xs) = .ok (bool (!decide (Distinct xs))) := by
  have scanned := scan_list xs xs [] 1024 (by simp [show has [] = fun _ => false from rfl])
  simp at scanned
  simp [Elixir.Shoddy.Lists.«has_duplicates?/1», scanned]

/-- One step of `group_by_in_order/2`. -/
def groupStep (f : Term → Term) (state : List Term × List (Term × Term)) (x : Term) :
    List Term × List (Term × Term) :=
  match Term.mapLookup state.2 (f x) with
  | some elements => (state.1, Term.mapPut (f x) (.cons x elements) state.2)
  | none => (f x :: state.1, Term.mapPut (f x) (.list [x]) state.2)

/-- The elements that have the key. -/
def group (f : Term → Term) (key : Term) (xs : List Term) : List Term := xs.filter fun x => decide (Same (f x) key)

theorem group_same {f : Term → Term} {a b : Term} (same : Same a b) (xs : List Term) : group f a xs = group f b xs := by
  simp [group, same.right]

/-- The entries of `group_by_in_order/2`, which are in reverse order. -/
def groups (f : Term → Term) (xs : List Term) (key : Term) : Option Term :=
  if group f key xs = [] then none else some (.list (group f key xs).reverse)

theorem grouped (f : Term → Term) (xs before : List Term) (state : List Term × List (Term × Term))
    (held : ∀ key, Term.mapLookup state.2 key = groups f before key) :
    (xs.foldl (groupStep f) state).1 = (uniq (has state.2) (xs.map f)).reverse ++ state.1 ∧
      ∀ key, Term.mapLookup (xs.foldl (groupStep f) state).2 key = groups f (before ++ xs) key := by
  induction xs generalizing before state with
  | nil => simpa [uniq] using held
  | cons x xs ih =>
    have now := held (f x)
    have step : ∃ elements, .cons x elements = Term.list (group f (f x) (before ++ [x])).reverse ∧
        (groupStep f state x).2 = Term.mapPut (f x) (.cons x elements) state.2 ∧
        (groupStep f state x).1 = if has state.2 (f x) then state.1 else f x :: state.1 := by
      by_cases empty : group f (f x) before = []
      · simp only [groups, empty, ite_true] at now
        refine ⟨.nil, ?_, by simp [groupStep, now], by simp [groupStep, now, has]⟩
        simp only [group] at empty ⊢
        simp [empty]
      · simp only [groups, empty, ite_false] at now
        refine ⟨_, ?_, by simp only [groupStep, now]; rfl, by simp [groupStep, now, has]⟩
        simp [group]
    obtain ⟨elements, built, second, first⟩ := step
    have next := ih (before ++ [x]) (groupStep f state x) (by
      intro key
      rw [second, lookup_put]
      by_cases same : Same key (f x)
      · have some : group f key (before ++ [x]) ≠ [] := by simp [group, same.symm]
        simp only [same, ite_true, groups, some, ite_false]
        rw [built, group_same same]
      · have different : ¬ Same (f x) key := fun other => same other.symm
        simp [same, held, groups, group, different])
    rw [List.foldl_cons]
    refine ⟨?_, by simpa using next.2⟩
    rw [next.1, second, has_put, first]
    cases found : has state.2 (f x)
    · simp [uniq, found]
    · have tests : (fun other => has state.2 other || decide (Same other (f x))) = has state.2 := by
        funext other
        by_cases same : Same other (f x)
        · simp [has_respects state.2 same, found]
        · simp [same]
      simp [uniq, found, tests]

theorem group_list (depth : Nat) (fn : Term) (f : Term → Term) (xs : List Term)
    (arity : «is_function/2» fn (.integer 1) = .ok (.atom "true")) (returns : Returns (table depth) fn f xs) :
    Elixir.Shoddy.Lists.«group_by_in_order/2» (table (depth + 1)) (.list xs) fn =
      .ok (.list ((uniq (fun _ => false) (xs.map f)).map fun key => .tuple #[key, .list (group f key xs)])) := by
  let state := xs.foldl (groupStep f) ([], [])
  have folded : Elixir.Enum.«reduce/3» (table (depth + 1)) (.list xs) (.tuple #[.nil, .map []])
      (.function false "Elixir.Shoddy.Lists" "-group_by_in_order/2-fun-0-" 2 #[fn]) =
        .ok (.tuple #[.list state.1, .map state.2]) :=
    reduce_list _ _ (fun state => .tuple #[.list state.1, .map state.2]) (groupStep f) xs ([], []) rfl
      (fun x member state => by
        have called := returns x member
        cases found : Term.mapLookup state.2 (f x) with
        | none =>
          simp [Elixir.Shoddy.Lists.«-group_by_in_order/2-fun-0-/3», called, Term.getMapKeys_single, found, groupStep,
            Erlang.maps.«put/3»]
        | some elements =>
          have there : (state.2.find? fun entry => Term.equalExact (Term.fuel (f x) entry.1) (f x) entry.1).isSome := by
            simp only [Term.mapLookup, Option.map_eq_some_iff] at found
            obtain ⟨entry, found, -⟩ := found
            simp only [found, Option.isSome_some]
          simp only [Term.equalExact_eq_decide] at there
          simp [Elixir.Shoddy.Lists.«-group_by_in_order/2-fun-0-/3», called, Term.getMapKeys_single, found, groupStep,
            Erlang.maps.«update/3», there])
  obtain ⟨first, second⟩ := grouped f xs [] ([], []) (fun key => rfl)
  have keys : state.1.reverse = uniq (fun _ => false) (xs.map f) := by
    simp only [state, first, show has [] = fun _ => false from rfl]
    simp
  have built := map_list (table (depth + 1))
    (.function false "Elixir.Shoddy.Lists" "-group_by_in_order/2-fun-1-" 1 #[.map state.2])
    (fun key => .tuple #[key, .list (group f key xs)]) state.1.reverse rfl (by
      intro key member
      have there : group f key xs ≠ [] := by
        rw [keys] at member
        obtain ⟨x, inside, rfl⟩ := List.mem_map.mp (mem_uniq member)
        exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨inside, by simp⟩)
      have found : Term.mapLookup state.2 key = some (.list (group f key xs).reverse) := by
        simp only [state, second, groups, List.nil_append, there, ite_false]
      simp [Elixir.Shoddy.Lists.«-group_by_in_order/2-fun-1-/2», «map_get/2», found, reverse_list])
  rw [keys] at built
  simp [Elixir.Shoddy.Lists.«group_by_in_order/2», arity, folded, reverse_list, built, keys]

end ListTerms
