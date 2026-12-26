module

public import Order
public import ListSort
public import ListFilter
public import Elixir.Shoddy.ListsLawsTest

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang

/-- The function of a key. -/
def keyFun : Term → Term
  | .tuple ⟨[_, fn]⟩ => fn
  | fn => fn

/-- The larger value of the key comes first. -/
def descending : Term → Bool
  | .tuple ⟨[.atom "desc", _]⟩ => true
  | _ => false

/-- The result of `key_spec!/1`. -/
def spec (key : Term) : Term :=
  .tuple #[.atom (if descending key then "desc" else "asc"), keyFun key, .atom "nil"]

theorem spec_key {d : Dispatcher} {key : Term}
    (accepted : Elixir.Shoddy.ListsLawsTest.«key?/1» key = .ok (.atom "true")) :
    Elixir.Shoddy.Lists.«key_spec!/1» d key = .ok (spec key) := by
  unfold Elixir.Shoddy.ListsLawsTest.«key?/1» at accepted
  split at accepted
  · rename_i order fn
    have none : «is_function/2» (.tuple #[order, fn]) (.integer 1) = .ok (.atom "false") := rfl
    simp only [Lynx.Except.andAlso_eq_true] at accepted
    obtain ⟨known, arity⟩ := accepted
    have orders : order = .atom "asc" ∨ order = .atom "desc" := by
      by_cases first : order = .atom "asc"
      · exact .inl first
      · by_cases second : order = .atom "desc"
        · exact .inr second
        · simp [first, second] at known
    rcases orders with rfl | rfl <;>
      simp [Elixir.Shoddy.Lists.«key_spec!/1», arity, spec, descending, keyFun, «=:=/2», none]
  · cases key <;> simp [«is_function/2»] at accepted
    simp [Elixir.Shoddy.Lists.«key_spec!/1», «is_function/2», accepted, spec, descending, keyFun]

/-- The order of two elements by the value of one key. The argument `value` returns the value of a function. -/
def keyOrder (value : Term → Term → Term) (key a b : Term) : Ordering :=
  let left := value (keyFun key) a
  let right := value (keyFun key) b
  if descending key then Term.compare (Term.fuel right left) right left else Term.compare (Term.fuel left right) left right

/-- The order of two elements by the values of the keys. -/
def rank (value : Term → Term → Term) : List Term → Term → Term → Ordering
  | [] => fun _ _ => .eq
  | key :: keys => compareLex (keyOrder value key) (rank value keys)

instance (value : Term → Term → Term) (key : Term) : Std.TransCmp (keyOrder value key) where
  eq_swap := by
    intro a b
    unfold keyOrder
    split <;> exact Term.compare_swap _ _
  isLE_trans := by
    intro a b c first second
    cases down : descending key <;> simp only [keyOrder, down] at first second ⊢
    · exact Term.compare_isLE_trans first second
    · exact Term.compare_isLE_trans second first

instance rank_order (value : Term → Term → Term) : (keys : List Term) → Std.TransCmp (rank value keys)
  | [] => { eq_swap := rfl, isLE_trans := fun _ _ => rfl }
  | _ :: keys =>
    have := rank_order value keys
    inferInstanceAs (Std.TransCmp (compareLex _ _))

/-- The sort can put the first element before the second element. -/
def fits (value : Term → Term → Term) (keys : List Term) (a b : Term) : Bool := (rank value keys a b).isLE

theorem fits_order (value : Term → Term → Term) (keys : List Term) : Preorder (fits value keys) where
  trans first second := Std.TransCmp.isLE_trans first second
  total {a b} first := by
    have swap := Std.OrientedCmp.eq_swap (cmp := rank value keys) (a := b) (b := a)
    unfold fits at *
    rw [swap]
    cases order : rank value keys a b <;> simp_all

theorem tied_fits (value : Term → Term → Term) (keys : List Term) (a b : Term) :
    tied (fits value keys) a b = decide (rank value keys b a = .eq) := by
  have swap := Std.OrientedCmp.eq_swap (cmp := rank value keys) (a := a) (b := b)
  unfold tied fits
  rw [swap]
  cases rank value keys b a <;> rfl

theorem compare_left {a b c : Term} (equal : Term.compare (Term.fuel a b) a b = .eq) :
    Term.compare (Term.fuel a c) a c = Term.compare (Term.fuel b c) b c := by
  cases order : Term.compare (Term.fuel b c) b c with
  | lt => exact Term.compare_lt_of_isLE_of_lt (by simp [equal]) order
  | eq => exact Term.compare_eq_trans equal order
  | gt => exact Term.compare_gt_of_eq_of_gt equal order

theorem compare_same {a b c d : Term} (first : Same a c) (second : Same b d) :
    Term.compare (Term.fuel a b) a b = Term.compare (Term.fuel c d) c d := by
  have first := Term.compare_eq_of_compareExact_eq _ _ first
  have second := Term.compare_eq_of_compareExact_eq _ _ second
  rw [compare_left first, Term.compare_swap c b, compare_left second, ← Term.compare_swap]

theorem keyOrder_same {f g : Term → Term → Term} {key a b : Term} (first : Same (f (keyFun key) a) (g (keyFun key) a))
    (second : Same (f (keyFun key) b) (g (keyFun key) b)) : keyOrder f key a b = keyOrder g key a b := by
  simp only [keyOrder, compare_same first second, compare_same second first]

theorem rank_same {f g : Term → Term → Term} {keys : List Term} {a b : Term}
    (first : ∀ key ∈ keys, Same (f (keyFun key) a) (g (keyFun key) a))
    (second : ∀ key ∈ keys, Same (f (keyFun key) b) (g (keyFun key) b)) : rank f keys a b = rank g keys a b := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    simp only [rank, compareLex, keyOrder_same (first key (.head _)) (second key (.head _)),
      ih (fun key member => first key (.tail _ member)) (fun key member => second key (.tail _ member))]

/-- The values of the keys of an element, as a list. -/
def values (value : Term → Term → Term) (keys : List Term) (x : Term) : Term :=
  .list (keys.map fun key => value (keyFun key) x)

theorem values_same {f g : Term → Term → Term} {keys : List Term} {x : Term}
    (same : Same (values f keys x) (values g keys x)) : ∀ key ∈ keys, Same (f (keyFun key) x) (g (keyFun key) x) := by
  have all := same_list.mp same
  induction keys with
  | nil => simp
  | cons key keys ih =>
    intro other member
    rcases List.mem_cons.mp member with rfl | member
    · exact all.1
    · exact ih (same_list.mpr all.2) all.2 other member

theorem compare_values_list (d : Dispatcher) (value : Term → Term → Term) (keys : List Term) (a b : Term) :
    Elixir.Shoddy.Lists.«compare_values/3» d (values value keys a) (values value keys b) (.list (keys.map spec)) =
      .ok (orderTerm (rank value keys a b)) := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    have swap := Term.compare_swap (value (keyFun key) b) (value (keyFun key) a)
    cases down : descending key <;>
      cases order : Term.compare (Term.fuel (value (keyFun key) a) (value (keyFun key) b)) (value (keyFun key) a) (value (keyFun key) b) <;>
      simp [values] at ih <;>
      simp [values, spec, down, Elixir.Shoddy.Lists.«compare_values/3», compare_plain, rank, compareLex, keyOrder, order, swap, orderTerm, ih]

/-- The value that a function returns for an element at a call depth. -/
abbrev valueAt (depth : Nat) (fn x : Term) : Term := result (table depth) fn x

/-- The function of each key returns for each element. -/
def Answers (depth : Nat) (keys xs : List Term) : Prop :=
  ∀ x ∈ xs, ∀ key ∈ keys, (table depth).pure (keyFun key) #[x] = .ok (valueAt depth (keyFun key) x)

/-- `key?/1` accepts each key. -/
def Accepted (keys : List Term) : Prop := ∀ key ∈ keys, Elixir.Shoddy.ListsLawsTest.«key?/1» key = .ok (.atom "true")

theorem specs_list (depth : Nat) {keys : List Term} (accepted : Accepted keys) :
    Elixir.Enum.«map/2» (table (depth + 1)) (.list keys) (.function false "Elixir.Shoddy.Lists" "key_spec!" 1 #[]) =
      .ok (.list (keys.map spec)) :=
  map_list _ _ spec keys rfl fun key member => by
    rw [Erlang.program.«Elixir.Shoddy.Lists:key_spec!/1».pure]
    exact spec_key (accepted key member)

theorem key_values_list (depth : Nat) (x : Term) {keys : List Term}
    (answers : ∀ key ∈ keys, (table depth).pure (keyFun key) #[x] = .ok (valueAt depth (keyFun key) x)) :
    Elixir.Shoddy.Lists.«key_values/2» (table (depth + 1)) x (.list (keys.map spec)) =
      .ok (values (valueAt depth) keys x) := by
  let read : Term → Term
    | .tuple ⟨[_, fn, _]⟩ => valueAt depth fn x
    | _ => .nil
  have mapped := map_list (table (depth + 1)) (.function false "Elixir.Shoddy.Lists" "-key_values/2-fun-0-" 1 #[x])
    read (keys.map spec) rfl (fun value member => by
      obtain ⟨key, inside, rfl⟩ := List.mem_map.mp member
      have called := answers key inside
      simpa [Elixir.Shoddy.Lists.«-key_values/2-fun-0-/2», spec, read] using called)
  simp only [List.map_map] at mapped
  simp only [Elixir.Shoddy.Lists.«key_values/2», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  exact mapped

theorem compare_by_keys_list (depth : Nat) {keys : List Term} (some : keys ≠ []) (accepted : Accepted keys) {a b : Term}
    (first : ∀ key ∈ keys, (table depth).pure (keyFun key) #[a] = .ok (valueAt depth (keyFun key) a))
    (second : ∀ key ∈ keys, (table depth).pure (keyFun key) #[b] = .ok (valueAt depth (keyFun key) b)) :
    Elixir.Shoddy.Lists.«compare_by_keys/3» (table (depth + 1)) a b (.list keys) =
      .ok (orderTerm (rank (valueAt depth) keys a b)) := by
  have specs := specs_list depth accepted
  obtain ⟨key, keys, rfl⟩ := List.exists_cons_of_ne_nil some
  simp only [Elixir.Shoddy.Lists.«compare_by_keys/3», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, specs,
    key_values_list depth _ first, key_values_list depth _ second, compare_values_list]

/-- The function that `sort_by_keys/2` gives to `lists:sort/2`. -/
def sorter (keys : List Term) : Term :=
  .function false "Elixir.List" "-keysort_fun/2-fun-0-" 2
    #[.integer 2, .function false "Elixir.Shoddy.Lists" "-sort_by_keys/2-fun-0-" 2 #[.list (keys.map spec)]]

theorem sorter_compares (value : Term → Term → Term) (keys : List Term) (depth : Nat) (deep : 2 ≤ depth) :
    Compares (table depth) (sorter keys) (fun x => .tuple #[x, values value keys x]) (fits value keys) := by
  obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
  intro a b
  have compared := compare_values_list (table depth) value keys a b
  cases order : rank value keys a b <;> rw [order] at compared <;>
    simp [sorter, Elixir.List.«-keysort_fun/2-fun-0-/4», Elixir.Shoddy.Lists.«-sort_by_keys/2-fun-0-/3», compared,
      «element/2», fits, order, orderTerm, «/=/2»]

theorem sort_by_keys_list (depth : Nat) {keys xs : List Term} (some : keys ≠ []) (accepted : Accepted keys)
    (answers : Answers depth keys xs) (deep : 3 * xs.length ≤ depth) :
    ∃ ys, Elixir.Shoddy.Lists.«sort_by_keys/2» (table (depth + 3)) (.list xs) (.list keys) = .ok (.list ys) ∧
      Ordered (fits (valueAt depth) keys) ys ∧ Stable (fits (valueAt depth) keys) ys xs := by
  have specs := specs_list (depth + 2) accepted
  let pair (x : Term) : Term := .tuple #[x, values (valueAt depth) keys x]
  have paired := map_list (table (depth + 3))
    (.function false "Elixir.Enum" "-sort_by/3-fun-3-" 1
      #[.function false "Elixir.Shoddy.Lists" "-sort_by_keys/2-fun-1-" 1 #[.list (keys.map spec)]]) pair xs rfl
    (fun x member => by
      have called := key_values_list depth x (answers x member)
      simp [Elixir.Enum.«-sort_by/3-fun-3-/2», Elixir.Shoddy.Lists.«-sort_by_keys/2-fun-1-/2», called, pair])
  obtain ⟨ys, sorted, ordered, stable⟩ := sort_list (encode := pair) (fits_order (valueAt depth) keys) 2
    (sorter_compares (valueAt depth) keys) rfl xs (depth + 3) (by omega)
  refine ⟨ys, ?_, ordered, stable⟩
  let first : Term → Term
    | .tuple ⟨[x, _]⟩ => x
    | _ => .nil
  have unpaired := map_list (table (depth + 3)) (.function false "Elixir.Enum" "-sort_by/3-fun-2-" 1 #[]) first
    (ys.map pair) rfl (fun value member => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp member
      simp [Elixir.Enum.«-sort_by/3-fun-2-/1», «element/2», pair, first])
  have same : first ∘ pair = id := rfl
  rw [List.map_map, same, List.map_id] at unpaired
  obtain ⟨key, keys, rfl⟩ := List.exists_cons_of_ne_nil some
  simp only [encoded, sorter] at sorted
  simp at specs paired sorted
  simp [Elixir.Shoddy.Lists.«sort_by_keys/2», specs, Elixir.Enum.«sort_by/3», paired, Elixir.List.«keysort/3»,
    Elixir.List.«keysort_fun/2», «is_function/2», sorted, unpaired]

theorem key_answer (key : Term) : Elixir.Shoddy.ListsLawsTest.«key?/1» key = .ok (.atom "true") ∨
    Elixir.Shoddy.ListsLawsTest.«key?/1» key = .ok (.atom "false") := by
  have test (fn : Term) : «is_function/2» fn (.integer 1) = .ok (.atom "true") ∨ «is_function/2» fn (.integer 1) = .ok (.atom "false") := by
    cases fn <;> simp [«is_function/2»]
    rename_i arity _
    exact Decidable.em _
  unfold Elixir.Shoddy.ListsLawsTest.«key?/1»
  split
  · rename_i order fn
    by_cases first : order = .atom "asc" <;> by_cases second : order = .atom "desc" <;> simp [first, second, test]
  · exact test _

theorem all_returned {depth : Nat} {value : Term} (listed : «is_list/1» value = .ok (.atom "true"))
    (returned : Elixir.Enum.«all?/2» (table depth) value (.function false "Elixir.Shoddy.ListsLawsTest" "key?" 1 #[]) =
      .ok (.atom "true")) : ∃ keys, value = .list keys ∧ Accepted keys := by
  have shape (value : Term) (returned : Elixir.Enum.«predicate_list/3» (table depth) value (.atom "true")
      (.function false "Elixir.Shoddy.ListsLawsTest" "key?" 1 #[]) = .ok (.atom "true")) :
      ∃ keys, value = .list keys ∧ Accepted keys := by
    induction value using Lynx.Term.induct <;> rw [Elixir.Enum.«predicate_list/3».eq_def] at returned
    case nil => exact ⟨[], rfl, by simp [Accepted]⟩
    case cons head tail _ ih =>
      simp only [Erlang.program.«Elixir.Shoddy.ListsLawsTest:key?/1».pure] at returned
      rcases key_answer head with accepted | rejected
      · simp [accepted] at returned
        obtain ⟨keys, rfl, others⟩ := ih returned
        exact ⟨head :: keys, rfl, fun key member => (List.mem_cons.mp member).elim (fun same => same ▸ accepted) (others key)⟩
      · simp [rejected, «==/2», «not/1»] at returned
    all_goals simp at returned
  simp [Elixir.Enum.«all?/2», listed] at returned
  exact shape value returned

theorem key_fun_term (key : Term) : Elixir.Shoddy.ListsLawsTest.«key_fun/1» key = .ok (keyFun key) := by
  unfold Elixir.Shoddy.ListsLawsTest.«key_fun/1» keyFun
  split <;> simp_all

theorem test_values_returned {depth : Nat} {specs : List Term} {x found : Term}
    (returned : Elixir.Shoddy.ListsLawsTest.«key_values/2» (table (depth + 1)) x (.list specs) = .ok found) :
    found = values (valueAt depth) specs x ∧
      ∀ key ∈ specs, (table depth).pure (keyFun key) #[x] = .ok (valueAt depth (keyFun key) x) := by
  simp only [Elixir.Shoddy.ListsLawsTest.«key_values/2», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind] at returned
  obtain ⟨keys, same, returns, rfl⟩ := map_returned (by simp) returned
  cases list_inj same
  have call (key : Term) : (table (depth + 1)).pure
      (.function false "Elixir.Shoddy.ListsLawsTest" "-key_values/2-fun-0-" 1 #[x]) #[key] =
      (table depth).pure (keyFun key) #[x] := by
    simp [Elixir.Shoddy.ListsLawsTest.«-key_values/2-fun-0-/2», key_fun_term]
  refine ⟨?_, fun key member => ?_⟩
  · refine congrArg Term.list (List.map_congr_left fun key _ => ?_)
    unfold valueAt result
    rw [call]
  · have returned := returns key member
    rw [call] at returned
    simp only [valueAt, result, returned]

/-- What `sortable?/3` tells about the list and the keys. -/
theorem sortable_list {list keys given : Term} {bound : Nat}
    (returned : ∀ depth, bound ≤ depth → Elixir.Shoddy.ListsLawsTest.«sortable?/3» (table depth) list keys given =
      .ok (.atom "true")) :
    ∃ xs specs, list = .list xs ∧ keys = .list specs ∧ specs ≠ [] ∧ Accepted specs ∧
      ∀ depth, bound ≤ depth → Answers depth specs xs ∧
        ∀ x ∈ xs, ∀ key ∈ specs, Same (valueAt depth (keyFun key) x) (valueAt bound (keyFun key) x) := by
  have shape (depth : Nat) (deep : bound ≤ depth) : ∃ xs specs, list = .list xs ∧ keys = .list specs ∧ specs ≠ [] ∧
      Accepted specs ∧ Answers depth specs xs ∧ Same (.list (xs.map (values (valueAt depth) specs))) given := by
    have returned := returned (depth + 2) (by omega)
    simp only [Elixir.Shoddy.ListsLawsTest.«sortable?/3»] at returned
    simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind] at returned
    obtain ⟨checked, first, accepted, returned⟩ := returned
    have listed : «is_list/1» list = .ok (.atom "true") := by
      have either : «is_list/1» list = .ok (.atom "true") ∨ «is_list/1» list = .ok (.atom "false") := by
        cases list <;> simp [«is_list/1»]
      refine either.resolve_right fun other => ?_
      simp only [other, Lynx.Except.andAlso_false] at first
      cases first
      simp at accepted
    simp only [listed, Lynx.Except.andAlso_true] at first
    split at first <;> cases first
    · obtain ⟨specs, shape, accepts⟩ := all_returned (depth := depth + 2) (by simp) accepted
      obtain ⟨xs, rfl, returns, same⟩ := mapped listed (by simpa only [Lynx.Except.bind_eq_ok] using returned)
      rw [shape] at returns same ⊢
      let row := Term.function false "Elixir.Shoddy.ListsLawsTest" "-sortable?/3-fun-0-" 1 #[.list specs]
      have rows (x : Term) (member : x ∈ xs) := test_values_returned (depth := depth) (specs := specs) (x := x)
        (found := result (table (depth + 2)) row x) (by
          have returned := returns x member
          simpa [Elixir.Shoddy.ListsLawsTest.«-sortable?/3-fun-0-/2»] using returned)
      refine ⟨xs, specs, rfl, rfl, ?_, accepts, fun x member => (rows x member).2, ?_⟩
      · rintro rfl
        cases shape
      · rwa [List.map_congr_left fun x member => (rows x member).1] at same
    · simp at accepted
  obtain ⟨xs, specs, rfl, rfl, some, accepted, -, bounded⟩ := shape bound (Nat.le_refl _)
  refine ⟨xs, specs, rfl, rfl, some, accepted, fun depth deep => ?_⟩
  obtain ⟨xs', specs', first, second, -, -, answers, same⟩ := shape depth deep
  cases list_inj first
  cases list_inj second
  refine ⟨answers, fun x member key inside => ?_⟩
  obtain ⟨rows, rfl, all⟩ := list_of_same same.symm.symm
  have equal := agree all (same_list.mp bounded) x member
  exact values_same equal key inside

end ListTerms
