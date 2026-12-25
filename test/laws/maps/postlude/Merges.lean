module

public import MapsSpecs

@[expose] public section

/-! The function `deep_merge/2`. -/

namespace Elixir.Shoddy.MapsLawsTest

open Lynx Lynx.Term Elixir.Shoddy.Maps

attribute [local simp] Erlang.erlang.«is_map_key/2» Erlang.erlang.«map_get/2» Erlang.erlang.«not/1»

def is_plain : Term → Bool
  | .map es => match mapLookup es struct with
    | some (.atom _) => Bool.false
    | _ => Bool.true
  | _ => Bool.false

theorem is_plain_iff (es : List (Term × Term)) : is_plain (.map es) = Bool.true ↔ Plain es := by
  simp only [is_plain]
  split
  · rename_i name found
    exact ⟨fun wrong => by contradiction, fun plain => absurd found (plain name)⟩
  · rename_i other
    exact ⟨fun _ name found => other name found, fun _ => rfl⟩

theorem plain_test (value : Term) : «plain?/1» value = .ok (.atom (if is_plain value then "true" else "false")) := by
  cases value with
  | map es =>
    by_cases plain : Plain es
    · rcases plain.cases with none | ⟨v, some, other, -⟩ <;>
        simp [«plain?/1», getMapKeys_single, *, (is_plain_iff es).mpr plain]
    · obtain ⟨name, found⟩ := not_plain plain
      simp [«plain?/1», getMapKeys_single, found, is_plain]
  | _ => simp [«plain?/1», getMapKeys, is_plain]

/-- The deep merge of two values. The number limits the depth of the merge. -/
def merged_at : Nat → Term → Term → Term
  | n + 1, .map left, .map right =>
    if is_plain (.map left) && is_plain (.map right) then
      .map (mapPutAll left (collect (fun e => some (match mapLookup left e.1 with
        | some v => merged_at n v e.2
        | none => e.2)) (mapEntries right)).reverse)
    else .map right
  | _, _, right => right

theorem merged_plain (n : Nat) {left right : List (Term × Term)} (plain_left : Plain left) (plain_right : Plain right) :
    ∃ out, merged_at (n + 1) (.map left) (.map right) = .map out ∧ ∀ q, mapLookup out q =
      match mapLookup left q, mapLookup right q with
      | some a, some b => some (merged_at n a b)
      | none, found => found
      | found, none => found := by
  refine ⟨_, by simp only [merged_at, (is_plain_iff _).mpr plain_left, (is_plain_iff _).mpr plain_right, Bool.and_true, ite_true]; rfl,
    fun q => ?_⟩
  have distinct : Distinct (mapEntries right) := mapEntries_distinct right
  rw [mapLookup_mapPutAll_reverse, mapLookup_append, lookup_collect _ distinct q fun k v same => by
    simp only [mapLookup_congr same left], mapLookup_mapEntries]
  cases found : mapLookup left q <;> cases mapLookup right q <;> simp [found]

theorem merged_other (n : Nat) {left right : Term} (other : (is_plain left && is_plain right) = Bool.false) :
    merged_at n left right = right := by
  cases n with
  | zero => rfl
  | succ n => cases left <;> cases right <;> simp_all [merged_at]

theorem of_is_plain {value : Term} (plain : is_plain value = Bool.true) : ∃ es, value = .map es ∧ Plain es := by
  cases value with
  | map es => exact ⟨es, rfl, (is_plain_iff es).mp plain⟩
  | _ => simp [is_plain] at plain

theorem merged_atom {n : Nat} {left right : Term} {name : String} (same : merged_at n left right = .atom name) : right = .atom name := by
  cases both : is_plain left && is_plain right with
  | false => rwa [merged_other n both] at same
  | true =>
    obtain ⟨one, two⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨l, rfl, plain_l⟩ := of_is_plain one
    obtain ⟨r, rfl, plain_r⟩ := of_is_plain two
    cases n with
    | zero => exact same
    | succ n =>
      obtain ⟨out, made, -⟩ := merged_plain n plain_l plain_r
      rw [made] at same
      contradiction

theorem merged_is_plain (n : Nat) (left right : Term) (plain : is_plain right) : is_plain (merged_at n left right) := by
  cases both : is_plain left with
  | false => rw [merged_other n (by simp [both])]; exact plain
  | true =>
    cases n with
    | zero => exact plain
    | succ n =>
      obtain ⟨l, rfl, plain_l⟩ := of_is_plain both
      obtain ⟨r, rfl, plain_r⟩ := of_is_plain plain
      obtain ⟨out, same, lookup⟩ := merged_plain n plain_l plain_r
      rw [same, is_plain_iff]
      intro name found
      rw [lookup] at found
      cases one : mapLookup l struct <;> cases two : mapLookup r struct <;> simp only [one, two] at found
      · contradiction
      · exact plain_r name (two.trans found)
      · exact plain_l name (one.trans found)
      · exact plain_r name (two.trans (congrArg some (merged_atom (Option.some.inj found))))

theorem merged_self (n : Nat) (value : Term) : merged_at n value value ≐ value := by
  induction n generalizing value with
  | zero => exact compareExact_self value
  | succ n ih =>
    cases plain : is_plain value with
    | false => rw [merged_other _ (by simp [plain])]; exact compareExact_self value
    | true =>
      obtain ⟨es, rfl, plain_es⟩ := of_is_plain plain
      obtain ⟨out, same, lookup⟩ := merged_plain n plain_es plain_es
      rw [same]
      refine map_compareExact_eq_of_lookup out es fun q => ?_
      rw [lookup]
      cases mapLookup es q with
      | none => exact .none
      | some v => exact .some (ih v)

theorem merged_twice (n : Nat) (left right : Term) :
    merged_at n (merged_at n left right) right ≐ merged_at n left right := by
  induction n generalizing left right with
  | zero => exact compareExact_self right
  | succ n ih =>
    cases both : is_plain left && is_plain right with
    | false => rw [merged_other _ both]; exact merged_self _ right
    | true =>
      obtain ⟨one, two⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨l, rfl, plain_l⟩ := of_is_plain one
      obtain ⟨r, rfl, plain_r⟩ := of_is_plain two
      obtain ⟨out, same, lookup⟩ := merged_plain n plain_l plain_r
      have still : Plain out := (is_plain_iff out).mp (same ▸ merged_is_plain (n + 1) _ _ two)
      obtain ⟨last, again, relookup⟩ := merged_plain n still plain_r
      rw [same, again]
      refine map_compareExact_eq_of_lookup last out fun q => ?_
      rw [relookup, lookup]
      cases mapLookup l q <;> cases mapLookup r q
      · exact .none
      · exact .some (merged_self n _)
      · exact .some (compareExact_self _)
      · exact .some (ih _ _)

theorem nesting_entry {key value : Term} {es : List (Term × Term)} (member : (key, value) ∈ es) :
    nesting value ≤ nestingEntries es := by
  induction es with
  | nil => simp at member
  | cons e rest ih =>
    simp only [nestingEntries]
    rcases List.mem_cons.mp member with rfl | member
    · simp only; omega
    · have := ih member; omega

theorem mapM_all {f : Term × Term → Except Exception (Term × Term)} {g : Term × Term → Term × Term} {es : List (Term × Term)}
    (all : ∀ e ∈ es, f e = .ok (g e)) : es.mapM f = .ok (es.map g) := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [List.mapM_cons, all e (by simp), ih fun r member => all r (by simp [member])]

theorem merge_value_plain {left right : List (Term × Term)} (plain_left : Plain left) (plain_right : Plain right) (d : Dispatcher)
    (key : Term) : «merge_value/3» d key (.map left) (.map right) = «deep_merge/2» d (.map left) (.map right) := by
  rcases plain_left.cases with none | ⟨v, some, other, -⟩ <;> rcases plain_right.cases with none' | ⟨w, some', other', -⟩ <;>
    cases made : «deep_merge/2» d (.map left) (.map right) <;> simp [«merge_value/3», *]

theorem merge_value_other {left right : Term} (other : (is_plain left && is_plain right) = Bool.false) (d : Dispatcher) (key : Term) :
    «merge_value/3» d key left right = .ok right := by
  cases left with
  | map l =>
    by_cases plain_l : Plain l
    · cases right with
      | map r =>
        obtain ⟨name, found⟩ := not_plain (es := r) fun plain => by simp [(is_plain_iff _).mpr plain, (is_plain_iff _).mpr plain_l] at other
        rcases plain_l.cases with none | ⟨v, some, other, -⟩ <;> simp [«merge_value/3», *]
      | _ => rcases plain_l.cases with none | ⟨v, some, other, -⟩ <;> simp [«merge_value/3», *]
    · obtain ⟨name, found⟩ := not_plain plain_l
      simp [«merge_value/3», found]
  | _ => simp [«merge_value/3»]

theorem deep_merge_step {n depth : Nat} {left right : List (Term × Term)} (plain_left : Plain left) (plain_right : Plain right)
    (values : ∀ key a b, nesting b ≤ nestingEntries right → «merge_value/3» (calls depth) key a b = .ok (merged_at n a b)) :
    «deep_merge/2» (calls (depth + 1)) (.map left) (.map right) = .ok (merged_at (n + 1) (.map left) (.map right)) := by
  have merged : Elixir.Map.«merge/3» (calls (depth + 1)) (.map left) (.map right) (.function Bool.false "Elixir.Shoddy.Maps" "merge_value" 3 #[]) =
      .ok (merged_at (n + 1) (.map left) (.map right)) := by
    have binary : Erlang.erlang.«is_function/2» (.function Bool.false "Elixir.Shoddy.Maps" "merge_value" 3 #[]) (.integer 3) = .ok (.atom "true") := rfl
    simp only [Elixir.Map.«merge/3», binary, Lynx.Except.guard_ok, Erlang.maps.«merge_with/3», dispatch_except]
    rw [mapM_all (g := fun e => (e.1, match mapLookup left e.1 with
      | some v => merged_at n v e.2
      | none => e.2)) ?each]
    simp only [merged_at, (is_plain_iff _).mpr plain_left, (is_plain_iff _).mpr plain_right, Bool.and_true, ite_true, collect,
      Option.map_some, List.filterMap_eq_map']
    rfl
    intro e member
    cases mapLookup left e.1 with
    | none => rfl
    | some v =>
      simp only [Erlang.program.«Elixir.Shoddy.Maps:merge_value/3».pure, values _ v e.2 (nesting_entry (mem_of_mem_mapEntries member))]
      rfl
  rcases plain_left.cases with none | ⟨v, some, other, -⟩ <;> rcases plain_right.cases with none' | ⟨w, some', other', -⟩ <;>
    simp [«deep_merge/2», *]

theorem merge_value_eq (n : Nat) (key a b : Term) (enough : nesting b ≤ n) (depth : Nat) (deep : n ≤ depth) :
    «merge_value/3» (calls depth) key a b = .ok (merged_at n a b) := by
  induction n generalizing key a b depth with
  | zero =>
    refine merge_value_other ?_ _ key
    cases b <;> simp [nesting, is_plain] at enough ⊢
  | succ n ih =>
    cases both : is_plain a && is_plain b with
    | false => rw [merge_value_other both, merged_other _ both]
    | true =>
      obtain ⟨one, two⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨l, rfl, plain_l⟩ := of_is_plain one
      obtain ⟨r, rfl, plain_r⟩ := of_is_plain two
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 n) deep)
      rw [merge_value_plain plain_l plain_r]
      simp only [nesting] at enough
      exact deep_merge_step plain_l plain_r fun key a b small => ih key a b (by omega) depth (by omega)

theorem deep_merge_eq {left right : List (Term × Term)} (plain_left : Plain left) (plain_right : Plain right) (n : Nat)
    (enough : nestingEntries right < n) (depth : Nat) (deep : n ≤ depth) :
    «deep_merge/2» (calls depth) (.map left) (.map right) = .ok (merged_at n (.map left) (.map right)) := by
  rw [← merge_value_plain plain_left plain_right _ .nil]
  exact merge_value_eq n .nil _ _ (by simp only [nesting]; omega) depth deep

end Elixir.Shoddy.MapsLawsTest
