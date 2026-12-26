module

public import KeyOptions

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang

/-- One step of `Enum.group_by/3`, which puts the value before the other values of the key. -/
def gatherStep (key value : Term → Term) (x : Term) (entries : List (Term × Term)) : List (Term × Term) :=
  Term.mapPut (key x) (.cons (value x) ((Term.mapLookup entries (key x)).getD .nil)) entries

/-- The entries that `Enum.group_by/3` returns. -/
def gathered (key value : Term → Term) (xs : List Term) : List (Term × Term) := xs.foldr (gatherStep key value) []

theorem lookup_gathered (key value : Term → Term) (xs : List Term) (wanted : Term) :
    Term.mapLookup (gathered key value xs) wanted =
      if group key wanted xs = [] then none else some (.list ((group key wanted xs).map value)) := by
  induction xs generalizing wanted with
  | nil => rfl
  | cons x xs ih =>
    have step : gathered key value (x :: xs) = gatherStep key value x (gathered key value xs) := rfl
    have rest : (Term.mapLookup (gathered key value xs) (key x)).getD .nil = .list ((group key (key x) xs).map value) := by
      rw [ih]
      split <;> simp_all
    rw [step, gatherStep, rest, lookup_put]
    by_cases same : Same wanted (key x)
    · have equal := group_same (f := key) same xs
      simp only [group] at equal ⊢
      simp [same, same.symm, equal]
    · have different : ¬ Same (key x) wanted := fun other => same other.symm
      rw [ih]
      simp [same, group, different]

theorem length_gathered (key value : Term → Term) (xs : List Term) : (gathered key value xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have step : gathered key value (x :: xs) = gatherStep key value x (gathered key value xs) := rfl
    rw [step, gatherStep, length_put]
    split <;> simp <;> omega

theorem group_by_list (depth : Nat) (key_fun value_fun : Term) (key value : Term → Term) (xs : List Term)
    (arity : «is_function/2» key_fun (.integer 1) = .ok (.atom "true")) (first : Returns (table depth) key_fun key xs)
    (second : Returns (table depth) value_fun value xs) :
    Elixir.Enum.«group_by/3» (table (depth + 1)) (.list xs) key_fun value_fun = .ok (.map (gathered key value xs)) := by
  let fn := Term.function false "Elixir.Enum" "-group_by/3-fun-0-" 2 #[key_fun, value_fun]
  have step (x : Term) (member : x ∈ xs) (entries : List (Term × Term)) :
      (table (depth + 1)).pure fn #[x, .map entries] = .ok (.map (gatherStep key value x entries)) := by
    have one := first x member
    have two := second x member
    cases found : Term.mapLookup entries (key x) with
    | none =>
      simp [fn, Elixir.Enum.«-group_by/3-fun-0-/4», one, two, Term.getMapKeys_single, found, gatherStep, Erlang.maps.«put/3»]
    | some elements =>
      -- The proof needs the entry with the key in Lynx 0.3, but not in Lynx 0.4.
      first
      | (simp [fn, Elixir.Enum.«-group_by/3-fun-0-/4», one, two, Term.getMapKeys_single, found, gatherStep,
          Erlang.maps.«update/3»]; done)
      | have there : (entries.find? fun entry => Term.equalExact (Term.fuel (key x) entry.1) (key x) entry.1).isSome := by
          simp only [Term.mapLookup, Option.map_eq_some_iff] at found
          obtain ⟨entry, found, -⟩ := found
          simp only [found, Option.isSome_some]
        simp only [Term.equalExact_eq_decide] at there
        simp [fn, Elixir.Enum.«-group_by/3-fun-0-/4», one, two, Term.getMapKeys_single, found, gatherStep,
          Erlang.maps.«update/3», there]
  have loop (ys : List Term) (inside : ∀ y ∈ ys, y ∈ xs) (entries : List (Term × Term)) :
      Elixir.Enum.«-group_by/3-lists^foldl/2-/3» (table (depth + 1)) (.list ys) (.map entries) fn =
        .ok (.map (ys.foldl (fun entries x => gatherStep key value x entries) entries)) := by
    induction ys generalizing entries with
    | nil => simp [Elixir.Enum.«-group_by/3-lists^foldl/2-/3», fn, «is_function/2»]
    | cons y ys ih =>
      have rest := ih (fun x member => inside x (.tail _ member)) (gatherStep key value y entries)
      simp [Elixir.Enum.«-group_by/3-lists^foldl/2-/3», step y (inside y (.head _)), rest]
  have looped := loop xs.reverse (fun _ => List.mem_reverse.mp) []
  rw [List.foldl_reverse] at looped
  cases key_fun <;> simp [«is_function/2»] at arity
  simp only [fn] at looped
  simp [Elixir.Enum.«group_by/3», reverse_list, looped, gathered]

theorem length_inside {α : Type} {xs ys : List α} (distinct : xs.Pairwise (· ≠ ·)) (inside : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨before, after, rfl⟩ := List.append_of_mem (inside x (.head _))
    obtain ⟨others, distinct⟩ := List.pairwise_cons.mp distinct
    have shorter := ih (ys := before ++ after) distinct fun y member => by
      have there := inside y (.tail _ member)
      have different := others y member
      simp only [List.mem_append, List.mem_cons] at there ⊢
      rcases there with there | rfl | there
      · exact .inl there
      · exact absurd rfl different
      · exact .inr there
    simp at shorter ⊢
    omega

theorem lookup_filter (test : Term → Bool) {pairs : List (Term × Term)} (distinct : Distinct (pairs.map Prod.fst))
    (key : Term) :
    Term.mapLookup (pairs.filter fun pair => test pair.2) key = (Term.mapLookup pairs key).filter test := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    obtain ⟨others, distinct⟩ := List.pairwise_cons.mp distinct
    have rest := ih distinct
    by_cases same : Same key pair.1
    · have none : Term.mapLookup pairs key = none := by
        cases found : Term.mapLookup pairs key with
        | none => rfl
        | some value =>
          obtain ⟨entry, member, equal⟩ := (Term.mapLookup_isSome pairs key).mp (by simp [found])
          exact absurd (same.symm.trans equal).symm (others entry.1 (List.mem_map_of_mem member))
      cases kept : test pair.2 <;> simp [kept, lookup_cons, same, rest, none, Option.filter]
    · cases kept : test pair.2 <;> simp [kept, lookup_cons, same, rest]

theorem filter_map_list (depth : Nat) (fn : Term) (test : Term → Bool) (entries : List (Term × Term))
    (arity : «is_function/2» fn (.integer 1) = .ok (.atom "true"))
    (decides : ∀ depth key value, (table depth).pure fn #[.tuple #[key, value]] = .ok (bool (test value)))
    (deep : entries.length < depth) :
    ∃ kept, Elixir.Map.«filter/2» (table depth) (.map entries) fn = .ok (.map kept) ∧
      ∀ key, Term.mapLookup kept key = (Term.mapLookup entries key).filter test := by
  have loop (pairs : List (Term × Term)) (depth : Nat) (deep : pairs.length < depth) :
      (do
        let next ← Erlang.maps.«next/1» (pairList pairs)
        Elixir.Map.«do_filter/2» (table depth) next fn) = .ok (pairList (pairs.filter fun pair => test pair.2)) := by
    induction pairs generalizing depth with
    | nil =>
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      simp [pairList, Erlang.maps.«next/1»]
      rw [Elixir.Map.«do_filter/2».eq_def]
      rfl
    | cons pair pairs ih =>
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.zero_lt_of_lt deep)
      have rest := ih depth (by simp at deep; omega)
      have called := decides depth pair.1 pair.2
      have begun : Erlang.maps.«next/1» (pairList (pair :: pairs)) = .ok (.tuple #[pair.1, pair.2, pairList pairs]) := rfl
      simp only [Lynx.Except.bind_eq_ok] at rest
      obtain ⟨next, started, looped⟩ := rest
      rw [begun]
      cases kept : test pair.2 <;> rw [kept] at called <;>
        simp only [table, Dispatcher.ofTable, Dispatcher.step, bool_true, bool_false] at looped called ⊢ <;>
        simp [Elixir.Map.«do_filter/2», called, started, looped, kept]
      simp [pairList]
  have distinct : Distinct ((Term.mapEntries entries).map Prod.fst) := by
    rw [Distinct, List.pairwise_map]
    exact (Term.mapEntries_distinct entries).imp fun different same => different same.symm
  have apart : (Term.mapEntries entries).Pairwise (· ≠ ·) := by
    refine (Term.mapEntries_distinct entries).imp fun different same => different ?_
    rw [same]
    exact Same.refl _
  have inside := length_inside apart
    fun entry => Term.mem_of_mem_mapEntries (entries := entries)
  let kept := (Term.mapEntries entries).filter fun pair => test pair.2
  have single : Distinct (kept.map Prod.fst) := by
    rw [Distinct, List.pairwise_map] at distinct ⊢
    exact distinct.filter _
  refine ⟨Term.mapPutAll [] kept, ?_, fun key => ?_⟩
  · have looped := loop (Term.mapEntries entries) depth (by omega)
    simp only [Lynx.Except.bind_eq_ok] at looped
    obtain ⟨next, started, looped⟩ := looped
    have iterated : Erlang.maps.«iterator/1» (.map entries) = .ok (pairList (Term.mapEntries entries)) := rfl
    have listed : Erlang.maps.«from_list/1» (pairList kept) = .ok (.map (Term.mapPutAll [] kept)) := by
      simp [pairList, Erlang.maps.«from_list/1»]
    simp [Elixir.Map.«filter/2», arity, iterated, started, looped, kept] at listed ⊢
    exact listed
  · rw [lookup_last single, ← Term.mapLookup_mapEntries entries key]
    exact lookup_filter test distinct key

/-- The term is a list with two or more elements. -/
def several : Term → Bool
  | .cons _ (.cons _ _) => true
  | _ => false

theorem several_list (xs : List Term) : several (.list xs) = decide (1 < xs.length) := by
  rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp [several]

theorem duplicates_by_list (depth : Nat) (fn : Term) (f : Term → Term) (xs : List Term)
    (arity : «is_function/2» fn (.integer 1) = .ok (.atom "true")) (returns : Returns (table depth) fn f xs)
    (deep : xs.length ≤ depth) :
    ∃ kept, Elixir.Shoddy.Lists.«duplicates_by/2» (table (depth + 1)) (.list xs) fn = .ok (.map kept) ∧
      ∀ key, Term.mapLookup kept key = if 1 < (group f key xs).length then some (.list (group f key xs)) else none := by
  have gathers := group_by_list depth fn (.function false "Elixir.Enum" "-group_by/2-fun-0-" 1 #[]) f id xs arity returns
    fun x _ => by simp [Elixir.Enum.«-group_by/2-fun-0-/1»]
  have short := length_gathered f id xs
  obtain ⟨kept, filtered, looked⟩ := filter_map_list (depth + 1) (.function false "Elixir.Shoddy.Lists" "-duplicates_by/2-fun-0-" 1 #[])
    several (gathered f id xs) rfl (fun depth key value => by
      simp only [Erlang.program.«Elixir.Shoddy.Lists:-duplicates_by/2-fun-0-/1».pure,
        Elixir.Shoddy.Lists.«-duplicates_by/2-fun-0-/1»]
      split <;> simp_all [several]) (by omega)
  refine ⟨kept, ?_, fun key => ?_⟩
  · simp [Elixir.Shoddy.Lists.«duplicates_by/2», arity, Elixir.Enum.«group_by/2», gathers, filtered]
  · rw [looked, lookup_gathered]
    by_cases empty : group f key xs = []
    · simp [empty]
    · simp [empty, Option.filter, several_list]

theorem with_key_list (depth : Nat) (fn key : Term) (f : Term → Term) (xs : List Term) (returns : Returns (table depth) fn f xs) :
    Elixir.Shoddy.ListsLawsTest.«with_key/3» (table (depth + 1)) (.list xs) fn key = .ok (.list (group f key xs)) := by
  have filtered := filter_list (table (depth + 1)) (.function false "Elixir.Shoddy.ListsLawsTest" "-with_key/3-fun-0-" 1 #[fn, key])
    (fun x => decide (Same (f x) key)) xs fun x member => by
      have called := returns x member
      simp [Elixir.Shoddy.ListsLawsTest.«-with_key/3-fun-0-/3», called, exact]
  simp [Elixir.Shoddy.ListsLawsTest.«with_key/3», filtered, group]

theorem joined_groups (depth : Nat) (fn : Term) (f : Term → Term) (xs : List Term) (returns : Returns (table depth) fn f xs) :
    ∃ entries, (do
      let pairs ← Elixir.Enum.«map/2» (table (depth + 1)) (.list xs)
        (.function false "Elixir.Shoddy.Lists" "-group_join_by/4-fun-3-" 1 #[fn])
      let kept ← Elixir.Enum.«reject/2» (table (depth + 1)) pairs
        (.function false "Elixir.Shoddy.Lists" "-group_join_by/4-fun-2-" 1 #[])
      Elixir.Enum.«group_by/3» (table (depth + 1)) kept (.function false "Elixir.Shoddy.Lists" "-group_join_by/4-fun-1-" 1 #[])
        (.function false "Elixir.Shoddy.Lists" "-group_join_by/4-fun-0-" 1 #[])) = .ok (.map entries) ∧
      ∀ key, (Term.mapLookup entries key).getD .nil = .list (if isNil key then [] else group f key xs) := by
  let first : Term → Term
    | .tuple ⟨[key, _]⟩ => key
    | _ => .nil
  let second : Term → Term
    | .tuple ⟨[_, x]⟩ => x
    | _ => .nil
  let pairs := (keyed f (withKey f xs)).map fun pair => Term.tuple #[pair.1, pair.2]
  have kept := with_key_pairs (table (depth + 1)) (.function false "Elixir.Shoddy.Lists" "-group_join_by/4-fun-3-" 1 #[fn])
    (.function false "Elixir.Shoddy.Lists" "-group_join_by/4-fun-2-" 1 #[]) f xs rfl (fun x member => by
      have called := returns x member
      simp only [table] at called
      simp [Elixir.Shoddy.Lists.«-group_join_by/4-fun-3-/2», called])
    (fun pair => by
      simp only [Erlang.program.«Elixir.Shoddy.Lists:-group_join_by/4-fun-2-/1».pure,
        Elixir.Shoddy.Lists.«-group_join_by/4-fun-2-/1», missing]
      split <;> simp_all)
  have gathers := group_by_list depth (.function false "Elixir.Shoddy.Lists" "-group_join_by/4-fun-1-" 1 #[])
    (.function false "Elixir.Shoddy.Lists" "-group_join_by/4-fun-0-" 1 #[]) first second pairs rfl
    (fun pair member => by
      obtain ⟨entry, -, rfl⟩ := List.mem_map.mp member
      simp [Elixir.Shoddy.Lists.«-group_join_by/4-fun-1-/1», «element/2», first])
    (fun pair member => by
      obtain ⟨entry, -, rfl⟩ := List.mem_map.mp member
      simp [Elixir.Shoddy.Lists.«-group_join_by/4-fun-0-/1», «element/2», second])
  refine ⟨gathered first second pairs, ?_, fun key => ?_⟩
  · simp only [Lynx.Except.bind_eq_ok] at kept ⊢
    obtain ⟨found, mapped, rejected⟩ := kept
    exact ⟨found, mapped, _, rejected, gathers⟩
  · have same : (group first key pairs).map second = if isNil key then [] else group f key xs := by
      have shape : (group first key pairs).map second = xs.filter fun x => decide (Same (f x) key) && !isNil (f x) := by
        simp [group, pairs, keyed, withKey, List.filter_map, Function.comp_def, first, second, List.filter_filter]
      rw [shape]
      split
      · rename_i absent
        rw [List.filter_eq_nil_iff]
        intro x _
        by_cases same : Same (f x) key
        · simp [isNil_respects same, absent]
        · simp [same]
      · rename_i present
        refine List.filter_congr fun x _ => ?_
        by_cases same : Same (f x) key
        · simp [isNil_respects same, present]
        · simp [same]
    rw [lookup_gathered, ← same]
    split <;> simp_all

end ListTerms
