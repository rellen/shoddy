module

public import Keys

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang

/-- The key and the element for each element of the list. -/
def keyed (f : Term → Term) (xs : List Term) : List (Term × Term) := xs.map fun x => (f x, x)

/-- The pairs as a list of tuples. -/
def pairList (pairs : List (Term × Term)) : Term := .list (pairs.map fun pair => .tuple #[pair.1, pair.2])

theorem keyed_keys (f : Term → Term) (xs : List Term) : (keyed f xs).map Prod.fst = xs.map f := by
  simp [keyed]

theorem lookup_keyed (f : Term → Term) (xs : List Term) (key : Term) :
    Term.mapLookup (keyed f xs) key = xs.find? fun x => decide (Same (f x) key) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [keyed, List.map_cons] at ih ⊢
    by_cases same : Same (f x) key
    · simp [lookup_cons, same, same.symm]
    · have different : ¬ Same key (f x) := fun other => same other.symm
      simp [lookup_cons, same, different, ih]

theorem new_map (d : Dispatcher) (pairs : List (Term × Term)) :
    Elixir.Map.«new/1» d (pairList pairs) = .ok (.map (Term.mapPutAll [] pairs)) := by
  simp [Elixir.Map.«new/1», pairList, Erlang.maps.«from_list/1»]

theorem index_first (d : Dispatcher) (pairs : List (Term × Term)) :
    Elixir.Shoddy.Lists.«index_pairs/2» d (pairList pairs) (.atom "first") =
      .ok (.map (Term.mapPutAll [] pairs.reverse)) := by
  have turned : Elixir.Enum.«reverse/1» d (pairList pairs) = .ok (pairList pairs.reverse) := by
    simp [pairList, reverse_list]
  simp [Elixir.Shoddy.Lists.«index_pairs/2», turned, new_map]

theorem index_last (d : Dispatcher) (pairs : List (Term × Term)) :
    Elixir.Shoddy.Lists.«index_pairs/2» d (pairList pairs) (.atom "last") = .ok (.map (Term.mapPutAll [] pairs)) := by
  simp [Elixir.Shoddy.Lists.«index_pairs/2», new_map]

theorem index_distinct (d : Dispatcher) {pairs : List (Term × Term)} (distinct : Distinct (pairs.map Prod.fst)) :
    Elixir.Shoddy.Lists.«index_pairs!/1» d (pairList pairs) = .ok (.map (Term.mapPutAll [] pairs)) := by
  have size := size_of_pairs pairs
  rw [(full_size pairs).mpr distinct] at size
  have count : «length/1» (pairList pairs) = .ok (.integer pairs.length) := by simp [pairList]
  simp [Elixir.Shoddy.Lists.«index_pairs!/1», new_map, size, count]

theorem lookup_first (pairs : List (Term × Term)) (key : Term) :
    Term.mapLookup (Term.mapPutAll [] pairs.reverse) key = Term.mapLookup pairs key := by
  simp [Term.mapLookup_mapPutAll_reverse]

theorem lookup_last {pairs : List (Term × Term)} (distinct : Distinct (pairs.map Prod.fst)) (key : Term) :
    Term.mapLookup (Term.mapPutAll [] pairs) key = Term.mapLookup pairs key := by
  rw [Term.mapLookup_mapPutAll, lookup_reverse distinct]
  simp [show Term.mapLookup [] key = none from rfl]

theorem get_default (entries : List (Term × Term)) (key other : Term) :
    Elixir.Map.«get/3» (.map entries) key other = .ok ((Term.mapLookup entries key).getD other) := by
  cases found : Term.mapLookup entries key <;> simp [Elixir.Map.«get/3», Term.getMapKeys_single, found]

theorem get_map (entries : List (Term × Term)) (key : Term) :
    Elixir.Map.«get/2» (.map entries) key = .ok ((Term.mapLookup entries key).getD (.atom "nil")) := by
  simp only [Elixir.Map.«get/2», get_default]

theorem keyed_list (depth : Nat) (fn : Term) (f : Term → Term) (xs : List Term)
    (returns : Returns (table (depth + 1)) fn f xs) :
    Elixir.Enum.«map/2» (table (depth + 2)) (.list xs)
      (.function false "Elixir.Shoddy.Lists" "-index_by/3-fun-0-" 1
        #[fn, .function true "Elixir.Function" "identity" 1 #[]]) = .ok (pairList (keyed f xs)) := by
  have built := map_list (table (depth + 2)) (.function false "Elixir.Shoddy.Lists" "-index_by/3-fun-0-" 1
      #[fn, .function true "Elixir.Function" "identity" 1 #[]]) (fun x => .tuple #[f x, x]) xs rfl (by
    intro x member
    have called := returns x member
    simp only [table] at called
    simp [Elixir.Shoddy.Lists.«-index_by/3-fun-0-/3», called,
      Elixir.Shoddy.Lists.«Elixir.Function:identity/1», Elixir.Function.«identity/1»])
  simpa [pairList, keyed, Function.comp_def] using built

theorem index_by_rule (depth : Nat) (fn : Term) (f : Term → Term) (xs : List Term) (rule : String)
    (known : rule = "first" ∨ rule = "last") (arity : «is_function/2» fn (.integer 1) = .ok (.atom "true"))
    (returns : Returns (table (depth + 1)) fn f xs) :
    Elixir.Shoddy.Lists.«index_by/3» (table (depth + 2)) (.list xs) fn
      (.list [.tuple #[.atom "on_duplicate", .atom rule]]) =
        Elixir.Shoddy.Lists.«index_pairs/2» (table (depth + 2)) (pairList (keyed f xs)) (.atom rule) := by
  have identity : «is_function/2» (.function true "Elixir.Function" "identity" 1 #[]) (.integer 1) = .ok (.atom "true") := rfl
  have built := keyed_list depth fn f xs returns
  rcases known with rfl | rfl <;>
    simp [Elixir.Shoddy.Lists.«index_by/3», arity, Elixir.Keyword.«validate!/2», Elixir.Keyword.«validate/2»,
      Elixir.Keyword.«validate/5», Elixir.Keyword.«find_key!/3», Elixir.Keyword.«move_pairs!/2»,
      Elixir.Keyword.«fetch!/2», Erlang.lists.«keyfind/3», Elixir.Shoddy.Lists.«value_fun!/1»,
      Elixir.Shoddy.Lists.«on_duplicate!/1», «=:=/2», identity, built]

theorem index_by_default (depth : Nat) (fn : Term) (f : Term → Term) (xs : List Term)
    (arity : «is_function/2» fn (.integer 1) = .ok (.atom "true"))
    (returns : Returns (table (depth + 1)) fn f xs) :
    Elixir.Shoddy.Lists.«index_by/2» (table (depth + 2)) (.list xs) fn =
      Elixir.Shoddy.Lists.«index_pairs!/1» (table (depth + 2)) (pairList (keyed f xs)) := by
  have identity : «is_function/2» (.function true "Elixir.Function" "identity" 1 #[]) (.integer 1) = .ok (.atom "true") := rfl
  have built := keyed_list depth fn f xs returns
  simp [Elixir.Shoddy.Lists.«index_by/2», Elixir.Shoddy.Lists.«index_by/3», arity, Elixir.Keyword.«validate!/2»,
    Elixir.Keyword.«validate/2», Elixir.Keyword.«validate/5», Elixir.Keyword.«move_pairs!/2»,
    Elixir.Keyword.«fetch!/2», Erlang.lists.«keyfind/3», Elixir.Shoddy.Lists.«value_fun!/1»,
    Elixir.Shoddy.Lists.«on_duplicate!/1», «=:=/2», identity, built, Elixir.Shoddy.Lists.«index_pairs/2»]

theorem replace_at_list (xs : List Term) (index : Nat) (x : Term) :
    Elixir.List.«replace_at/3» (.list xs) (.integer index) x = .ok (.list (xs.set index x)) := by
  have loop : Elixir.List.«do_replace_at/3» (.list xs) (.integer index) x = .ok (.list (xs.set index x)) := by
    induction xs generalizing index with
    | nil => rfl
    | cons y ys ih =>
      cases index with
      | zero => rfl
      | succ index =>
        have some : ((index + 1 : Nat) : Int) ≠ 0 := by omega
        simp only [Elixir.List.«do_replace_at/3»]
        simp [ih]
  have positive : ¬ (index : Int) < 0 := by omega
  simp [Elixir.List.«replace_at/3», positive, loop]

/-- The atom that `upsert_by/4` accepts for the position. -/
def place (start : Bool) : Term := .atom (if start then "start" else "end")

theorem place_of {value : Term}
    (requires : (.ok (Term.isMember value [.atom "start", .atom "end"]) : Except Lynx.Exception Term) =
      .ok (.atom "true")) : ∃ start, value = place start := by
  by_cases first : value = .atom "start"
  · exact ⟨true, first⟩
  · by_cases second : value = .atom "end"
    · exact ⟨false, second⟩
    · simp [first, second] at requires

theorem upsert_list (depth : Nat) (fn : Term) (f : Term → Term) (xs : List Term) (element key : Term) (start : Bool)
    (arity : «is_function/2» fn (.integer 1) = .ok (.atom "true"))
    (called : (table (depth + 1)).pure fn #[element] = .ok key) (returns : Returns (table depth) fn f xs) :
    Elixir.Shoddy.Lists.«upsert_by/4» (table (depth + 1)) (.list xs) fn element
      (.list [.tuple #[.atom "at", place start]]) = .ok (.list (upserted f key element start xs)) := by
  have searched := find_index_list (table (depth + 1))
    (.function false "Elixir.Shoddy.Lists" "-upsert_by/4-fun-0-" 1 #[key, fn]) (fun x => decide (Same (f x) key)) xs
    (fun x member => by
      have called := returns x member
      simp only [table] at called
      simp [Elixir.Shoddy.Lists.«-upsert_by/4-fun-0-/3», called, exact])
  have chosen : Elixir.Shoddy.Lists.«at!/1» (table (depth + 1)) (.list [.tuple #[.atom "at", place start]]) =
      .ok (place start) := by
    cases start <;>
      simp [place, Elixir.Shoddy.Lists.«at!/1», Elixir.Keyword.«validate!/2», Elixir.Keyword.«validate/2»,
        Elixir.Keyword.«validate/5», Elixir.Keyword.«find_key!/3», Elixir.Keyword.«move_pairs!/2»,
        Elixir.Keyword.«fetch!/2», Erlang.lists.«keyfind/3», «=:=/2»]
  have added := «++/2_lists» xs [element]
  simp only [table] at called chosen searched
  cases found : xs.findIdx? (fun x => decide (Same (f x) key)) with
  | some index =>
    have replaced := replace_at_list xs index element
    simp [found, indexTerm] at searched chosen
    simp [Elixir.Shoddy.Lists.«upsert_by/4», arity, chosen, called, searched, upserted, found, replaced]
  | none =>
    simp [found, indexTerm] at searched chosen added
    cases start <;> simp only [place, Bool.false_eq_true, ite_true, ite_false] at chosen <;>
      simp [Elixir.Shoddy.Lists.«upsert_by/4», arity, chosen, called, searched, upserted, found, added, place, «==/2»]

theorem same_index {pairs : List (Term × Term)} (distinct : Distinct (pairs.map Prod.fst)) :
    Same (.map (Term.mapPutAll [] pairs)) (.map (Term.mapPutAll [] pairs.reverse)) := by
  refine Term.map_compareExact_eq_of_lookup _ _ fun key => ?_
  rw [lookup_last distinct key, lookup_first pairs key]
  cases Term.mapLookup pairs key
  · exact .none
  · exact .some (Same.refl _)

theorem returned_key {d : Dispatcher} {fn x key : Term}
    (requires : (do let found ← d.pure fn #[x]; «=:=/2» found key) = .ok (.atom "true")) :
    d.pure fn #[x] = .ok (result d fn x) ∧ Same (result d fn x) key := by
  simp only [Lynx.Except.bind_eq_ok] at requires
  obtain ⟨found, called, same⟩ := requires
  have value : result d fn x = found := by simp [result, called]
  refine ⟨by rw [called, value], ?_⟩
  by_cases equal : Same found key
  · rwa [value]
  · simp [exact, equal] at same

/-- The elements that have a key that is not `nil`. -/
def withKey (f : Term → Term) (xs : List Term) : List Term := xs.filter fun x => !isNil (f x)

/-- The term is a pair whose key is `nil`. -/
def missing : Term → Bool
  | .tuple ⟨[.atom "nil", _]⟩ => true
  | _ => false

theorem missing_pair (key x : Term) : missing (.tuple #[key, x]) = isNil key := by
  by_cases absent : key = .atom "nil"
  · simp [missing, isNil, absent]
  · simp only [missing, isNil, same_atom, absent, decide_false]
    split
    · rename_i shape
      simp at shape
      exact absurd shape.1 absent
    · rfl

theorem with_key_pairs (d : Dispatcher) (mapper rejecter : Term) (f : Term → Term) (xs : List Term)
    (arity : «is_function/2» mapper (.integer 1) = .ok (.atom "true"))
    (maps : Returns d mapper (fun x => .tuple #[f x, x]) xs)
    (rejects : ∀ pair, d.pure rejecter #[pair] = .ok (bool (missing pair))) :
    (do
      let pairs ← Elixir.Enum.«map/2» d (.list xs) mapper
      Elixir.Enum.«reject/2» d pairs rejecter) = .ok (pairList (keyed f (withKey f xs))) := by
  have rejected := reject_list d rejecter missing (xs.map fun x => .tuple #[f x, x]) fun pair _ => rejects pair
  have kept : (xs.map fun x => .tuple #[f x, x]).filter (!missing ·) =
      (keyed f (withKey f xs)).map fun pair => .tuple #[pair.1, pair.2] := by
    simp [List.filter_map, Function.comp_def, missing_pair, keyed, withKey]
  rw [kept] at rejected
  rw [map_list d mapper _ xs arity maps]
  exact rejected

theorem keyed_index (depth : Nat) (fn : Term) (f : Term → Term) (xs : List Term)
    (returns : Returns (table depth) fn f xs) (distinct : Distinct ((withKey f xs).map f)) :
    (do
      let pairs ← Elixir.Enum.«map/2» (table (depth + 1)) (.list xs)
        (.function false "Elixir.Shoddy.Lists" "-join_by/4-fun-1-" 1 #[fn])
      let kept ← Elixir.Enum.«reject/2» (table (depth + 1)) pairs
        (.function false "Elixir.Shoddy.Lists" "-join_by/4-fun-0-" 1 #[])
      Elixir.Shoddy.Lists.«index_pairs!/1» (table (depth + 1)) kept) =
        .ok (.map (Term.mapPutAll [] (keyed f (withKey f xs)))) := by
  have kept := with_key_pairs (table (depth + 1)) (.function false "Elixir.Shoddy.Lists" "-join_by/4-fun-1-" 1 #[fn])
    (.function false "Elixir.Shoddy.Lists" "-join_by/4-fun-0-" 1 #[]) f xs rfl (fun x member => by
      have called := returns x member
      simp only [table] at called
      simp [Elixir.Shoddy.Lists.«-join_by/4-fun-1-/2», called])
    (fun pair => by
      simp only [Erlang.program.«Elixir.Shoddy.Lists:-join_by/4-fun-0-/1».pure,
        Elixir.Shoddy.Lists.«-join_by/4-fun-0-/1», missing]
      split <;> simp_all)
  have indexed := index_distinct (table (depth + 1)) (pairs := keyed f (withKey f xs)) (by rwa [keyed_keys])
  simp only [Lynx.Except.bind_eq_ok] at kept ⊢
  obtain ⟨pairs, mapped, rejected⟩ := kept
  exact ⟨pairs, mapped, _, rejected, indexed⟩

theorem lookup_with_key (f : Term → Term) (xs : List Term) (key : Term) :
    Term.mapLookup (keyed f (withKey f xs)) key =
      if isNil key then none else xs.find? fun x => decide (Same (f x) key) := by
  rw [lookup_keyed, withKey, List.find?_filter]
  split
  · rename_i absent
    simp only [List.find?_eq_none]
    intro x _
    by_cases same : Same (f x) key
    · simp [isNil_respects same, absent]
    · simp [same]
  · rename_i present
    refine find_congr fun x _ => ?_
    by_cases same : Same (f x) key
    · simp [isNil_respects same, present]
    · simp [same]

end ListTerms
