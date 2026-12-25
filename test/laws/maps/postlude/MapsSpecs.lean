module

public import MapsCode
public import Elixir.Shoddy.MapsLawsTest

@[expose] public section

/-! The result of each function of `Shoddy.Maps` for a correct call. -/

namespace Elixir.Shoddy.MapsLawsTest

open Lynx Lynx.Term Elixir.Shoddy.Maps

theorem of_plain {value : Term} (test : «plain?/1» value = .ok (.atom "true")) :
    ∃ es, value = .map es ∧ Plain es := by
  cases value with
  | map es =>
    refine ⟨es, rfl, fun name found => ?_⟩
    simp [«plain?/1», getMapKeys_single, found] at test
  | _ => simp [«plain?/1», getMapKeys] at test

theorem of_is_map {value : Term} (test : Erlang.erlang.«is_map/1» value = .ok (.atom "true")) :
    ∃ es, value = .map es := by
  cases value <;> first | exact ⟨_, rfl⟩ | simp at test

/-- The functions that put a value accept the key. -/
def Writable (es : List (Term × Term)) (key : Term) : Prop :=
  key ≠ struct ∧ (Plain es ∨ (mapLookup es key).isSome)

theorem of_writable {value key : Term} (test : «writable?/2» value key = .ok (.atom "true")) :
    ∃ es, value = .map es ∧ Writable es key := by
  simp only [«writable?/2», Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at test
  obtain ⟨⟨map, name⟩, accepts⟩ := test
  obtain ⟨es, rfl⟩ := of_is_map map
  refine ⟨es, rfl, by simpa [Erlang.erlang.«=/=/2»] using name, ?_⟩
  rcases accepts with plain | ⟨-, there⟩
  · obtain ⟨_, same, plain⟩ := of_plain plain
    cases same
    exact .inl plain
  · exact .inr (by simpa [Erlang.erlang.«is_map_key/2», Option.isSome_iff_ne_none] using there)

attribute [local simp] Erlang.erlang.«is_map_key/2» Erlang.erlang.«map_get/2» Erlang.erlang.«not/1» Erlang.erlang.«/=/2»
  Erlang.erlang.«==/2» Erlang.erlang.«=:=/2» Erlang.erlang.«=/=/2» Erlang.maps.«put/3»

theorem is_atom_cases (v : Term) :
    Erlang.erlang.«is_atom/1» v = .ok (.atom "true") ∨ Erlang.erlang.«is_atom/1» v = .ok (.atom "false") := by
  cases v <;> simp

theorem ensure_writable {es : List (Term × Term)} {key : Term} (writable : Writable es key) (d : Dispatcher) :
    «ensure_writable_key!/2» d (.map es) key = .ok (.atom "ok") := by
  obtain ⟨name, accepts⟩ := writable
  unfold «ensure_writable_key!/2»
  rcases accepts with plain | there
  · rcases plain.cases with none | ⟨v, some, other, -⟩ <;> simp [*]
  · obtain ⟨u, there⟩ := Option.isSome_iff_exists.mp there
    cases found : mapLookup es struct with
    | none => simp [*]
    | some v => rcases is_atom_cases v with atom | atom <;> simp [*]

/-- The value is the atom nil, which stands for no value. -/
def absent (value : Term) : Bool := equal (fuel value (.atom "nil")) value (.atom "nil")

theorem absent_iff (value : Term) : absent value = Bool.true ↔ value = .atom "nil" := by
  simp [absent]

theorem put_present_eq {es : List (Term × Term)} {key : Term} (writable : Writable es key) (value : Term) (d : Dispatcher) :
    «put_present/3» d (.map es) key value = .ok (.map (if absent value then es else mapPut key value es)) := by
  cases none : absent value <;>
    simp [absent] at none <;> simp [«put_present/3», «put_when/4», ensure_writable writable, none]

theorem put_if_eq {es : List (Term × Term)} {key : Term} (writable : Writable es key) (value : Term) (d : Dispatcher)
    (other : value ≠ .atom "false") : «put_if/3» d (.map es) key value = «put_present/3» d (.map es) key value := by
  rw [put_present_eq writable]
  cases none : absent value <;>
    simp [absent] at none <;> simp [«put_if/3», «put_when/4», ensure_writable writable, none, other]

theorem put_if_false {es : List (Term × Term)} {key : Term} (writable : Writable es key) (d : Dispatcher) :
    «put_if/3» d (.map es) key (.atom "false") = .ok (.map es) := by
  simp [«put_if/3», «put_when/4», ensure_writable writable]

theorem compact_plain {es : List (Term × Term)} (plain : Plain es) :
    ∃ out, (∀ depth, (mapEntries es).length < depth → «compact/1» (calls depth) (.map es) = .ok (.map out)) ∧
      ∀ q, mapLookup out q = (mapLookup es q).bind fun v => if absent v then none else some v := by
  have kept : (mapEntries es).filter (fun e => !absent e.2) =
      collect (fun e => if absent e.2 then none else some e.2) (mapEntries es) := by
    induction mapEntries es with
    | nil => rfl
    | cons e rest ih => cases none : absent e.2 <;> simp_all [collect]
  refine ⟨_, fun depth deep => ?_, fun q => lookup_collected (fun e => if absent e.2 then none else some e.2) es q fun _ _ _ => rfl⟩
  rw [← kept]
  have rejected := map_reject es (.function Bool.false "Elixir.Shoddy.Maps" "-compact/1-fun-0-" 1 #[])
    (fun e => !absent e.2) depth rfl
    (fun e depth => by cases none : absent e.2 <;> simp [absent] at none <;> simp [«-compact/1-fun-0-/1», none]) deep
  rcases plain.cases with none | ⟨v, some, other, -⟩ <;> simp [«compact/1», *]

theorem unary (name : String) (captured : Array Term) :
    Erlang.erlang.«is_function/2» (.function Bool.false "Elixir.Shoddy.Maps" name 1 captured) (.integer 1) = .ok (.atom "true") := rfl

theorem update_there {es : List (Term × Term)} {key old : Term} (found : mapLookup es key = some old) (value : Term) :
    Erlang.maps.«update/3» key value (.map es) = .ok (.map (mapPut key value es)) := by
  have got : Erlang.maps.«get/2» key (.map es) = .ok old := by
    simp only [mapLookup] at found
    simp only [Erlang.maps.«get/2», found]
  rw [Erlang.maps.update_eq_put_of_get _ _ _ old got]
  rfl

theorem increment_plain {es : List (Term × Term)} (plain : Plain es) {key : Term} (name : key ≠ struct) {n by' : Int}
    (old : (mapLookup es key).getD (.integer 0) = .integer n) (depth : Nat) :
    ∃ out, «increment/3» (calls depth) (.map es) key (.integer by') = .ok (.map out) ∧
      ∀ q, mapLookup out q = if q ≐ key then some (.integer (n + by')) else mapLookup es q := by
  have writable := ensure_writable (key := key) ⟨name, .inl plain⟩ (calls depth)
  refine ⟨mapPut key (.integer (n + by')) es, ?_, fun q => mapLookup_mapPut _ _ _ _⟩
  cases found : mapLookup es key <;>
    rcases plain.cases with none | ⟨v, some, other, -⟩ <;>
    simp [found] at old <;>
    simp [«increment/3», Elixir.Map.«update/4», getMapKeys_single, update_there, unary,
      «-increment/3-fun-0-/2», *]
  all_goals simp [← old]

theorem rename_plain {es : List (Term × Term)} (plain : Plain es) {old new : Term} (name : new ≠ struct)
    (free : mapLookup es new = none) :
    ∃ out, «rename_key/3» (.map es) old new = .ok (.map out) ∧
      ∀ q, mapLookup out q =
        if q ≐ new then mapLookup es old else if q ≐ old then none else mapLookup es q := by
  by_cases same : old ≐ new
  · have gone := (mapLookup_congr same es).trans free
    refine ⟨es, ?_, fun q => ?_⟩
    · rcases plain.cases with none | ⟨v, some, other, -⟩ <;> simp [«rename_key/3», *]
    · by_cases hit : q ≐ new
      · simp [hit, gone, mapLookup_congr hit es, free]
      · by_cases other : q ≐ old
        · exact absurd (compareExact_eq_trans other same) hit
        · simp [hit, other]
  cases found : mapLookup es old with
  | none =>
    refine ⟨es, ?_, fun q => ?_⟩
    · rcases plain.cases with none | ⟨v, some, other, -⟩ <;> simp [«rename_key/3», *]
    · by_cases hit : q ≐ new
      · simp [hit, mapLookup_congr hit es, free]
      · by_cases other : q ≐ old
        · simp [hit, other, mapLookup_congr other es, found]
        · simp [hit, other]
  | some v =>
    refine ⟨mapPut new v (es.filter fun entry => !equalExact (fuel old entry.1) old entry.1), ?_, fun q => ?_⟩
    · rcases plain.cases with none | ⟨v, some, other, -⟩ <;> simp [«rename_key/3», Erlang.maps.«remove/2», *]
    · simp only [mapLookup_mapPut, equalExact_eq_decide, mapLookup_filter]

theorem Plain.of_none {es : List (Term × Term)} (none : mapLookup es struct = none) : Plain es :=
  fun _ found => by simp [none] at found

theorem Plain.of_same {es out : List (Term × Term)} (plain : Plain es) (same : mapLookup out struct = mapLookup es struct) :
    Plain out := fun name found => plain name (same ▸ found)

theorem get_or {es : List (Term × Term)} (key default : Term) :
    Elixir.Map.«get/3» (.map es) key default = .ok ((mapLookup es key).getD default) := by
  cases found : mapLookup es key <;> simp [Elixir.Map.«get/3», getMapKeys_single, found]

theorem of_is_integer {value : Term} (test : Erlang.erlang.«is_integer/1» value = .ok (.atom "true")) :
    ∃ n, value = .integer n := by
  cases value <;> simp at test ⊢

theorem of_name {key : Term} {name : String} (test : Erlang.erlang.«=/=/2» key (.atom name) = .ok (.atom "true")) :
    key ≠ .atom name := by
  simpa using test

theorem of_free {es : List (Term × Term)} {key : Term}
    (test : (Erlang.erlang.«is_map_key/2» key (.map es) >>= Erlang.erlang.«not/1») = .ok (.atom "true")) :
    mapLookup es key = none := by
  cases found : mapLookup es key <;> simp [found] at test ⊢

theorem error_not_ok (value : Term) : Erlang.erlang.«=/=/2» (.atom "error") (.tuple #[.atom "ok", value]) = .ok (.atom "true") := by
  have apart : ¬ (.atom "error" ≐ .tuple #[.atom "ok", value]) := fun same => by
    have flipped := (compareExact_eq_atom _ _).mp (compareExact_eq_symm same)
    contradiction
  simp [apart]

theorem ok_not_nil {value : Term} (some : value ≠ .atom "nil") :
    Erlang.erlang.«=/=/2» (.tuple #[.atom "ok", value]) (.tuple #[.atom "ok", .atom "nil"]) = .ok (.atom "true") := by
  have apart : ¬ (.tuple #[.atom "ok", value] ≐ .tuple #[.atom "ok", .atom "nil"]) := fun same => by
    rw [compareExact_tuple] at same
    revert same
    cases order : compareExact (fuel value (.atom "nil")) value (.atom "nil") <;> simp [List.compareLex, order]
    exact some ((compareExact_eq_atom _ _).mp order)
  simp only [Erlang.erlang.«=/=/2», equalExact_eq_decide, apart]
  rfl

/-- The result of `Map.fetch/2`. -/
def fetched : Option Term → Term
  | some value => .tuple #[.atom "ok", value]
  | none => .atom "error"

theorem find_eq (es : List (Term × Term)) (key : Term) :
    Erlang.maps.«find/2» key (.map es) = .ok (fetched (mapLookup es key)) := by
  cases found : mapLookup es key <;> simp [Erlang.maps.«find/2», found, fetched]

theorem is_key_iff (es : List (Term × Term)) (q : Term) :
    (∃ k ∈ (mapEntries es).map Prod.fst, q ≐ k) ↔ (mapLookup es q).isSome := by
  rw [← mapLookup_mapEntries, mapLookup_isSome]
  simp

/-- The result of `Enum.reduce/3` for a list with one element. -/
theorem enum_reduce_one (value acc result : Term) (name : String) (captured : Array Term) (depth : Nat)
    (step : (calls depth).pure (.function Bool.false "Elixir.Shoddy.Maps" name 2 captured) #[value, acc] = .ok result) :
    Elixir.Enum.«reduce/3» (calls depth) (Term.list [value]) acc
      (.function Bool.false "Elixir.Shoddy.Maps" name 2 captured) = .ok result := by
  have binary : Erlang.erlang.«is_function/2» (.function Bool.false "Elixir.Shoddy.Maps" name 2 captured) (.integer 2) =
    .ok (.atom "true") := rfl
  simp [Elixir.Enum.«reduce/3», Elixir.Enum.«-reduce/3-lists^foldl/2-/3», step, binary]

/-- The entry of an old key in the part `changed` of a difference. -/
def change (new : List (Term × Term)) (e : Term × Term) : Option Term :=
  (mapLookup new e.1).bind fun v =>
    if equalExact (fuel e.2 v) e.2 v then none else some (.tuple #[e.2, v])

theorem change_step (new : List (Term × Term)) (e : Term × Term) (acc : Term) (depth : Nat) :
    (calls (depth + 1)).pure (.function Bool.false "Elixir.Shoddy.Maps" "-diff/2-fun-1-" 2 #[.map new]) #[pair e, acc] =
      .ok (match change new e with | some v => .cons (.tuple #[e.1, v]) acc | none => acc) := by
  rw [Erlang.program.«Elixir.Shoddy.Maps:-diff/2-fun-1-/2».pure]
  simp only [«-diff/2-fun-1-/3», find_eq, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok]
  apply enum_reduce_one
  rw [Erlang.program.«Elixir.Shoddy.Maps:-diff/2-fun-0-/2».pure]
  cases found : mapLookup new e.1 with
  | none => simp [change, found, fetched, «-diff/2-fun-0-/4»]
  | some v => by_cases same : e.2 ≐ v <;> simp [change, found, fetched, «-diff/2-fun-0-/4», same]

theorem diff_plain {old new : List (Term × Term)} (plain_old : Plain old) (plain_new : Plain new) :
    ∃ added removed changed,
      (∀ depth, «diff/2» (calls (depth + 2)) (.map old) (.map new) =
        .ok (.map [(.atom "added", .map added), (.atom "removed", .map removed), (.atom "changed", .map changed)])) ∧
      (∀ q, mapLookup added q = if (mapLookup old q).isSome then none else mapLookup new q) ∧
      (∀ q, mapLookup removed q = if (mapLookup new q).isSome then none else mapLookup old q) ∧
      ∀ q, mapLookup changed q = (mapLookup old q).bind fun v => change new (q, v) := by
  obtain ⟨added, add, added_eq⟩ := map_drop ((mapEntries old).map Prod.fst) new
  obtain ⟨removed, remove, removed_eq⟩ := map_drop ((mapEntries new).map Prod.fst) old
  have collected (depth : Nat) := enum_reduce_collect plain_old
    (.function Bool.false "Elixir.Shoddy.Maps" "-diff/2-fun-1-" 2 #[.map new]) (depth + 1) (change new)
    fun e acc => change_step new e acc depth
  refine ⟨added, removed, mapPutAll [] (collect (change new) (mapEntries old)), fun depth => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · have pairs := from_pairs (collect (change new) (mapEntries old))
    rcases plain_old.cases with none | ⟨v, some, other, -⟩ <;>
      rcases plain_new.cases with none' | ⟨w, some', other', -⟩ <;>
      simp only [«diff/2», Lynx.Except.guard_eq, Erlang.erlang.«is_map/1».eq_1, *, Term.true, Term.false, Lynx.Except.andAlso_true,
        Lynx.Except.andAlso_false, Lynx.Except.tryWith_ok, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok, Option.isSome_none, Option.isSome_some, ite_true,
        Bool.false_eq_true, ite_false,
        Erlang.erlang.«is_map_key/2», Erlang.erlang.«map_get/2», Erlang.erlang.«not/1», reverse_list, List.reverse_reverse,
        Erlang.maps.«keys/1»]
  · simp only [added_eq, is_key_iff]
  · simp only [removed_eq, is_key_iff]
  · exact lookup_collected (change new) old q fun k v same => by simp only [change, mapLookup_congr same new]

theorem no_change {es : List (Term × Term)} (q : Term) :
    ((mapLookup es q).bind fun v => change es (q, v)) = none := by
  cases found : mapLookup es q <;> simp [change, found]

theorem patch_plain {old new added removed changed : List (Term × Term)}
    (removed_eq : ∀ q, mapLookup removed q = if (mapLookup new q).isSome then none else mapLookup old q)
    (changed_eq : ∀ q, mapLookup changed q = (mapLookup old q).bind fun v => change new (q, v))
    (added_eq : ∀ q, mapLookup added q = if (mapLookup old q).isSome then none else mapLookup new q) (depth : Nat)
    (deep : (mapEntries changed).length < depth) :
    ∃ out, «patch/2» (calls (depth + 1)) (.map old)
        (.map [(.atom "added", .map added), (.atom "removed", .map removed), (.atom "changed", .map changed)]) =
          .ok (.map out) ∧ ∀ q, Option.Rel (· ≐ ·) (mapLookup out q) (mapLookup new q) := by
  obtain ⟨dropped, drop, dropped_eq⟩ := map_drop ((mapEntries removed).map Prod.fst) old
  let f : Term := .function Bool.false "Elixir.Shoddy.MapsLawsTest" "-patch/2-fun-0-" 1 #[]
  let last (e : Term × Term) : Term := match e.2 with | .tuple ⟨[_, v]⟩ => v | v => v
  have shape {q v : Term} (found : mapLookup changed q = some v) :
      ∃ a b, v = .tuple #[a, b] ∧ mapLookup old q = some a ∧ mapLookup new q = some b := by
    rw [changed_eq, Option.bind_eq_some_iff] at found
    obtain ⟨a, there, made⟩ := found
    simp only [change, Option.bind_eq_some_iff] at made
    obtain ⟨b, here, made⟩ := made
    split at made
    · contradiction
    · exact ⟨a, b, (Option.some.inj made).symm, there, here⟩
  have plain : Plain changed := fun name found => by
    obtain ⟨_, _, same, -⟩ := shape found
    contradiction
  have mapped := map_new plain f last (depth + 1) rfl (fun e member depth => by
    obtain ⟨a, b, same, -⟩ := shape (mapLookup_of_mem_mapEntries member)
    simp [f, last, pair, same, «-patch/2-fun-0-/1»]) (by omega)
  refine ⟨mapPutAll (mapPutAll dropped added.reverse) (mapPutAll [] (collect (fun e => some (last e)) (mapEntries changed))).reverse,
    ?_, fun q => ?_⟩
  · simp [«patch/2», getMapKeys, Erlang.maps.«keys/1», drop, Erlang.maps.«merge/2», mapped, f]
  · rw [mapLookup_mapPutAll_reverse, mapLookup_append, mapLookup_mapPutAll_reverse, mapLookup_append, dropped_eq,
      lookup_collected (fun e => some (last e)) changed q fun _ _ _ => rfl, added_eq]
    simp only [is_key_iff, removed_eq]
    have found := changed_eq q
    cases before : mapLookup old q with
    | none => cases after : mapLookup new q <;> simp [found, before]
    | some a =>
      cases after : mapLookup new q with
      | none => simp [found, before, change, after]
      | some b => by_cases same : a ≐ b <;> simp [found, before, change, after, same, last]

theorem not_plain {es : List (Term × Term)} (other : ¬ Plain es) : ∃ name, mapLookup es struct = some (.atom name) := by
  simpa [Plain] using other

theorem of_map_values {value f out : Term} {d : Dispatcher} (returned : «map_values/2» d value f = .ok out) :
    ∃ es, value = .map es ∧ Plain es ∧
      Elixir.Map.«new/2» d (.map es) (.function Bool.false "Elixir.Shoddy.Maps" "-map_values/2-fun-0-" 1 #[f]) = .ok out := by
  cases value with
  | map es =>
    by_cases plain : Plain es
    · refine ⟨es, rfl, plain, ?_⟩
      have total : Erlang.erlang.«is_function/2» f (.integer 1) = .ok (.atom "true") ∨
          Erlang.erlang.«is_function/2» f (.integer 1) = .ok (.atom "false") := by
        cases f <;> simp [Erlang.erlang.«is_function/2», Term.true, Term.false]
        omega
      rcases plain.cases with none | ⟨v, some, other, -⟩ <;> rcases total with unary | unary <;>
        simp [«map_values/2», *] at returned <;> exact returned
    · obtain ⟨name, found⟩ := not_plain plain
      simp [«map_values/2», found] at returned
  | _ => simp [«map_values/2»] at returned

theorem keyed_pairs (es : List (Term × Term)) (vs : List Term) (length : vs.length = es.length)
    (keyed : ∀ p ∈ es.zip vs, ∃ v, p.2 = .tuple #[p.1.1, v]) :
    ∃ ps : List (Term × Term), vs = ps.map pair ∧ ps.map Prod.fst = es.map Prod.fst := by
  induction es generalizing vs with
  | nil => exact ⟨[], by simpa using length, rfl⟩
  | cons e rest ih =>
    cases vs with
    | nil => simp at length
    | cons v vs =>
      obtain ⟨w, same⟩ := keyed (e, v) (by simp)
      obtain ⟨ps, rfl, keys⟩ := ih vs (by simpa using length) fun p member => keyed p (by simp [member])
      exact ⟨(e.1, w) :: ps, by simp [pair, ← same], by simp [keys]⟩

theorem map_values_ok {es : List (Term × Term)} (plain : Plain es) {f out : Term} {depth : Nat}
    (returned : Elixir.Map.«new/2» (calls depth) (.map es)
      (.function Bool.false "Elixir.Shoddy.Maps" "-map_values/2-fun-0-" 1 #[f]) = .ok out) :
    ∃ values, out = .map values ∧ ∀ q, (mapLookup values q).isSome = (mapLookup es q).isSome := by
  rw [map_new_eq plain _ depth rfl, Lynx.Except.bind_eq_ok] at returned
  obtain ⟨pairs, listed, made⟩ := returned
  obtain ⟨vs, rfl, length, all⟩ := do_map_ok _ _ _ depth listed
  obtain ⟨ps, rfl, keys⟩ := keyed_pairs (mapEntries es) vs length fun p member => by
    obtain ⟨depth, called⟩ := all p member
    cases depth with
    | zero => cases called
    | succ depth =>
      rw [Erlang.program.«Elixir.Shoddy.Maps:-map_values/2-fun-0-/1».pure] at called
      simp only [«-map_values/2-fun-0-/2», Lynx.Except.bind_eq_ok] at called
      obtain ⟨v, -, same⟩ := called
      exact ⟨v, (Except.ok.inj same).symm⟩
  rw [from_pairs] at made
  cases made
  have shown : Distinct (mapEntries es) := mapEntries_distinct es
  have distinct : Distinct ps := by
    have split (l : List (Term × Term)) : Distinct l ↔ (l.map Prod.fst).Pairwise fun a b => ¬ (a ≐ b) := by
      rw [List.pairwise_map]
    rwa [split, keys, ← split]
  have there (l : List (Term × Term)) (q : Term) :
      (mapLookup l q).isSome = Bool.true ↔ ∃ k ∈ l.map Prod.fst, q ≐ k := by
    simp [mapLookup_isSome]
  refine ⟨_, rfl, fun q => ?_⟩
  rw [lookup_putAll distinct, ← mapLookup_mapEntries es, Bool.eq_iff_iff, there, there, keys]

theorem of_invert {value out : Term} {d : Dispatcher} (returned : «invert/1» d value = .ok out) :
    ∃ es, value = .map es ∧ Plain es := by
  cases value with
  | map es =>
    by_cases plain : Plain es
    · exact ⟨es, rfl, plain⟩
    · obtain ⟨name, found⟩ := not_plain plain
      simp [«invert/1», found] at returned
  | _ => simp [«invert/1»] at returned

/-- Each value as a key, and each key as a value. -/
def swapped (es : List (Term × Term)) : List (Term × Term) := (mapEntries es).map fun e => (e.2, e.1)

theorem invert_eq {es : List (Term × Term)} (plain : Plain es) (distinct : Distinct es) (depth : Nat) :
    «invert/1» (calls (depth + 2)) (.map es) =
      «new_map!/3» (calls (depth + 2)) (Term.list ((swapped es).map pair)) (.integer es.length)
        (.function Bool.false "Elixir.Shoddy.Maps" "-invert/1-fun-0-" 0 #[.map es]) := by
  have mapped := enum_map plain (.function Bool.false "Elixir.Shoddy.Maps" "-invert/1-fun-1-" 1 #[]) depth
  have all (l : List (Term × Term)) : (l.mapM fun e => (calls depth).pure
      (.function Bool.false "Elixir.Shoddy.Maps" "-invert/1-fun-1-" 1 #[]) #[pair e]) =
        .ok ((l.map fun e => (e.2, e.1)).map pair) := by
    induction l with
    | nil => rfl
    | cons e rest ih =>
      rw [List.mapM_cons, ih, Erlang.program.«Elixir.Shoddy.Maps:-invert/1-fun-1-/1».pure]
      rfl
  rw [all] at mapped
  have size := size_distinct distinct
  rcases plain.cases with none | ⟨v, some, other, -⟩ <;>
    simp only [«invert/1», Lynx.Except.guard_eq, Erlang.erlang.«is_map/1».eq_1, *, Term.true, Term.false,
      Lynx.Except.andAlso_true, Lynx.Except.tryWith_ok, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok, Option.isSome_none,
      Option.isSome_some, ite_true, Bool.false_eq_true, ite_false, Erlang.erlang.«is_map_key/2», Erlang.erlang.«map_get/2»,
      Erlang.erlang.«not/1», swapped]

theorem new_map_ok {ps : List (Term × Term)} {n : Nat} {f out : Term} {d : Dispatcher}
    (returned : «new_map!/3» d (Term.list (ps.map pair)) (.integer n) f = .ok out) :
    out = .map (mapPutAll [] ps) ∧ mapLookup (mapPutAll [] ps) struct = none ∧ (mapPutAll [] ps).length = n := by
  have size := size_distinct (distinct_putAll ps)
  cases found : mapLookup (mapPutAll [] ps) struct with
  | some v => simp [«new_map!/3», new_pairs, found, «raise_struct_key!/0», Lynx.Except.bind_eq_ok] at returned
  | none =>
    by_cases same : (mapPutAll [] ps).length = n
    · simp only [«new_map!/3», new_pairs, Lynx.Except.ok_bind, size] at returned
      simp [found, same] at returned
      exact ⟨returned.symm, rfl, same⟩
    · have other : ¬ ((mapPutAll [] ps).length : Int) = n := by omega
      simp only [«new_map!/3», new_pairs, Lynx.Except.ok_bind, size] at returned
      simp [found, other, Lynx.Except.bind_eq_ok] at returned

theorem new_map_of {ps : List (Term × Term)} (distinct : Distinct ps) (none : mapLookup ps struct = none) (f : Term) (d : Dispatcher) :
    «new_map!/3» d (Term.list (ps.map pair)) (.integer ps.length) f = .ok (.map (mapPutAll [] ps)) := by
  have size := size_distinct (distinct_putAll ps)
  have length := length_putAll distinct
  simp only [«new_map!/3», new_pairs, Lynx.Except.ok_bind, size]
  simp [lookup_putAll distinct, none, length]

theorem mem_entries {es : List (Term × Term)} {q v : Term} (found : mapLookup es q = some v) :
    ∃ e ∈ mapEntries es, q ≐ e.1 ∧ e.2 = v := by
  rw [← mapLookup_mapEntries] at found
  exact mem_of_lookup found

theorem invert_twice {es back : List (Term × Term)} (distinct : Distinct (swapped es))
    (back_eq : back = mapPutAll [] (swapped es)) :
    Distinct (swapped back) ∧ ∀ q, Option.Rel (· ≐ ·) (mapLookup (swapped back) q) (mapLookup es q) := by
  have lookup_back (q : Term) : mapLookup back q = mapLookup (swapped es) q := by rw [back_eq, lookup_putAll distinct]
  have origin {e : Term × Term} (member : e ∈ mapEntries back) :
      ∃ r ∈ mapEntries es, r.1 = e.2 ∧ e.1 ≐ r.2 := by
    have found := mapLookup_of_mem_mapEntries member
    rw [lookup_back] at found
    obtain ⟨s, there, same, value⟩ := mem_of_lookup found
    obtain ⟨r, inside, rfl⟩ := List.mem_map.mp there
    exact ⟨r, inside, value, same⟩
  have key_value {k v w : Term} (first : mapLookup es k = some v) {k' : Term} (second : mapLookup es k' = some w)
      (same : k ≐ k') : v = w := by
    rw [mapLookup_congr same, second] at first
    exact (Option.some.inj first).symm
  have distinct_back : Distinct (swapped back) := by
    have shown : Distinct (mapEntries back) := mapEntries_distinct back
    refine List.pairwise_map.mpr (shown.imp_of_mem fun {a b} there_a there_b apart same => apart ?_)
    obtain ⟨r, inside, key, value⟩ := origin there_a
    obtain ⟨s, inside', key', value'⟩ := origin there_b
    have equal := key_value (mapLookup_of_mem_mapEntries inside) (mapLookup_of_mem_mapEntries inside') (by rw [key, key']; exact same)
    rw [← equal] at value'
    exact compareExact_eq_trans value (compareExact_eq_symm value')
  refine ⟨distinct_back, fun q => ?_⟩
  cases found : mapLookup (swapped back) q with
  | some k =>
    obtain ⟨s, there, same, rfl⟩ := mem_of_lookup found
    obtain ⟨e, member, rfl⟩ := List.mem_map.mp there
    obtain ⟨r, inside, key, value⟩ := origin member
    rw [mapLookup_congr same, ← key, mapLookup_of_mem_mapEntries inside]
    exact .some value
  | none =>
    cases original : mapLookup es q with
    | none => exact .none
    | some v =>
      obtain ⟨r, inside, same, rfl⟩ := mem_entries original
      have there := lookup_of_mem distinct (List.mem_map_of_mem (f := fun e : Term × Term => (e.2, e.1)) inside)
      rw [← lookup_back] at there
      obtain ⟨e, member, -, value⟩ := mem_entries there
      have other : mapLookup (swapped back) q = some e.1 := by
        have again := lookup_of_mem distinct_back (List.mem_map_of_mem (f := fun e : Term × Term => (e.2, e.1)) member)
        rwa [value, ← mapLookup_congr same] at again
      rw [found] at other
      contradiction

theorem get_or_put_there {es : List (Term × Term)} (plain : Plain es) {key value f : Term} (found : mapLookup es key = some value)
    (nullary : Erlang.erlang.«is_function/2» f (.integer 0) = .ok (.atom "true")) (d : Dispatcher) :
    «get_or_put_lazy/3» d (.map es) key f = .ok (.tuple #[value, .map es]) := by
  rcases plain.cases with none | ⟨v, some, other, -⟩ <;> simp [«get_or_put_lazy/3», getMapKeys_single, *]

theorem of_get_or_put {input key f out : Term} {d : Dispatcher} (returned : «get_or_put_lazy/3» d input key f = .ok out) :
    ∃ value es, out = .tuple #[value, .map es] ∧ Plain es ∧ mapLookup es key = some value := by
  cases input with
  | map es =>
    by_cases plain : Plain es
    · have total : Erlang.erlang.«is_function/2» f (.integer 0) = .ok (.atom "true") ∨
          Erlang.erlang.«is_function/2» f (.integer 0) = .ok (.atom "false") := by
        cases f <;> simp [Erlang.erlang.«is_function/2», Term.true, Term.false]
        omega
      rcases total with nullary | nullary
      · cases found : mapLookup es key with
        | some value =>
          rw [get_or_put_there plain found nullary] at returned
          exact ⟨value, es, (Except.ok.inj returned).symm, plain, found⟩
        | none =>
          have rest : ∃ ok, «ensure_writable_key!/2» d (.map es) key = .ok ok ∧ ∃ value, out = .tuple #[value, .map (mapPut key value es)] := by
            rcases plain.cases with none | ⟨v, some, other, -⟩ <;>
              simp [«get_or_put_lazy/3», getMapKeys_single, *, Lynx.Except.bind_eq_ok] at returned <;>
              obtain ⟨⟨ok, written⟩, value, -, rfl⟩ := returned <;> exact ⟨ok, written, value, rfl⟩
          obtain ⟨ok, written, value, rfl⟩ := rest
          have name : ¬ (struct ≐ key) := fun same => by
            have same := (compareExact_eq_atom _ _).mp (compareExact_eq_symm same)
            subst same
            rcases plain.cases with none | ⟨v, some, other, -⟩ <;>
              simp [«ensure_writable_key!/2», «raise_struct_key!/0», *, Lynx.Except.bind_eq_ok] at written
          exact ⟨value, _, rfl, plain.of_same (by simp [name]), by simp⟩
      · rcases plain.cases with none | ⟨v, some, other, -⟩ <;> simp [«get_or_put_lazy/3», *] at returned
    · obtain ⟨name, found⟩ := not_plain plain
      simp [«get_or_put_lazy/3», found] at returned
  | _ => simp [«get_or_put_lazy/3»] at returned

theorem put_when_true {d : Dispatcher} {es : List (Term × Term)} {key value out : Term}
    (returned : «put_when/4» d (.map es) key value (.atom "true") = .ok out) : out = .map (mapPut key value es) := by
  simp [«put_when/4», Lynx.Except.bind_eq_ok] at returned
  exact returned.2.symm

/-- A path that has more than one key puts the new child map into the map. -/
theorem put_path_step {d : Dispatcher} {es : List (Term × Term)} {key rest value above out : Term} (longer : rest ≠ .nil)
    (returned : «put_path_at/4» d (.map es) (.cons key rest) value above = .ok out) :
    ∃ child new above, «put_path_at/4» d (.map child) rest value above = .ok new ∧
      out = .map (mapPut key new es) := by
  cases rest with
  | nil => contradiction
  | _ =>
  rw [«put_path_at/4».eq_def] at returned
  simp only [Lynx.Except.bind_eq_ok, getMapKeys_single] at returned
  obtain ⟨_, -, child, picked, new, inner, put⟩ := returned
  have shape : ∃ c, child = .map c := by
    cases found : mapLookup es key with
    | none => simp [found] at picked; exact ⟨_, picked.symm⟩
    | some v =>
      cases v with
      | map c => simp [found] at picked; exact ⟨_, picked.symm⟩
      | atom name =>
        by_cases nil : name = "nil"
        · simp [found, nil] at picked; exact ⟨_, picked.symm⟩
        · simp [found, nil, Lynx.Except.bind_eq_ok] at picked
      | _ => simp [found, Lynx.Except.bind_eq_ok] at picked
  obtain ⟨c, rfl⟩ := shape
  exact ⟨c, new, _, inner, (Except.ok.inj put).symm⟩

theorem get_path_step {es : List (Term × Term)} {key value : Term} (found : mapLookup es key = some value)
    (some : value ≠ .atom "nil") (rest default : Term) :
    «get_path_at/3» (.map es) (.cons key rest) default = «get_path_at/3» value rest default := by
  rw [«get_path_at/3».eq_def]
  simp [getMapKeys_single, found, some]

theorem get_put_path {d : Dispatcher} (rest : Term) {es : List (Term × Term)} {key value above out : Term} (some : value ≠ .atom "nil")
    (returned : «put_path_at/4» d (.map es) (.cons key rest) value above = .ok out) (default : Term) :
    ∃ new, out = .map new ∧ «get_path_at/3» out (.cons key rest) default = .ok value ∧
      ∀ q, ¬ (q ≐ key) → mapLookup new q = mapLookup es q := by
  match rest with
  | .nil =>
    rw [«put_path_at/4».eq_def] at returned
    cases put_when_true returned
    refine ⟨_, rfl, ?_, fun q other => by simp [other]⟩
    rw [get_path_step (by simp) some, «get_path_at/3».eq_def]
    rfl
  | .cons next tail =>
    obtain ⟨child, new, above, inner, rfl⟩ := put_path_step (by simp) returned
    obtain ⟨last, rfl, got, -⟩ := get_put_path tail some inner default
    refine ⟨_, rfl, ?_, fun q other => by simp [other]⟩
    rw [get_path_step (value := .map last) (by simp) (by simp)]
    exact got
  | .integer _ | .float _ | .atom _ | .bitstring .. | .tuple _ | .map _ | .function .. | .pid _ | .reference _ =>
    obtain ⟨child, new, above, inner, rfl⟩ := put_path_step (by simp) returned
    rw [«put_path_at/4».eq_def] at inner
    contradiction

theorem put_path_other {d : Dispatcher} (rest : Term) {es : List (Term × Term)} {key value above out : Term}
    (returned : «put_path_at/4» d (.map es) (.cons key rest) value above = .ok out) :
    ∃ v, out = .map (mapPut key v es) := by
  match rest with
  | .nil =>
    rw [«put_path_at/4».eq_def] at returned
    exact ⟨_, put_when_true returned⟩
  | .cons next tail =>
    obtain ⟨child, new, above, inner, rfl⟩ := put_path_step (by simp) returned
    exact ⟨_, rfl⟩
  | .integer _ | .float _ | .atom _ | .bitstring .. | .tuple _ | .map _ | .function .. | .pid _ | .reference _ =>
    obtain ⟨child, new, above, inner, rfl⟩ := put_path_step (by simp) returned
    rw [«put_path_at/4».eq_def] at inner
    contradiction

theorem of_put_path {d : Dispatcher} {input path value out : Term} (returned : «put_path/3» d input path value = .ok out) :
    ∃ es key rest, input = .map es ∧ path = .cons key rest ∧ «put_path_at/4» d (.map es) (.cons key rest) value .nil = .ok out := by
  unfold «put_path/3» at returned
  split at returned
  · exact ⟨_, _, _, rfl, rfl, returned⟩
  · contradiction

/-- The binary elements of a list, in the reverse order. The last tail can be any term. -/
def binaries : Term → List Term → List Term
  | .cons (.bitstring bytes 0 valid) rest, kept => binaries rest (.bitstring bytes 0 valid :: kept)
  | .cons _ rest, kept => binaries rest kept
  | _, kept => kept

/-- The result of `text_value/1`. -/
def text_of : Term → Term
  | .bitstring bytes 0 valid => .bitstring bytes 0 valid
  | .cons first rest => Term.list (binaries (.cons first rest) []).reverse
  | .nil => .nil
  | _ => .atom "nil"

theorem enum_reverse (d : Dispatcher) (vs : List Term) : Elixir.Enum.«reverse/1» d (Term.list vs) = .ok (Term.list vs.reverse) := by
  match vs with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest =>
    have reversed := Erlang.lists.«reverse/2_lists» (c :: rest) [b, a]
    simpa [Elixir.Enum.«reverse/1»] using reversed

theorem text_elements_eq (d : Dispatcher) (value : Term) (kept : List Term) :
    «text_elements/2» d value (Term.list kept) = .ok (Term.list (binaries value kept).reverse) := by
  fun_induction binaries value kept with
  | case1 => rw [«text_elements/2».eq_def]; simp_all
  | case2 => rw [«text_elements/2».eq_def]; simp_all
  | case3 => rw [«text_elements/2».eq_def]; simp_all [enum_reverse]

theorem text_value_eq (d : Dispatcher) (value : Term) : «text_value/1» d value = .ok (text_of value) := by
  unfold text_of
  split
  · rfl
  · rename_i first rest
    have made := text_elements_eq d (.cons first rest) []
    simpa [«text_value/1»] using made
  · have made := text_elements_eq d .nil []
    simpa [«text_value/1», binaries] using made
  · rename_i binary cons nil
    cases value with
    | bitstring bytes bits valid =>
      by_cases aligned : bits = 0
      · subst aligned; exact absurd rfl (binary bytes valid)
      · simp [«text_value/1»]
    | cons a b => exact absurd rfl (cons a b)
    | nil => exact absurd rfl nil
    | _ => simp [«text_value/1»]

def is_text : Term → Bool
  | .bitstring _ 0 _ => Bool.true
  | _ => Bool.false

theorem binaries_text (value : Term) (kept : List Term) (all : ∀ v ∈ kept, is_text v) : ∀ v ∈ binaries value kept, is_text v := by
  fun_induction binaries value kept with
  | case1 bytes valid rest kept ih =>
    exact ih fun v member => by
      rcases List.mem_cons.mp member with rfl | member
      · rfl
      · exact all v member
  | case2 _ _ _ _ ih => exact ih all
  | case3 => exact all

theorem binaries_list (vs kept : List Term) (all : ∀ v ∈ vs, is_text v) : binaries (Term.list vs) kept = vs.reverse ++ kept := by
  induction vs generalizing kept with
  | nil => simp [binaries]
  | cons v rest ih =>
    have text := all v (by simp)
    unfold is_text at text
    split at text
    · rw [Term.list_cons, binaries, ih _ fun v member => all v (by simp [member])]
      simp
    · contradiction

theorem text_of_twice (value : Term) : text_of (text_of value) = text_of value := by
  have listed (vs : List Term) (all : ∀ v ∈ vs, is_text v) : text_of (Term.list vs) = Term.list vs := by
    cases vs with
    | nil => rfl
    | cons v rest =>
      have same := binaries_list (v :: rest) [] all
      rw [Term.list_cons] at same ⊢
      simp only [text_of]
      rw [same]
      simp
  cases value with
  | cons first rest =>
    simp only [text_of]
    exact listed _ fun v member => binaries_text _ [] (by simp) v (List.mem_reverse.mp member)
  | bitstring bytes bits valid =>
    by_cases aligned : bits = 0
    · subst aligned; rfl
    · simp [text_of, aligned]
  | _ => rfl

theorem text_same {a b : Term} (text : is_text b) (same : a ≐ b) : a = b := by
  cases b with
  | bitstring bytes bits valid =>
    by_cases aligned : bits = 0
    · subst aligned
      obtain ⟨other, other_bits, other_valid, rfl⟩ := bitstring_compareExact_eq _ _ _ _ (compareExact_eq_symm same)
      rw [compareExact_step] at same
      simp only [Compare.compareStep] at same
      obtain ⟨rfl, rfl⟩ := Bitstring.eq_of_toBits_eq other_valid valid (Std.LawfulEqCmp.eq_of_compare same)
      rfl
    · simp [is_text, aligned] at text
  | _ => simp [is_text] at text

/-- The value that `text_fields/1` keeps for an entry. -/
def text_entry (e : Term × Term) : Option Term :=
  if is_text e.1 then if absent (text_of e.2) then none else some (text_of e.2) else none

theorem text_step (e : Term × Term) (acc : Term) (depth : Nat) :
    (calls (depth + 1)).pure (.function Bool.false "Elixir.Shoddy.Maps" "-text_fields/1-fun-0-" 2 #[]) #[pair e, acc] =
      .ok (match text_entry e with | some v => .cons (.tuple #[e.1, v]) acc | none => acc) := by
  rw [Erlang.program.«Elixir.Shoddy.Maps:-text_fields/1-fun-0-/2».pure]
  have test : Erlang.erlang.«is_binary/1» e.1 = .ok (.atom (if is_text e.1 then "true" else "false")) := by
    unfold is_text
    split <;> simp_all [Erlang.erlang.«is_binary/1», Term.true, Term.false]
  have never : text_of e.2 ≠ .atom "false" := by
    unfold text_of
    split <;> simp
    cases (binaries _ _).reverse <;> simp
  cases text : is_text e.1 <;> cases none : absent (text_of e.2) <;> simp [absent] at none <;>
    simp [«-text_fields/1-fun-0-/2», text_entry, test, text, text_value_eq, never, none, absent]

theorem text_respects (q k v : Term) (same : q ≐ k) : text_entry (k, v) = text_entry (q, v) := by
  cases text : is_text k with
  | true => rw [text_same text same]
  | false =>
    cases other : is_text q with
    | true => rw [text_same other (compareExact_eq_symm same)]
    | false => simp [text_entry, text, other]

theorem text_fields_plain {es : List (Term × Term)} (plain : Plain es) :
    ∃ out, (∀ depth, «text_fields/1» (calls (depth + 2)) (.map es) = .ok (.map out)) ∧ Plain out ∧
      ∀ q, mapLookup out q = (mapLookup es q).bind fun v => text_entry (q, v) := by
  have lookup (q : Term) := lookup_collected text_entry es q fun k v same => text_respects q k v same
  refine ⟨_, fun depth => ?_, .of_none ?_, lookup⟩
  · have collected := enum_reduce_collect plain
      (.function Bool.false "Elixir.Shoddy.Maps" "-text_fields/1-fun-0-" 2 #[]) (depth + 1) text_entry
      fun e acc => text_step e acc depth
    have pairs := from_pairs (collect text_entry (mapEntries es))
    rcases plain.cases with none | ⟨v, some, other, -⟩ <;> simp [«text_fields/1», reverse_list, *]
  · rw [lookup]
    cases mapLookup es struct <;> simp [text_entry, is_text]

theorem text_fields_other {input : Term} (other : ∀ es, input = .map es → ¬ Plain es) (d : Dispatcher) :
    «text_fields/1» d input = .ok (.map []) := by
  cases input with
  | map es =>
    obtain ⟨name, found⟩ := not_plain (other es rfl)
    simp [«text_fields/1», found]
  | _ => simp [«text_fields/1»]

end Elixir.Shoddy.MapsLawsTest
