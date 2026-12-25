module

public import MapsSpecs
public import ListKeys

@[expose] public section

/-! The functions of `Shoddy.Maps` that operate on a list of keys. -/

namespace Elixir.Shoddy.MapsLawsTest

open Lynx Lynx.Term Elixir.Shoddy.Maps

/-- The atom of a boolean. -/
def truth (value : Bool) : Term := .atom (if value then "true" else "false")

theorem enum_in (d : Dispatcher) (q : Term) (keys : List Term) :
    Elixir.Enum.«__in__/2» d q (Term.list keys) = .ok (truth (among keys q)) := by
  simp only [Elixir.Enum.«__in__/2», Erlang.erlang.«is_list/1_list», Lynx.Except.guard_ok, Erlang.lists.«member/2_list»]
  cases found : among keys q with
  | true => simp [(among_iff keys q).mp found, truth]
  | false =>
    have none : ¬ ∃ k ∈ keys, k ≐ q := fun some => by simp [(among_iff keys q).mpr some] at found
    simp [none, truth]

theorem of_proper {keys : Term} (test : (Elixir.List.«improper?/1» keys >>= Erlang.erlang.«not/1») = .ok (.atom "true")) :
    ∃ xs, keys = Term.list xs := by
  cases counted : Erlang.erlang.«length/1» keys with
  | ok n =>
    obtain ⟨xs, rfl, -⟩ := Erlang.erlang.«length/1_eq_ok».mp counted
    exact ⟨xs, rfl⟩
  | error e =>
    cases keys <;> cases e <;> simp_all [Elixir.List.«improper?/1», Erlang.erlang.«not/1»]

/-- The value of the key is not nil. -/
def has_value (es : List (Term × Term)) (k : Term) : Bool := (mapLookup es k).any (!absent ·)

abbrev present (es : List (Term × Term)) : Term := .function Bool.false "Elixir.Shoddy.Maps" "-present_keys/2-fun-0-" 1 #[.map es]

theorem present_step (es : List (Term × Term)) (k : Term) : «-present_keys/2-fun-0-/2» (.map es) k =
    match mapLookup es k with
    | some _ => .ok (truth (!has_value es k))
    | none => .error (.error (.tuple #[.atom "badkey", k])) := by
  cases found : mapLookup es k with
  | none => simp [«-present_keys/2-fun-0-/2», Erlang.erlang.«map_get/2», found]
  | some v => cases none : absent v <;> simp [absent] at none <;>
      simp [«-present_keys/2-fun-0-/2», Erlang.erlang.«map_get/2», Erlang.erlang.«==/2», found, truth, has_value, absent, none]

theorem reject_present (es : List (Term × Term)) (keys : List Term) (all : ∀ k ∈ keys, (mapLookup es k).isSome) (depth : Nat) :
    Elixir.Enum.«reject_list/2» (calls depth) (Term.list keys) (present es) = .ok (Term.list (keys.filter (has_value es))) := by
  induction keys with
  | nil => rfl
  | cons k rest ih =>
    have others := ih fun k member => all k (by simp [member])
    obtain ⟨v, there⟩ := Option.isSome_iff_exists.mp (all k (by simp))
    cases kept : has_value es k <;> simp [Elixir.Enum.«reject_list/2», present_step, there, kept, truth, others]

theorem of_reject_present (es : List (Term × Term)) {keys out : Term} {depth : Nat}
    (returned : Elixir.Enum.«reject_list/2» (calls depth) keys (present es) = .ok out) :
    ∃ xs, keys = Term.list xs ∧ ∀ k ∈ xs, (mapLookup es k).isSome := by
  induction keys generalizing out with
  | cons k rest _ ih =>
    rw [Elixir.Enum.«reject_list/2»] at returned
    cases there : mapLookup es k with
    | none => simp [present_step, there] at returned
    | some v =>
      have others : ∃ out, Elixir.Enum.«reject_list/2» (calls depth) rest (present es) = .ok out := by
        cases kept : has_value es k <;> simp [present_step, there, kept, truth, Lynx.Except.bind_eq_ok] at returned
        · exact ⟨_, returned⟩
        · exact ⟨_, returned.choose_spec.1⟩
      obtain ⟨_, others⟩ := others
      obtain ⟨xs, rfl, all⟩ := ih others
      exact ⟨k :: xs, rfl, by simpa [there] using all⟩
  | nil => exact ⟨[], rfl, by simp⟩
  | _ => simp [Elixir.Enum.«reject_list/2»] at returned

theorem present_eq (es : List (Term × Term)) (keys : List Term) (all : ∀ k ∈ keys, (mapLookup es k).isSome) (depth : Nat) :
    «present_keys/2» (calls depth) (.map es) (Term.list keys) = .ok (Term.list (keys.filter (has_value es))) := by
  simp [«present_keys/2», Elixir.Enum.«reject/2», reject_present es keys all]

theorem of_present {map keys out : Term} {depth : Nat} (returned : «present_keys/2» (calls depth) map keys = .ok out) :
    ∃ es xs, map = .map es ∧ keys = Term.list xs ∧ ∀ k ∈ xs, (mapLookup es k).isSome := by
  cases map with
  | map es =>
    have listed : Erlang.erlang.«is_list/1» keys = .ok (.atom "true") := by
      cases keys <;> first | rfl | simp [«present_keys/2»] at returned
    simp [«present_keys/2», Elixir.Enum.«reject/2», listed] at returned
    obtain ⟨xs, rfl, all⟩ := of_reject_present es returned
    exact ⟨es, xs, rfl, rfl, all⟩
  | _ => simp [«present_keys/2»] at returned

theorem plain_true {es : List (Term × Term)} (plain : Plain es) : «plain?/1» (.map es) = .ok (.atom "true") := by
  rcases plain.cases with none | ⟨v, some, other, -⟩ <;> simp [«plain?/1», getMapKeys_single, *]

theorem enum_reject (d : Dispatcher) (f : Term) (test : Term → Bool) (keys : List Term)
    (decides : ∀ k, d.pure f #[k] = .ok (truth (test k))) :
    Elixir.Enum.«reject/2» d (Term.list keys) f = .ok (Term.list (keys.filter (!test ·))) := by
  have loop : Elixir.Enum.«reject_list/2» d (Term.list keys) f = .ok (Term.list (keys.filter (!test ·))) := by
    induction keys with
    | nil => rfl
    | cons k rest ih => cases kept : test k <;> simp_all [Elixir.Enum.«reject_list/2», truth]
  simp [Elixir.Enum.«reject/2», loop]

theorem enum_uniq (keys : List Term) (depth : Nat) :
    Elixir.Enum.«uniq/1» (calls depth) (Term.list keys) = .ok (Term.list (uniq (fun _ => Bool.false) keys)) := by
  have loop (seen : List (Term × Term)) (marked : ∀ k v, mapLookup seen k = some v → v = .atom "true") :
      Elixir.Enum.«uniq_list/3» (calls depth) (Term.list keys) (.map seen) (.function Bool.false "Elixir.Enum" "-uniq/1-fun-0-" 1 #[]) =
        .ok (Term.list (uniq (fun q => (mapLookup seen q).isSome) keys)) := by
    induction keys generalizing seen with
    | nil => rfl
    | cons k rest ih =>
      cases found : mapLookup seen k with
      | none =>
        have next := ih (mapPut k (.atom "true") seen) fun q v there => by
          rw [mapLookup_mapPut] at there
          split at there
          · exact (Option.some.inj there).symm
          · exact marked q v there
        have same : (fun q => (mapLookup (mapPut k (.atom "true") seen) q).isSome) =
            fun q => (mapLookup seen q).isSome || decide (q ≐ k) := by
          funext q
          by_cases hit : q ≐ k <;> simp [hit]
        rw [same] at next
        simp [Elixir.Enum.«uniq_list/3», Elixir.Enum.«-uniq/1-fun-0-/1», getMapKeys_single, found, uniq, Erlang.maps.«put/3», next]
      | some v =>
        obtain rfl := marked k v found
        simp [Elixir.Enum.«uniq_list/3», Elixir.Enum.«-uniq/1-fun-0-/1», getMapKeys_single, found, uniq, ih seen marked]
  have start := loop [] (by simp [mapLookup])
  simpa [Elixir.Enum.«uniq/1», Elixir.Enum.«uniq_by/2», mapLookup] using start

theorem map_take (es : List (Term × Term)) (keys : List Term) (depth : Nat) :
    Elixir.Map.«take/2» (calls (depth + 1)) (.map es) (Term.list keys) = .ok (.map (mapPutAll [] (taken es keys).reverse)) := by
  have loop (kept : List (Term × Term)) :
      Elixir.Map.«take/3» (Term.list keys) (.map es) (Term.list (kept.map pair)) =
        .ok (.map (mapPutAll [] ((taken es keys).reverse ++ kept))) := by
    induction keys generalizing kept with
    | nil =>
      cases kept with
      | nil => rfl
      | cons e rest => exact from_pairs (e :: rest)
    | cons k rest ih =>
      cases found : mapLookup es k with
      | none => simpa [Elixir.Map.«take/3», getMapKeys_single, found, taken] using ih kept
      | some v => simpa [Elixir.Map.«take/3», getMapKeys_single, found, taken] using ih ((k, v) :: kept)
  have start := loop []
  simp only [List.map_nil, List.append_nil] at start
  rw [Elixir.Map.«take/2».eq_def]
  simpa [Dispatcher.ofTable, Dispatcher.step] using start

/-- The result of `fetch_keys/2` for the entries that it can read. -/
def fetched_keys (fs : List (Term × Term)) (keys : List Term) : Term :=
  match uniq (fun _ => Bool.false) (keys.filter fun k => !(mapLookup fs k).isSome) with
  | [] => .tuple #[.atom "ok", .map (mapPutAll [] (taken fs keys).reverse)]
  | missing => .tuple #[.atom "error", .tuple #[.atom "missing_keys", Term.list missing]]

/-- The entries that `fetch_keys/2` can read. -/
theorem fields (es : List (Term × Term)) : ∃ fs, Plain fs ∧ (Plain es → fs = es) ∧ (∀ q, ¬ (q ≐ struct) → mapLookup fs q = mapLookup es q) ∧
    (¬ Plain es → mapLookup fs struct = none) ∧ ∀ keys depth, «fetch_keys/2» (calls (depth + 1)) (.map es) (Term.list keys) =
      .ok (fetched_keys fs keys) := by
  have rest (fs : List (Term × Term)) (keys : List Term) (depth : Nat) :
      (do
        let kept ← Elixir.Enum.«reject/2» (calls (depth + 1)) (Term.list keys)
          (.function Bool.false "Elixir.Shoddy.Maps" "-fetch_keys/2-fun-0-" 1 #[.map fs])
        let missing ← Elixir.Enum.«uniq/1» (calls (depth + 1)) kept
        match missing with
        | .nil => do
          let out ← Elixir.Map.«take/2» (calls (depth + 1)) (.map fs) (Term.list keys)
          .ok (.tuple #[.atom "ok", out])
        | missing => .ok (.tuple #[.atom "error", .tuple #[.atom "missing_keys", missing]])) =
      (.ok (fetched_keys fs keys) : Except Exception Term) := by
    rw [enum_reject _ _ (fun k => (mapLookup fs k).isSome) keys fun k => by
      simp [«-fetch_keys/2-fun-0-/2», Erlang.erlang.«is_map_key/2», truth]
      cases mapLookup fs k <;> rfl]
    simp only [Lynx.Except.ok_bind, enum_uniq, map_take, fetched_keys]
    cases uniq (fun _ => Bool.false) (keys.filter fun k => !(mapLookup fs k).isSome) <;> rfl
  by_cases plain : Plain es
  · refine ⟨es, plain, fun _ => rfl, fun _ _ => rfl, fun other => absurd plain other, fun keys depth => ?_⟩
    have made := rest es keys depth
    rcases plain.cases with none | ⟨v, some, other, -⟩ <;> simp [«fetch_keys/2», getMapKeys_single, *] <;> exact made
  · obtain ⟨name, found⟩ := not_plain plain
    have gone (q : Term) : mapLookup (es.filter fun entry => !equalExact (fuel struct entry.1) struct entry.1) q =
        if q ≐ struct then none else mapLookup es q := by simp only [equalExact_eq_decide, mapLookup_filter]
    refine ⟨es.filter fun entry => !equalExact (fuel struct entry.1) struct entry.1, .of_none ((gone struct).trans (by simp)),
      fun other => absurd other plain, fun q other => (gone q).trans (by simp [other]), fun _ => (gone struct).trans (by simp), fun keys depth => ?_⟩
    have made := rest (es.filter fun entry => !equalExact (fuel struct entry.1) struct entry.1) keys depth
    simp [«fetch_keys/2», getMapKeys_single, Elixir.Map.«from_struct/1», Erlang.maps.«remove/2», found, -equalExact_eq_decide]
    exact made

end Elixir.Shoddy.MapsLawsTest
