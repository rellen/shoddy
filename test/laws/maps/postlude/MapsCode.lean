module

public import Entries
public import Erlang.program

@[expose] public section

/-! Facts about the translated code of the modules Enum and Map. -/

namespace Elixir.Shoddy.MapsLawsTest

open Lynx Lynx.Term

abbrev struct : Term := .atom "__struct__"

/-- The map is not a struct. -/
abbrev Plain (es : List (Term × Term)) : Prop := ∀ name, mapLookup es struct ≠ some (.atom name)

/-- The dispatcher of the program with this call depth. -/
abbrev calls (depth : Nat) : Dispatcher := Dispatcher.ofTable Erlang.program.fun_table depth

abbrev pair (e : Term × Term) : Term := .tuple #[e.1, e.2]

theorem Plain.cases {es : List (Term × Term)} (plain : Plain es) :
    mapLookup es struct = none ∨
      ∃ v, mapLookup es struct = some v ∧ Erlang.erlang.«is_atom/1» v = .ok (.atom "false") ∧ ∀ name, v ≠ .atom name := by
  cases found : mapLookup es struct with
  | none => exact .inl rfl
  | some v =>
    have other : ∀ name, v ≠ .atom name := fun name same => plain name (by rw [found, same])
    refine .inr ⟨v, rfl, ?_, other⟩
    cases v <;> first | rfl | exact absurd rfl (other _)

theorem Plain.not_range {es : List (Term × Term)} (plain : Plain es) (first last step : Term) :
    getMapKeys [struct, .atom "first", .atom "last", .atom "step"] (.map es) ≠
      [.atom "Elixir.Range", first, last, step] := by
  intro same
  obtain ⟨_, entries, -, found⟩ := getMapKeys_eq_cons same
  cases entries
  exact plain _ (found (struct, .atom "Elixir.Range") (by simp))

theorem foldlM_cons (g : Term × Term → Except Exception Term) (es : List (Term × Term)) (kept : List Term) :
    es.foldlM (fun acc e => do let v ← g e; pure (Term.cons v acc)) (Term.list kept) =
      (do let vs ← es.mapM g; pure (Term.list (vs.reverse ++ kept)) : Except Exception Term) := by
  induction es generalizing kept with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldlM_cons, List.mapM_cons]
    cases g e with
    | error => rfl
    | ok v =>
      have step := ih (v :: kept)
      simp only [Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok] at step ⊢
      rw [step]
      cases rest.mapM g <;> simp

theorem reverse_list (vs : List Term) : Erlang.lists.«reverse/1» (Term.list vs) = .ok (Term.list vs.reverse) := by
  match vs with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest =>
    unfold Erlang.lists.«reverse/1»
    have reversed := Erlang.lists.«reverse/2_lists» (c :: rest) [b, a]
    simpa using reversed

/-- `Enum.map/2` calls the function with each entry of a plain map. -/
theorem enum_map {es : List (Term × Term)} (plain : Plain es) (f : Term) (depth : Nat) :
    Elixir.Enum.«map/2» (calls (depth + 2)) (.map es) f =
      (do let vs ← (mapEntries es).mapM fun e => (calls depth).pure f #[pair e]; pure (Term.list vs)) := by
  have folded := foldlM_cons (fun e => (calls depth).pure f #[pair e]) (mapEntries es) []
  simp only [List.append_nil] at folded
  unfold Elixir.Enum.«map/2»
  simp only [Lynx.Except.guard_eq, Erlang.erlang.«is_list/1».eq_3, Term.false, Lynx.Except.tryWith_ok,
    Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  split <;> rename_i same
  · simp at same
  split <;> rename_i same
  · exact absurd same (plain.not_range _ _ _)
  split <;> rename_i same
  · simp at same
  split <;> rename_i same
  · exact absurd same (plain.not_range _ _ _)
  have fold : Erlang.maps.«fold/3» (calls (depth + 2))
      (.function Bool.false "Elixir.Enum" "-map/2-anonymous-3-" 3
        #[.function Bool.false "Elixir.Enum" "-map/2-fun-0-" 2 #[f]]) .nil (.map es) =
      (do let vs ← (mapEntries es).mapM fun e => (calls depth).pure f #[pair e]; pure (Term.list vs.reverse)) := by
    rw [← folded]
    simp [Erlang.maps.«fold/3», Elixir.Enum.«-map/2-anonymous-3-/4», Elixir.Enum.«-map/2-fun-0-/3»]
  rcases plain.cases with none | ⟨v, some, other, -⟩ <;>
    simp only [getMapKeys_single, *, Option.toList, Lynx.Except.tryWith_ok] <;>
    cases (mapEntries es).mapM fun e => (calls depth).pure f #[pair e] <;>
    simp [reverse_list]

/-- `Enum.reduce/3` calls the function with each entry of a plain map. -/
theorem enum_reduce {es : List (Term × Term)} (plain : Plain es) (f acc : Term) (depth : Nat) :
    Elixir.Enum.«reduce/3» (calls (depth + 1)) (.map es) acc f =
      (mapEntries es).foldlM (fun acc e => (calls depth).pure f #[pair e, acc]) acc := by
  unfold Elixir.Enum.«reduce/3»
  simp only [Lynx.Except.guard_eq, Erlang.erlang.«is_list/1».eq_3, Term.false, Lynx.Except.tryWith_ok,
    Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  split <;> rename_i same
  · simp at same
  split <;> rename_i same
  · exact absurd same (plain.not_range _ _ _)
  rcases plain.cases with none | ⟨v, some, other, -⟩ <;>
    simp [getMapKeys_single, *, Erlang.maps.«fold/3», Elixir.Enum.«-reduce/3-fun-0-/4»]

/-- A comprehension over a map collects the entries in the reverse order. -/
theorem enum_reduce_collect {es : List (Term × Term)} (plain : Plain es) (f : Term) (depth : Nat)
    (keep : Term × Term → Option Term)
    (step : ∀ e acc, (calls depth).pure f #[pair e, acc] =
      .ok (match keep e with | some v => .cons (.tuple #[e.1, v]) acc | none => acc)) :
    Elixir.Enum.«reduce/3» (calls (depth + 1)) (.map es) .nil f =
      .ok (Term.list ((collect keep (mapEntries es)).map pair).reverse) := by
  rw [enum_reduce plain]
  simp only [step]
  have general (es : List (Term × Term)) (kept : List Term) :
      es.foldlM (fun acc e => (.ok (match keep e with | some v => .cons (.tuple #[e.1, v]) acc | none => acc) :
        Except Exception Term)) (Term.list kept) =
          .ok (Term.list (((collect keep es).map pair).reverse ++ kept)) := by
    induction es generalizing kept with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.foldlM_cons, Lynx.Except.ok_bind]
      cases value : keep e with
      | none => simpa [collect, value] using ih kept
      | some v => simpa [collect, value] using ih (.tuple #[e.1, v] :: kept)
  simpa using general (mapEntries es) []

theorem from_pairs (es : List (Term × Term)) :
    Erlang.maps.«from_list/1» (Term.list (es.map pair)) = .ok (.map (mapPutAll [] es)) := by
  simp only [Erlang.maps.«from_list/1», pairList?_list]

theorem new_pairs (d : Dispatcher) (es : List (Term × Term)) :
    Elixir.Map.«new/1» d (Term.list (es.map pair)) = .ok (.map (mapPutAll [] es)) := by
  simp [Elixir.Map.«new/1», from_pairs]

theorem next_pair (e : Term × Term) (rest : Term) :
    Erlang.maps.«next/1» (.cons (pair e) rest) = .ok (.tuple #[e.1, e.2, rest]) := rfl

theorem do_map_end (f : Term) (depth : Nat) :
    Elixir.Map.«do_map/2» (calls (depth + 1)) (.atom "none") f = .ok .nil := by
  rw [Elixir.Map.«do_map/2».eq_def]; rfl

theorem do_map_next (f k v next : Term) (depth : Nat) :
    Elixir.Map.«do_map/2» (calls (depth + 1)) (.tuple #[k, v, next]) f =
      (do
        let first ← (calls depth).pure f #[.tuple #[k, v]]
        let next ← Erlang.maps.«next/1» next
        let rest ← Elixir.Map.«do_map/2» (calls depth) next f
        pure (.cons first rest)) := by
  rw [Elixir.Map.«do_map/2».eq_def]; rfl

theorem do_map (f : Term) (g : Term × Term → Term) (es : List (Term × Term)) (depth : Nat) (deep : es.length < depth)
    (step : ∀ e ∈ es, ∀ depth, (calls depth).pure f #[pair e] = .ok (g e)) :
    (Erlang.maps.«next/1» (Term.list (es.map pair)) >>= fun next => Elixir.Map.«do_map/2» (calls depth) next f) =
      .ok (Term.list (es.map g)) := by
  induction es generalizing depth with
  | nil =>
    obtain ⟨depth, rfl⟩ : ∃ inner, depth = inner + 1 := ⟨depth - 1, by omega⟩
    exact do_map_end f depth
  | cons e rest ih =>
    obtain ⟨depth, rfl⟩ : ∃ inner, depth = inner + 1 := ⟨depth - 1, by omega⟩
    have rest_eq := ih depth (by simpa using deep) fun r member => step r (by simp [member])
    simp only [List.map_cons, next_pair, Lynx.Except.ok_bind, do_map_next, step e (by simp)]
    rw [← bind_assoc, rest_eq]
    rfl

/-- The function can raise, or it can need more call depth. Thus the theorem
starts from a result. -/
theorem do_map_ok (f : Term) (es : List (Term × Term)) (out : Term) (depth : Nat)
    (returned : (Erlang.maps.«next/1» (Term.list (es.map pair)) >>= fun next =>
      Elixir.Map.«do_map/2» (calls depth) next f) = .ok out) :
    ∃ vs, out = Term.list vs ∧ vs.length = es.length ∧
      ∀ p ∈ es.zip vs, ∃ depth, (calls depth).pure f #[pair p.1] = .ok p.2 := by
  induction es generalizing depth out with
  | nil =>
    cases depth with
    | zero =>
      change Elixir.Map.«do_map/2» (calls 0) (.atom "none") f = _ at returned
      rw [Elixir.Map.«do_map/2».eq_def] at returned
      contradiction
    | succ depth => cases (do_map_end f depth).symm.trans returned; exact ⟨[], rfl, rfl, by simp⟩
  | cons e rest ih =>
    simp only [List.map_cons, next_pair, Lynx.Except.ok_bind] at returned
    cases depth with
    | zero => rw [Elixir.Map.«do_map/2».eq_def] at returned; contradiction
    | succ depth =>
      simp only [do_map_next, Lynx.Except.bind_eq_ok] at returned
      obtain ⟨v, first, next, stepped, tail, others, made⟩ := returned
      obtain ⟨vs, rfl, length, all⟩ := ih tail depth (by rw [stepped]; exact others)
      cases made
      refine ⟨v :: vs, rfl, by simp [length], ?_⟩
      intro p member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨depth, first⟩
      · exact all p member

theorem do_reject_end (f : Term) (depth : Nat) :
    Elixir.Map.«do_reject/2» (calls (depth + 1)) (.atom "none") f = .ok .nil := by
  rw [Elixir.Map.«do_reject/2».eq_def]; rfl

theorem do_reject (f : Term) (keep : Term × Term → Bool) (es : List (Term × Term)) (depth : Nat) (deep : es.length < depth)
    (step : ∀ e depth, (calls depth).pure f #[pair e] = .ok (.atom (if keep e then "false" else "true"))) :
    (Erlang.maps.«next/1» (Term.list (es.map pair)) >>= fun next => Elixir.Map.«do_reject/2» (calls depth) next f) =
      .ok (Term.list ((es.filter keep).map pair)) := by
  induction es generalizing depth with
  | nil =>
    obtain ⟨depth, rfl⟩ : ∃ inner, depth = inner + 1 := ⟨depth - 1, by omega⟩
    exact do_reject_end f depth
  | cons e rest ih =>
    obtain ⟨depth, rfl⟩ : ∃ inner, depth = inner + 1 := ⟨depth - 1, by omega⟩
    have rest_eq := ih depth (by simpa using deep)
    have head : Elixir.Map.«do_reject/2» (calls (depth + 1)) (.tuple #[e.1, e.2, Term.list (rest.map pair)]) f =
        (Erlang.maps.«next/1» (Term.list (rest.map pair)) >>= fun next =>
          Elixir.Map.«do_reject/2» (calls depth) next f >>= fun tail =>
            .ok (if keep e then .cons (pair e) tail else tail)) := by
      rw [Elixir.Map.«do_reject/2».eq_def]
      change ((calls depth).pure f #[pair e] >>= _) = _
      rw [step]
      have same (tail : Except Exception Term) : (tail >>= fun value => .ok value) = tail := by cases tail <;> rfl
      cases keep e <;> simp [same]
    simp only [List.map_cons, next_pair, Lynx.Except.ok_bind, head]
    rw [← bind_assoc, rest_eq]
    cases kept : keep e <;> simp [kept]

/-- `Map.new/2` reads the entries of a plain map with an iterator. -/
theorem map_new_eq {es : List (Term × Term)} (plain : Plain es) (f : Term) (depth : Nat)
    (unary : Erlang.erlang.«is_function/2» f (.integer 1) = .ok (.atom "true")) :
    Elixir.Map.«new/2» (calls depth) (.map es) f =
      ((Erlang.maps.«next/1» (Term.list ((mapEntries es).map pair)) >>= fun next =>
        Elixir.Map.«do_map/2» (calls depth) next f) >>= Erlang.maps.«from_list/1») := by
  rw [bind_assoc]
  rcases plain.cases with none | ⟨v, some, other, -⟩ <;>
    simp [Elixir.Map.«new/2», Elixir.Map.«new_from_map/2», getMapKeys_single, *, Erlang.maps.«iterator/1»]

theorem map_new {es : List (Term × Term)} (plain : Plain es) (f : Term) (g : Term × Term → Term) (depth : Nat)
    (unary : Erlang.erlang.«is_function/2» f (.integer 1) = .ok (.atom "true"))
    (step : ∀ e ∈ mapEntries es, ∀ depth, (calls depth).pure f #[pair e] = .ok (.tuple #[e.1, g e]))
    (deep : (mapEntries es).length < depth) :
    Elixir.Map.«new/2» (calls depth) (.map es) f =
      .ok (.map (mapPutAll [] (collect (fun e => some (g e)) (mapEntries es)))) := by
  have pairs := from_pairs ((mapEntries es).map fun e => (e.1, g e))
  simp only [List.map_map, Function.comp_def] at pairs
  rw [map_new_eq plain f depth unary, do_map f (fun e => .tuple #[e.1, g e]) _ depth deep step]
  simpa [collect, List.filterMap_eq_map'] using pairs

theorem map_reject (es : List (Term × Term)) (f : Term) (keep : Term × Term → Bool) (depth : Nat)
    (unary : Erlang.erlang.«is_function/2» f (.integer 1) = .ok (.atom "true"))
    (step : ∀ e depth, (calls depth).pure f #[pair e] = .ok (.atom (if keep e then "false" else "true")))
    (deep : (mapEntries es).length < depth) :
    Elixir.Map.«reject/2» (calls depth) (.map es) f = .ok (.map (mapPutAll [] ((mapEntries es).filter keep))) := by
  have rejected := do_reject f keep (mapEntries es) depth deep step
  simp only [Elixir.Map.«reject/2», Lynx.Except.guard_eq, Erlang.erlang.«is_map/1».eq_1, Term.true,
    Lynx.Except.andAlso_true, unary, Lynx.Except.tryWith_ok, Erlang.maps.«iterator/1», Lynx.Except.ok_bind]
  rw [← bind_assoc]
  exact (congrArg (· >>= Erlang.maps.«from_list/1») rejected).trans (from_pairs _)

/-- `Map.drop/2` removes the keys one at a time. -/
theorem drop_keys (keys : List Term) (es : List (Term × Term)) :
    ∃ out, Elixir.Map.«drop_keys/2» (Term.list keys) (.map es) = .ok (.map out) ∧
      ∀ q, mapLookup out q = if ∃ k ∈ keys, q ≐ k then none else mapLookup es q := by
  induction keys generalizing es with
  | nil => exact ⟨es, rfl, by simp⟩
  | cons k rest ih =>
    obtain ⟨out, made, found⟩ := ih (es.filter fun entry => !equalExact (fuel k entry.1) k entry.1)
    refine ⟨out, ?_, fun q => ?_⟩
    · rw [Elixir.Map.«drop_keys/2».eq_def]
      exact made
    · rw [found]
      simp only [equalExact_eq_decide, mapLookup_filter]
      by_cases first : q ≐ k <;> by_cases other : ∃ k ∈ rest, q ≐ k <;> simp [first, other]

theorem map_drop (keys : List Term) (es : List (Term × Term)) :
    ∃ out, (∀ depth, Elixir.Map.«drop/2» (calls (depth + 1)) (.map es) (Term.list keys) = .ok (.map out)) ∧
      ∀ q, mapLookup out q = if ∃ k ∈ keys, q ≐ k then none else mapLookup es q := by
  obtain ⟨out, made, found⟩ := drop_keys keys es
  refine ⟨out, fun depth => ?_, found⟩
  rw [Elixir.Map.«drop/2».eq_def]
  simpa [Dispatcher.ofTable, Dispatcher.step] using made

end Elixir.Shoddy.MapsLawsTest
