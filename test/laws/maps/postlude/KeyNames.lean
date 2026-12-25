module

public import KeyLists

@[expose] public section

/-! The functions of `Shoddy.Maps` that change the names of the keys. -/

namespace Elixir.Shoddy.MapsLawsTest

open Lynx Lynx.Term Elixir.Shoddy.Maps

attribute [local simp] Erlang.erlang.«is_map_key/2» Erlang.erlang.«map_get/2» Erlang.erlang.«not/1»

theorem same_member {α : Type} {rel : α → α → Prop} (symm : ∀ {a b}, rel a b → rel b a) {l : List α}
    (apart : l.Pairwise fun a b => ¬ rel a b) {a b : α} (first : a ∈ l) (second : b ∈ l) (same : rel a b) : a = b := by
  induction l with
  | nil => simp at first
  | cons e rest ih =>
    obtain ⟨other, apart⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp first with rfl | first_in <;> rcases List.mem_cons.mp second with rfl | second_in
    · rfl
    · exact absurd same (other b second_in)
    · exact absurd (symm same) (other a first_in)
    · exact ih apart first_in second_in

/-- The entries with a new name for each key. -/
def renamed (g : Term → Term) (es : List (Term × Term)) : List (Term × Term) := (mapEntries es).map fun e => (g e.1, e.2)

abbrev triple (g : Term → Term) (e : Term × Term) : Term := .tuple #[e.1, g e.1, e.2]

theorem enum_map_list (d : Dispatcher) (f : Term) (g : Term → Term) (xs : List Term)
    (unary : Erlang.erlang.«is_function/2» f (.integer 1) = .ok (.atom "true"))
    (step : ∀ x ∈ xs, d.pure f #[x] = .ok (g x)) : Elixir.Enum.«map/2» d (Term.list xs) f = .ok (Term.list (xs.map g)) := by
  have loop : Elixir.Enum.«-map/2-lists^map/1-/2» d (Term.list xs) f = .ok (Term.list (xs.map g)) := by
    induction xs with
    | nil => simp [Elixir.Enum.«-map/2-lists^map/1-/2», unary]
    | cons x rest ih =>
      have others := ih fun y member => step y (by simp [member])
      simp [Elixir.Enum.«-map/2-lists^map/1-/2», step x (by simp), others]
  simp [Elixir.Enum.«map/2», loop]

theorem mapM_each {f : Term × Term → Except Exception Term} {es : List (Term × Term)} {vs : List Term} (returned : es.mapM f = .ok vs) :
    ∀ e ∈ es, ∃ v, f e = .ok v := by
  induction es generalizing vs with
  | nil => simp
  | cons e rest ih =>
    simp only [List.mapM_cons, Lynx.Except.bind_eq_ok] at returned
    obtain ⟨v, first, _, others, -⟩ := returned
    intro r member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨v, first⟩
    · exact ih others r member

theorem mapM_same {f : Term × Term → Except Exception Term} {g : Term × Term → Term} {es : List (Term × Term)}
    (all : ∀ e ∈ es, f e = .ok (g e)) : es.mapM f = .ok (es.map g) := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [List.mapM_cons, all e (by simp), ih fun r member => all r (by simp [member])]

theorem map_keys_eq {es : List (Term × Term)} (plain : Plain es) (distinct : Distinct es) (f : Term) (g : Term → Term) (depth : Nat)
    (unary : Erlang.erlang.«is_function/2» f (.integer 1) = .ok (.atom "true"))
    (named : ∀ e ∈ mapEntries es, (calls depth).pure f #[e.1] = .ok (g e.1)) :
    ∃ describe, «map_keys/2» (calls (depth + 3)) (.map es) f =
      «new_map!/3» (calls (depth + 3)) (Term.list ((renamed g es).map pair)) (.integer es.length) describe := by
  have entries := enum_map plain (.function Bool.false "Elixir.Shoddy.Maps" "-map_keys/2-fun-0-" 1 #[f]) (depth + 1)
  rw [mapM_same (g := triple g) fun e member => by
    rw [Erlang.program.«Elixir.Shoddy.Maps:-map_keys/2-fun-0-/1».pure]
    simp [«-map_keys/2-fun-0-/2», named e member]] at entries
  have pairs := enum_map_list (calls (depth + 3)) (.function Bool.false "Elixir.Shoddy.Maps" "-map_keys/2-fun-3-" 1 #[])
    (fun x => match «-map_keys/2-fun-3-/1» x with | .ok v => v | .error _ => .nil) ((mapEntries es).map (triple g)) rfl fun x member => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
      rfl
  have shape : ((mapEntries es).map (triple g)).map (fun x => match «-map_keys/2-fun-3-/1» x with | .ok v => v | .error _ => .nil) =
      (renamed g es).map pair := by
    simp only [renamed, List.map_map]
    rfl
  rw [shape] at pairs
  have size := size_distinct distinct
  refine ⟨.function Bool.false "Elixir.Shoddy.Maps" "-map_keys/2-fun-2-" 0 #[Term.list ((mapEntries es).map (triple g))], ?_⟩
  rcases plain.cases with none | ⟨v, some, other, -⟩ <;>
    simp only [«map_keys/2», Lynx.Except.guard_eq, Erlang.erlang.«is_map/1».eq_1, *, Term.true, Term.false,
      Lynx.Except.andAlso_true, Lynx.Except.andAlso_false, Lynx.Except.tryWith_ok, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok, Option.isSome_none,
      Option.isSome_some, ite_true, Bool.false_eq_true, ite_false, Erlang.erlang.«is_map_key/2», Erlang.erlang.«map_get/2»,
      Erlang.erlang.«not/1»]

/-- The result of a call, or an empty list if the call does not return. -/
def called (depth : Nat) (f k : Term) : Term :=
  match (calls depth).pure f #[k] with
  | .ok v => v
  | .error _ => .nil

theorem of_map_keys {value f out : Term} {depth : Nat} (canonical : Canonical value) (returned : «map_keys/2» (calls (depth + 3)) value f = .ok out) :
    ∃ es, value = .map es ∧ Plain es ∧ Distinct es ∧ (∀ e ∈ mapEntries es, (calls depth).pure f #[e.1] = .ok (called depth f e.1)) ∧
      out = .map (mapPutAll [] (renamed (called depth f) es)) ∧ mapLookup (mapPutAll [] (renamed (called depth f) es)) struct = none ∧
      Distinct (renamed (called depth f) es) := by
  cases value with
  | map es =>
    by_cases plain : Plain es
    · have distinct := distinct_of_canonical canonical
      have total : Erlang.erlang.«is_function/2» f (.integer 1) = .ok (.atom "true") ∨
          Erlang.erlang.«is_function/2» f (.integer 1) = .ok (.atom "false") := by
        cases f <;> simp [Erlang.erlang.«is_function/2», Term.true, Term.false]
        omega
      rcases total with unary | unary
      · have named (e : Term × Term) (member : e ∈ mapEntries es) : (calls depth).pure f #[e.1] = .ok (called depth f e.1) := by
          have entries := enum_map plain (.function Bool.false "Elixir.Shoddy.Maps" "-map_keys/2-fun-0-" 1 #[f]) (depth + 1)
          cases all : (mapEntries es).mapM fun e => (calls (depth + 1)).pure (.function Bool.false "Elixir.Shoddy.Maps" "-map_keys/2-fun-0-" 1 #[f]) #[pair e] with
          | error =>
            rw [all] at entries
            rcases plain.cases with none | ⟨v, some, other, -⟩ <;> simp [«map_keys/2», *] at returned
          | ok vs =>
            obtain ⟨v, first⟩ := mapM_each all e member
            rw [Erlang.program.«Elixir.Shoddy.Maps:-map_keys/2-fun-0-/1».pure] at first
            simp only [«-map_keys/2-fun-0-/2», Lynx.Except.bind_eq_ok] at first
            obtain ⟨w, made, -⟩ := first
            simp [called, made]
        obtain ⟨describe, same⟩ := map_keys_eq plain distinct f (called depth f) depth unary named
        rw [same] at returned
        obtain ⟨rfl, none, length⟩ := new_map_ok returned
        have size : (renamed (called depth f) es).length = es.length := by simp [renamed, length_entries distinct]
        exact ⟨es, rfl, plain, distinct, named, rfl, none, (distinct_of_length _ [] (by simp [length, size])).1⟩
      · rcases plain.cases with none | ⟨v, some, other, -⟩ <;> simp [«map_keys/2», *] at returned
    · obtain ⟨name, found⟩ := not_plain plain
      simp [«map_keys/2», found] at returned
  | _ => simp [«map_keys/2»] at returned

/-- The key of an entry of the map, because equal keys are identical. -/
theorem entry_of_key {es : List (Term × Term)} (canonical : Canonical (.map es)) {key : Term} (canonical_key : Canonical key)
    (there : Erlang.erlang.«is_map_key/2» key (.map es) = .ok (.atom "true")) : ∃ v, (key, v) ∈ mapEntries es ∧ mapLookup es key = some v := by
  obtain ⟨v, found⟩ : ∃ v, mapLookup es key = some v := Option.ne_none_iff_exists'.mp (by simpa using there)
  obtain ⟨⟨k, w⟩, member, same, rfl⟩ := mem_entries found
  have canonical_k : Canonical k := by
    cases canonical with
    | map _ _ keys _ => exact keys k w (mem_of_mem_mapEntries member)
  obtain rfl := eq_of_canonical canonical_key canonical_k same
  exact ⟨w, member, found⟩

abbrev to_text : Term := .function Bool.false "Elixir.Shoddy.Maps" "-stringify_keys/1-fun-0-" 1 #[]

/-- The string that `to_string/1` returns for a key. -/
def text_name (k : Term) : Term :=
  match «-stringify_keys/1-fun-0-/1» k with
  | .ok v => v
  | .error _ => .nil

theorem called_text (depth : Nat) (k : Term) : called depth to_text k = text_name k := by
  simp [called, text_name]

theorem text_name_ok {k : Term} (text : «text?/1» k = .ok (.atom "true")) :
    «-stringify_keys/1-fun-0-/1» k = .ok (text_name k) ∧ is_text (text_name k) := by
  have named : ∃ bytes valid, «-stringify_keys/1-fun-0-/1» k = .ok (.bitstring bytes 0 valid) := by
    cases k with
    | integer n => exact ⟨_, _, rfl⟩
    | atom name =>
      by_cases nil : name = "nil"
      · subst nil; exact ⟨_, _, rfl⟩
      · refine ⟨name.toUTF8, Bitstring.valid_aligned _, ?_⟩
        simp [«-stringify_keys/1-fun-0-/1», Elixir.String.Chars.«to_string/1», Elixir.String.Chars.«impl_for!/1», Elixir.String.Chars.«impl_for/1»,
          Elixir.String.Chars.Atom.«to_string/1», nil]
        rfl
    | bitstring bytes bits valid =>
      by_cases aligned : bits = 0
      · subst aligned; exact ⟨_, _, rfl⟩
      · simp [«text?/1», aligned, Erlang.erlang.«is_binary/1»] at text
    | _ => simp [«text?/1»] at text
  obtain ⟨bytes, valid, named⟩ := named
  simp [text_name, named, is_text]

theorem text_name_of_text {k : Term} (text : is_text k) : «-stringify_keys/1-fun-0-/1» k = .ok k := by
  unfold is_text at text
  split at text
  · rfl
  · contradiction

theorem text_cases (k : Term) : «text?/1» k = .ok (.atom "true") ∨ «text?/1» k = .ok (.atom "false") := by
  cases k with
  | bitstring bytes bits valid => by_cases aligned : bits = 0 <;> simp [«text?/1», aligned, Erlang.erlang.«is_binary/1»]
  | _ => simp [«text?/1», Erlang.erlang.«is_binary/1»]

theorem of_text_keys {value : Term} {depth : Nat} (test : «text_keys?/1» (calls depth) value = .ok (.atom "true")) :
    ∃ es, value = .map es ∧ Plain es ∧ ∀ e ∈ mapEntries es, «text?/1» e.1 = .ok (.atom "true") := by
  have loop (keys : List Term) (all : Elixir.Enum.«predicate_list/3» (calls depth) (Term.list keys) (.atom "true")
      (.function Bool.false "Elixir.Shoddy.MapsLawsTest" "text?" 1 #[]) = .ok (.atom "true")) : ∀ k ∈ keys, «text?/1» k = .ok (.atom "true") := by
    induction keys with
    | nil => simp
    | cons k rest ih =>
      rcases text_cases k with text | text <;>
        simp [Elixir.Enum.«predicate_list/3», text, Erlang.erlang.«==/2»] at all
      intro q member
      rcases List.mem_cons.mp member with rfl | member
      · exact text
      · exact ih all q member
  simp only [«text_keys?/1», Lynx.Except.andAlso_eq_true] at test
  obtain ⟨es, rfl, plain⟩ := of_plain test.1
  have all := test.2
  simp [Elixir.Enum.«all?/2», Erlang.maps.«keys/1»] at all
  exact ⟨es, rfl, plain, fun e member => loop _ all e.1 (List.mem_map_of_mem member)⟩

theorem stringify_eq {es : List (Term × Term)} (plain : Plain es) (d : Dispatcher) :
    «stringify_keys/1» d (.map es) = «map_keys/2» d (.map es) to_text := by
  rcases plain.cases with none | ⟨v, some, other, -⟩ <;>
    cases made : «map_keys/2» d (.map es) to_text <;> simp [«stringify_keys/1», *]

theorem of_stringify {es : List (Term × Term)} {out : Term} {depth : Nat} (canonical : Canonical (.map es)) (plain : Plain es)
    (returned : «stringify_keys/1» (calls (depth + 3)) (.map es) = .ok out) :
    out = .map (mapPutAll [] (renamed text_name es)) ∧ Distinct (renamed text_name es) := by
  rw [stringify_eq plain] at returned
  obtain ⟨_, same, -, -, -, made, -, apart⟩ := of_map_keys canonical returned
  cases same
  have names : called depth to_text = text_name := funext fun k => called_text depth k
  rw [names] at made apart
  exact ⟨made, apart⟩

theorem renamed_text {es : List (Term × Term)} (all : ∀ e ∈ mapEntries es, «text?/1» e.1 = .ok (.atom "true"))
    (apart : Distinct (renamed text_name es)) {q : Term} (there : (mapLookup (mapPutAll [] (renamed text_name es)) q).isSome) : is_text q := by
  rw [lookup_putAll apart, mapLookup_isSome] at there
  obtain ⟨r, member, same⟩ := there
  obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
  have text := (text_name_ok (all e inside)).2
  rw [text_same text same]
  exact text

/-- A map with string keys stays the same. -/
theorem stringify_text {es : List (Term × Term)} (distinct : Distinct es) (all : ∀ q, (mapLookup es q).isSome → is_text q) (depth : Nat) :
    ∃ out, «stringify_keys/1» (calls (depth + 3)) (.map es) = .ok (.map out) ∧ ∀ q, mapLookup out q = mapLookup es q := by
  have none : mapLookup es struct = none := by
    cases found : mapLookup es struct with
    | none => rfl
    | some => have text := all struct (by simp [found]); simp [is_text] at text
  obtain ⟨describe, made⟩ := map_keys_eq (.of_none none) distinct to_text id depth rfl fun e member => by
    have text := all e.1 (by rw [mapLookup_of_mem_mapEntries member]; rfl)
    simp [text_name_of_text text]
  have entries : renamed id es = mapEntries es := by simp [renamed]
  have shown : Distinct (mapEntries es) := mapEntries_distinct es
  have result := new_map_of shown (by rw [mapLookup_mapEntries]; exact none) describe (calls (depth + 3))
  rw [length_entries distinct, ← entries, ← made, entries, ← stringify_eq (.of_none none)] at result
  exact ⟨_, result, fun q => by rw [lookup_putAll shown, mapLookup_mapEntries]⟩

theorem scan_other (full xs : List Term) (seen : List (Term × Term)) (n : Nat)
    {v : Term} (other : v ≠ .atom "true")
    (scanned : Elixir.Shoddy.Lists.«scan/4» (Term.list xs) (.map seen) (.integer n) (Term.list full) = .ok v) :
    (xs.Pairwise (fun a b => ¬ (a ≐ b)) ∧ ∀ x ∈ xs, mapLookup seen x = none) ∨ full.Pairwise fun a b => ¬ (a ≐ b) := by
  induction xs generalizing seen n with
  | nil => simp
  | cons x rest ih =>
    cases n with
    | zero =>
      have size := size_distinct (distinct_putAll (full.map (·, Term.nil)))
      rw [Elixir.Shoddy.Lists.«scan/4».eq_def] at scanned
      simp only [Erlang.maps.«from_keys/2», properList?_list, size, Lynx.Except.ok_bind, Erlang.erlang.«length/1_list», Erlang.erlang.«/=/2»] at scanned
      have length : ((mapPutAll [] (full.map (·, Term.nil))).length : Int) = full.length := by
        refine Classical.byContradiction fun unequal => ?_
        simp [unequal] at scanned
        exact other scanned.symm
      have distinct := (distinct_of_length (full.map (·, Term.nil)) [] (by simp; omega)).1
      exact .inr (List.pairwise_map.mp distinct)
    | succ n =>
      have positive : ((n + 1 : Nat) : Int) ≠ 0 := by omega
      simp only [Elixir.Shoddy.Lists.«scan/4»] at scanned
      cases found : mapLookup seen x with
      | some => simp [found] at scanned; exact absurd scanned.symm other
      | none =>
        simp [found, Erlang.maps.«put/3»] at scanned
        rcases ih (mapPut x .nil seen) n scanned with ⟨apart, free⟩ | done
        · have split (y : Term) (member : y ∈ rest) : ¬ (y ≐ x) ∧ mapLookup seen y = none := by
            have none := free y member
            rw [mapLookup_mapPut] at none
            by_cases same : y ≐ x
            · simp [same] at none
            · exact ⟨same, by simpa [same] using none⟩
          refine .inl ⟨List.pairwise_cons.mpr ⟨fun y member same => (split y member).1 (compareExact_eq_symm same), apart⟩, ?_⟩
          intro y member
          rcases List.mem_cons.mp member with rfl | member
          · exact found
          · exact (split y member).2
        · exact .inr done

theorem of_unique {ms : List (Term × Term)} {d : Dispatcher} {out : Term} (returned : «ensure_unique_names!/1» d (.map ms) = .ok out) :
    (mapEntries ms).Pairwise fun a b => ¬ (a.2 ≐ b.2) := by
  simp only [«ensure_unique_names!/1», Erlang.maps.«values/1», Lynx.Except.ok_bind, Lynx.Except.bind_eq_ok] at returned
  obtain ⟨v, scanned, returned⟩ := returned
  by_cases twice : v = .atom "true"
  · subst twice
    simp [Lynx.Except.bind_eq_ok] at returned
  · have scanned : Elixir.Shoddy.Lists.«scan/4» (Term.list ((mapEntries ms).map Prod.snd)) (.map []) (.integer 1024)
        (Term.list ((mapEntries ms).map Prod.snd)) = .ok v := by
      cases made : Elixir.Shoddy.Lists.«scan/4» (Term.list ((mapEntries ms).map Prod.snd)) (.map []) (.integer 1024)
        (Term.list ((mapEntries ms).map Prod.snd)) with
      | error => simp [Elixir.Shoddy.Lists.«has_duplicates?/1», made] at scanned
      | ok => simpa [Elixir.Shoddy.Lists.«has_duplicates?/1», made] using scanned
    rcases scan_other _ _ [] 1024 twice scanned with ⟨apart, -⟩ | apart <;> exact List.pairwise_map.mp apart

/-- The entries of the map with the new names of the mapping. -/
def selected (es ms : List (Term × Term)) : List (Term × Term) :=
  (mapEntries ms).filterMap fun e => (mapLookup es e.1).map (e.2, ·)

theorem select_step (es : List (Term × Term)) (e : Term × Term) (acc : Term) (depth : Nat) :
    (calls (depth + 1)).pure (.function Bool.false "Elixir.Shoddy.Maps" "-take_as/2-fun-1-" 2 #[.map es]) #[pair e, acc] =
      .ok (match mapLookup es e.1 with | some v => .cons (.tuple #[e.2, v]) acc | none => acc) := by
  rw [Erlang.program.«Elixir.Shoddy.Maps:-take_as/2-fun-1-/2».pure]
  simp only [«-take_as/2-fun-1-/3», find_eq, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok]
  apply enum_reduce_one
  rw [Erlang.program.«Elixir.Shoddy.Maps:-take_as/2-fun-0-/2».pure]
  cases mapLookup es e.1 <;> simp [fetched, «-take_as/2-fun-0-/3»]

theorem select_all (es : List (Term × Term)) {ms : List (Term × Term)} (plain : Plain ms) (depth : Nat) :
    Elixir.Enum.«reduce/3» (calls (depth + 2)) (.map ms) .nil (.function Bool.false "Elixir.Shoddy.Maps" "-take_as/2-fun-1-" 2 #[.map es]) =
      .ok (Term.list ((selected es ms).map pair).reverse) := by
  rw [enum_reduce plain]
  simp only [select_step]
  have general (entries : List (Term × Term)) (kept : List Term) :
      entries.foldlM (fun acc e => (.ok (match mapLookup es e.1 with | some v => .cons (.tuple #[e.2, v]) acc | none => acc) :
        Except Exception Term)) (Term.list kept) =
          .ok (Term.list (((entries.filterMap fun e => (mapLookup es e.1).map (e.2, ·)).map pair).reverse ++ kept)) := by
    induction entries generalizing kept with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.foldlM_cons, Lynx.Except.ok_bind]
      cases value : mapLookup es e.1 with
      | none => simpa [value] using ih kept
      | some v => simpa [value] using ih (.tuple #[e.2, v] :: kept)
  simpa [selected] using general (mapEntries ms) []

theorem of_take_as {map mapping out : Term} {depth : Nat} (returned : «take_as/2» (calls (depth + 2)) map mapping = .ok out) :
    ∃ es ms, map = .map es ∧ mapping = .map ms ∧ out = .map (mapPutAll [] (selected es ms)) ∧
      (mapEntries ms).Pairwise fun a b => ¬ (a.2 ≐ b.2) := by
  cases map with
  | map es =>
    cases mapping with
    | map ms =>
      by_cases plain : Plain ms
      · have pairs := from_pairs (selected es ms)
        have all := select_all es plain depth
        cases name : «ensure_no_struct_name!/1» (calls (depth + 2)) (.map ms) with
        | error => rcases plain.cases with none | ⟨v, some, other, -⟩ <;> simp [«take_as/2», *] at returned
        | ok =>
          cases unique : «ensure_unique_names!/1» (calls (depth + 2)) (.map ms) with
          | error => rcases plain.cases with none | ⟨v, some, other, -⟩ <;> simp [«take_as/2», *] at returned
          | ok =>
            refine ⟨es, ms, rfl, rfl, ?_, of_unique unique⟩
            rcases plain.cases with none | ⟨v, some, other, -⟩ <;>
              simp [«take_as/2», reverse_list, *] at returned <;> exact returned.symm
      · obtain ⟨name, found⟩ := not_plain plain
        simp [«take_as/2», found] at returned
    | _ => simp [«take_as/2»] at returned
  | _ => simp [«take_as/2»] at returned

theorem mem_selected {es ms : List (Term × Term)} {r : Term × Term} (member : r ∈ selected es ms) :
    ∃ e ∈ mapEntries ms, e.2 = r.1 ∧ mapLookup es e.1 = some r.2 := by
  obtain ⟨e, inside, made⟩ := List.mem_filterMap.mp member
  obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp made
  exact ⟨e, inside, rfl, found⟩

theorem lookup_selected (es : List (Term × Term)) {ms : List (Term × Term)} (unique : (mapEntries ms).Pairwise fun a b => ¬ (a.2 ≐ b.2))
    {e : Term × Term} (member : e ∈ mapEntries ms) : mapLookup (mapPutAll [] (selected es ms)) e.2 = mapLookup es e.1 := by
  have apart : Distinct (selected es ms) := by
    refine List.Pairwise.filterMap _ (fun a b other r made s made' same => other ?_) unique
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp made
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp made'
    exact same
  rw [lookup_putAll apart]
  cases found : mapLookup es e.1 with
  | some v => exact lookup_of_mem apart (e := (e.2, v)) (List.mem_filterMap.mpr ⟨e, member, by simp [found]⟩)
  | none =>
    refine lookup_none fun r inside same => ?_
    obtain ⟨other, there, name, value⟩ := mem_selected inside
    have equal := same_member (rel := fun a b : Term × Term => a.2 ≐ b.2) compareExact_eq_symm unique member there (by rw [name]; exact same)
    rw [← equal, found] at value
    contradiction

end Elixir.Shoddy.MapsLawsTest
