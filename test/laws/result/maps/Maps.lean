module

public import Results
public import Elixir.Enum
public import Elixir.Shoddy.ResultLawsTest
public import Erlang.program

@[expose] public section

namespace Results

open Lynx Lynx.Term Elixir.Shoddy.Result Elixir.Shoddy.ResultLawsTest Erlang.erlang

/-- The value of an ok result. An error result has none. -/
def okValue : Term → Option Term
  | .atom "ok" => some (.atom "nil")
  | .tuple ⟨[.atom "ok", value]⟩ => some value
  | _ => none

/-- The reason of an error result. An ok result has none. -/
def errorReason : Term → Option Term
  | .atom "error" => some (.atom "nil")
  | .tuple ⟨[.atom "error", reason]⟩ => some reason
  | _ => none

def IsResult (result : Term) : Prop :=
  (result = .atom "ok" ∨ ∃ value, result = .tuple #[.atom "ok", value]) ∨
    (result = .atom "error" ∨ ∃ reason, result = .tuple #[.atom "error", reason])

def put (key : Term) (value : Option Term) (entries : List (Term × Term)) : List (Term × Term) :=
  match value with
  | some value => mapPut key value entries
  | none => entries

theorem collect_entry {key result : Term} (known : IsResult result) (values reasons : List (Term × Term)) :
    «collect_entry/2» (.tuple #[key, result]) (.tuple #[.map values, .map reasons]) =
      .ok (.tuple #[.map (put key (okValue result) values), .map (put key (errorReason result) reasons)]) := by
  rcases known with (rfl | ⟨value, rfl⟩) | (rfl | ⟨reason, rfl⟩) <;>
    simp [«collect_entry/2», Erlang.maps.«put/3», put, okValue, errorReason]

theorem lookup_put (found : Term → Option Term) {entry : Term × Term} {rest : List (Term × Term)}
    (apart : ∀ other ∈ rest, compareExact (fuel entry.1 other.1) entry.1 other.1 ≠ .eq)
    (entries : List (Term × Term)) (key : Term) :
    ((mapLookup rest key).bind found).or (mapLookup (put entry.1 (found entry.2) entries) key) =
      ((mapLookup (entry :: rest) key).bind found).or (mapLookup entries key) := by
  by_cases same : compareExact (fuel key entry.1) key entry.1 = .eq
  · have missing : mapLookup rest key = none := by
      rw [mapLookup_congr same, ← Option.not_isSome_iff_eq_none, mapLookup_isSome]
      exact fun ⟨other, member, equal⟩ => apart other member equal
    have first : mapLookup (entry :: rest) key = some entry.2 := by simp [mapLookup, same]
    rw [missing, first]
    cases value : found entry.2 <;> simp [put, value, same]
  · have next : mapLookup (entry :: rest) key = mapLookup rest key := by simp [mapLookup, same]
    rw [next]
    cases found entry.2 <;> simp [put, same]

/-- The fold divides the results into a map of values and a map of reasons. -/
theorem collected (pairs : List (Term × Term)) (known : ∀ entry ∈ pairs, IsResult entry.2)
    (distinct : pairs.Pairwise fun a b => compareExact (fuel a.1 b.1) a.1 b.1 ≠ .eq)
    (values reasons : List (Term × Term)) :
    ∃ allValues allReasons,
      pairs.foldlM (fun state entry => «collect_entry/2» (.tuple #[entry.1, entry.2]) state)
        (.tuple #[.map values, .map reasons]) = .ok (.tuple #[.map allValues, .map allReasons]) ∧
      ∀ key, mapLookup allValues key = ((mapLookup pairs key).bind okValue).or (mapLookup values key) ∧
        mapLookup allReasons key = ((mapLookup pairs key).bind errorReason).or (mapLookup reasons key) := by
  induction pairs generalizing values reasons with
  | nil => exact ⟨values, reasons, rfl, by simp [mapLookup]⟩
  | cons entry rest ih =>
    obtain ⟨apart, distinct⟩ := List.pairwise_cons.mp distinct
    obtain ⟨knownFirst, knownRest⟩ := List.forall_mem_cons.mp known
    obtain ⟨allValues, allReasons, folded, looked⟩ :=
      ih knownRest distinct (put entry.1 (okValue entry.2) values) (put entry.1 (errorReason entry.2) reasons)
    refine ⟨allValues, allReasons, ?_, fun key => ?_⟩
    · rw [List.foldlM_cons, collect_entry knownFirst]
      exact folded
    · rw [(looked key).1, (looked key).2]
      exact ⟨lookup_put okValue apart values key, lookup_put errorReason apart reasons key⟩

theorem map_size_cons (entry : Term × Term) (rest : List (Term × Term)) :
    ∃ size : Nat, «map_size/1» (.map (entry :: rest)) = .ok (.integer (size + 1)) := by
  refine ⟨((((rest.map Prod.fst).filter fun other =>
    !equalExact (fuel other entry.1) other entry.1).eraseDupsBy fun a b => equalExact (fuel a b) a b)).length, ?_⟩
  simp [«map_size/1», List.eraseDupsBy_cons]

theorem all_results {d : Dispatcher} {step : Term}
    (test : ∀ value, d.pure step #[value] = «result?/1» value) (elements : List Term)
    (each : Elixir.Enum.«all?/2» d (.list elements) step = .ok (.atom "true")) :
    ∀ result ∈ elements, IsResult result := by
  have listed : Elixir.Enum.«predicate_list/3» d (.list elements) (.atom "true") step = .ok (.atom "true") := by
    cases elements <;> simpa [Elixir.Enum.«all?/2»] using each
  clear each
  induction elements with
  | nil => simp
  | cons head tail ih =>
    rw [Elixir.Enum.«predicate_list/3»] at listed
    rcases ok_or_not head with ok | other
    · have known : «ok?/1» head = .ok (.atom "true") := by
        rcases ok with rfl | ⟨inner, rfl⟩ <;> simp [«ok?/1», «==/2», «tuple_size/1», «element/2»]
      simp [test, «result?/1», known, «==/2»] at listed
      exact List.forall_mem_cons.mpr ⟨.inl ok, ih listed⟩
    · rcases error_or_not head with failed | neither
      · have known : «error?/1» head = .ok (.atom "true") := by
          rcases failed with rfl | ⟨inner, rfl⟩ <;> simp [«error?/1», «==/2», «tuple_size/1», «element/2»]
        simp [test, «result?/1», other, known, «==/2»] at listed
        exact List.forall_mem_cons.mpr ⟨.inr failed, ih listed⟩
      · simp [test, «result?/1», other, neither, «==/2», «not/1»] at listed

/-- `is_struct/1` is false for a plain map. -/
def Plain (entries : List (Term × Term)) : Prop :=
  ∀ value, mapLookup entries (.atom "__struct__") = some value → «is_atom/1» value = .ok (.atom "false")

theorem of_requires {depth : Nat} {results key : Term}
    (requires : «collect_map_keeps_each_entry:requires/2» (Dispatcher.ofTable Erlang.program.fun_table depth) results key =
      .ok (.atom "true")) :
    ∃ entries, results = .map entries ∧ Plain entries ∧ ∀ entry ∈ mapEntries entries, IsResult entry.2 := by
  cases results with
  | map entries =>
    refine ⟨entries, rfl, ?_⟩
    simp only [«collect_map_keeps_each_entry:requires/2», getMapKeys_single, Erlang.maps.«values/1»] at requires
    have plain : Plain entries := by
      intro value found
      cases value <;> simp [found] at requires ⊢
    refine ⟨plain, ?_⟩
    have each : Elixir.Enum.«all?/2» (Dispatcher.ofTable Erlang.program.fun_table depth)
        (.list ((mapEntries entries).map Prod.snd)) (.function false "Elixir.Shoddy.ResultLawsTest" "result?" 1 #[]) =
          .ok (.atom "true") := by
      cases found : mapLookup entries (.atom "__struct__") with
      | none => simpa [found] using requires
      | some value => simpa [found, plain value found] using requires
    intro entry member
    exact all_results (by simp) _ each _ (List.mem_map_of_mem member)
  | _ => simp [«collect_map_keeps_each_entry:requires/2»] at requires

theorem reduced_map {depth : Nat} {entries : List (Term × Term)} (plain : Plain entries) (state : Term) :
    Elixir.Enum.«reduce/3» (Dispatcher.ofTable Erlang.program.fun_table (depth + 2)) (.map entries) state
        (.function false "Elixir.Shoddy.Result" "collect_entry" 2 #[]) =
      (mapEntries entries).foldlM (fun state entry => «collect_entry/2» (.tuple #[entry.1, entry.2]) state) state := by
  have step (key value state : Term) : (Dispatcher.ofTable Erlang.program.fun_table (depth + 2)).pure
      (.function false "Elixir.Enum" "-reduce/3-fun-0-" 3
        #[.function false "Elixir.Shoddy.Result" "collect_entry" 2 #[]]) #[key, value, state] =
      «collect_entry/2» (.tuple #[key, value]) state := by
    simp [Elixir.Enum.«-reduce/3-fun-0-/4»]
  cases found : mapLookup entries (.atom "__struct__") with
  | none => simp [Elixir.Enum.«reduce/3», getMapKeys_map, found, Erlang.maps.«fold/3», Dispatch.dispatch, step]
  | some value =>
    have other := plain value found
    have range (rest : List Term) : getMapKeys [.atom "__struct__", .atom "first", .atom "last", .atom "step"]
        (.map entries) ≠ .atom "Elixir.Range" :: rest := by
      intro same
      obtain ⟨_, equal, -, looked⟩ := getMapKeys_eq_cons same
      cases equal
      have first := looked (_, _) List.mem_cons_self
      rw [found, Option.some.injEq] at first
      simp [first] at other
    simp only [Elixir.Enum.«reduce/3»]
    split
    · exact absurd ‹_› (range _)
    · simp [getMapKeys_single, found, other, Erlang.maps.«fold/3», Dispatch.dispatch, step]

theorem looked_result {pairs : List (Term × Term)} {key result : Term} (known : ∀ entry ∈ pairs, IsResult entry.2)
    (found : mapLookup pairs key = some result) : IsResult result := by
  obtain ⟨entry, present, rfl⟩ := Option.map_eq_some_iff.mp found
  exact known entry (List.mem_of_find?_eq_some present)

theorem collected_map {depth : Nat} {entries : List (Term × Term)} (plain : Plain entries)
    (known : ∀ entry ∈ mapEntries entries, IsResult entry.2) (key : Term) :
    «collect_map_keeps_each_entry:ensures/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 2))
      (.map entries) key = .ok (.atom "true") := by
  obtain ⟨values, reasons, folded, looked⟩ := collected _ known (mapEntries_distinct entries) [] []
  have empty : mapLookup [] key = none := rfl
  have looked := looked key
  simp only [mapLookup_mapEntries, empty, Option.or_none] at looked
  obtain ⟨value, reason⟩ := looked
  have result : «collect_map/1» (Dispatcher.ofTable Erlang.program.fun_table (depth + 2)) (.map entries) =
      .ok (match (generalizing := false) reasons with
        | [] => .tuple #[.atom "ok", .map values]
        | _ => .tuple #[.atom "error", .map reasons]) := by
    have size : (reasons = [] ∧ «map_size/1» (.map reasons) = .ok (.integer 0)) ∨
        ∃ entry rest size, reasons = entry :: rest ∧ 0 < size ∧ «map_size/1» (.map reasons) = .ok (.integer size) := by
      cases reasons with
      | nil => exact .inl ⟨rfl, by simp [«map_size/1»]⟩
      | cons entry rest =>
        obtain ⟨size, counted⟩ := map_size_cons entry rest
        exact .inr ⟨entry, rest, size + 1, rfl, by omega, counted⟩
    cases found : mapLookup entries (.atom "__struct__") with
    | none =>
      rcases size with ⟨rfl, size⟩ | ⟨entry, rest, size, rfl, positive, counted⟩
      · simp [«collect_map/1», «is_map_key/2», found, reduced_map plain, folded, size, «==/2»]
      · simp [«collect_map/1», «is_map_key/2», found, reduced_map plain, folded, counted, «==/2»,
          Int.ne_of_gt positive]
    | some value =>
      have other := plain value found
      rcases size with ⟨rfl, size⟩ | ⟨entry, rest, size, rfl, positive, counted⟩
      · simp [«collect_map/1», «is_map_key/2», «map_get/2», «not/1», found, other, reduced_map plain, folded, size,
          «==/2»]
      · simp [«collect_map/1», «is_map_key/2», «map_get/2», «not/1», found, other, reduced_map plain, folded, counted,
          «==/2», Int.ne_of_gt positive]
  rw [«collect_map_keeps_each_entry:ensures/2», result, Except.ok_bind]
  cases found : mapLookup entries key with
  | none =>
    simp only [found, Option.bind_none] at value reason
    cases reasons <;>
      simp [«collected_entry?/3», «expected_entry/3», Erlang.maps.«find/2», getMapKeys_single, found, value, reason,
        «map_ok/2», «is_function/2», «=:=/2»]
  | some result =>
    simp only [found, Option.bind_some] at value reason
    rcases looked_result known ((mapLookup_mapEntries ..).trans found) with
        (rfl | ⟨inner, rfl⟩) | (rfl | ⟨inner, rfl⟩) <;>
      simp only [okValue, errorReason] at value reason <;>
      cases reasons <;>
      first
      | (simp [mapLookup] at reason; done)
      | simp [«collected_entry?/3», «expected_entry/3», Erlang.maps.«find/2», getMapKeys_single, found, value, reason,
        «map_ok/2», «Elixir.Shoddy.Result:unwrap!/1», «unwrap!/1», «is_function/2», «=:=/2»]

end Results
