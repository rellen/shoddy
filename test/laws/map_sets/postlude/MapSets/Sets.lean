module

public import Erlang.program

@[expose] public section

namespace Elixir.Shoddy.MapSetsLawsTest

open Lynx Lynx.Term

abbrev Entries := List (Term × Term)

/-- The term of a map set. -/
def set (entries : Entries) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.MapSet"), (.atom "map", .map entries)]

/-- The operator `===` returns `true` for the two terms. -/
abbrev same (a b : Term) : Bool := decide (compareExact (fuel a b) a b = .eq)

def has (entries : Entries) (element : Term) : Bool := (mapLookup entries element).isSome

def listed (elements : List Term) (element : Term) : Bool := elements.any (same element)

/-- Erlang puts the value `[]` into the map for each element of a set. -/
def Plain (entries : Entries) : Prop := ∀ key value, mapLookup entries key = some value → value = .nil

def put (element : Term) (entries : Entries) : Entries := mapPut element .nil entries

def drop (element : Term) (entries : Entries) : Entries :=
  entries.filter fun entry => !same element entry.1

def flip (element : Term) (entries : Entries) : Entries :=
  if has entries element then drop element entries else put element entries

def ofList (elements : List Term) : Entries := mapPutAll [] (elements.map (·, .nil))

theorem has_congr {a b : Term} (equal : same a b = Bool.true) (entries : Entries) :
    has entries a = has entries b := by
  rw [has, has, mapLookup_congr (of_decide_eq_true equal)]

theorem has_put (entries : Entries) (element other : Term) :
    has (put element entries) other = (same other element || has entries other) := by
  by_cases equal : compareExact (fuel other element) other element = .eq <;> simp [has, put, equal]

theorem has_drop (entries : Entries) (element other : Term) :
    has (drop element entries) other = (!same other element && has entries other) := by
  by_cases equal : compareExact (fuel other element) other element = .eq <;>
    simp [has, drop, mapLookup_filter, equal]

theorem has_flip (entries : Entries) (element other : Term) :
    has (flip element entries) other = (has entries other ^^ same other element) := by
  cases equal : same other element with
  | false => cases member : has entries element <;> simp [flip, member, has_put, has_drop, equal]
  | true =>
    have moved := has_congr equal entries
    cases member : has entries element <;> simp [flip, member, has_put, has_drop, moved, equal]

theorem plain_put {entries : Entries} (plain : Plain entries) (element : Term) :
    Plain (put element entries) := by
  intro key value found
  rw [put, mapLookup_mapPut] at found
  split at found
  · exact (Option.some.inj found).symm
  · exact plain key value found

theorem plain_drop {entries : Entries} (plain : Plain entries) (element : Term) :
    Plain (drop element entries) := by
  intro key value found
  rw [drop, mapLookup_filter] at found
  split at found
  · cases found
  · exact plain key value found

theorem plain_flip {entries : Entries} (plain : Plain entries) (element : Term) :
    Plain (flip element entries) := by
  unfold flip
  split
  · exact plain_drop plain element
  · exact plain_put plain element

theorem ofList_spec (elements : List Term) :
    Plain (ofList elements) ∧ ∀ element, has (ofList elements) element = listed elements element := by
  obtain ⟨entries, made, plain, members⟩ := Erlang.sets.from_list_elements elements
  simp only [Erlang.sets.«from_list/1», properList?_list, Except.ok.injEq, Term.map.injEq] at made
  subst made
  refine ⟨(Erlang.sets.elements_iff _).mp plain, fun element => ?_⟩
  rw [Bool.eq_iff_iff]
  simpa [has, listed, ofList] using members element

/-- Two sets are equal if they have the same members. -/
theorem set_equal {a b : Entries} (left : Plain a) (right : Plain b)
    (members : ∀ element, has a element = has b element) :
    Erlang.erlang.«=:=/2» (set a) (set b) = .ok (.atom "true") := by
  have inner : compareExact (fuel (.map a) (.map b)) (.map a) (.map b) = .eq := by
    apply map_compareExact_eq_of_lookup
    intro key
    have member := members key
    simp only [has] at member
    cases found : mapLookup a key with
    | none =>
      cases other : mapLookup b key with
      | none => exact .none
      | some => simp [found, other] at member
    | some value =>
      cases other : mapLookup b key with
      | none => simp [found, other] at member
      | some => rw [left _ _ found, right _ _ other]; exact .some (by simp)
  have outer : compareExact (fuel (set a) (set b)) (set a) (set b) = .eq := by
    apply map_compareExact_eq_of_lookup
    intro key
    by_cases struct : key = .atom "__struct__"
    · simp [mapLookup, struct]
    · by_cases field : key = .atom "map" <;> simp [mapLookup, struct, field, inner]
  simp [Erlang.erlang.«=:=/2», outer]

/-- Two equal sets have the same members. -/
theorem members_of_equal {a b : Entries}
    (equal : Erlang.erlang.«=:=/2» (set a) (set b) = .ok (.atom "true")) (element : Term) :
    has a element = has b element := by
  have outer : compareExact (fuel (set a) (set b)) (set a) (set b) = .eq := by
    simpa [Erlang.erlang.«=:=/2»] using equal
  have inner := lookup_of_map_compareExact_eq _ _ outer (.atom "map")
  simp [mapLookup] at inner
  have found := lookup_of_map_compareExact_eq _ _ inner element
  simp only [has]
  cases left : mapLookup a element <;> cases right : mapLookup b element <;>
    simp [left, right] at found ⊢

theorem of_proper_list {term : Term} (test : «proper_list?/1» term = .ok (.atom "true")) :
    ∃ elements, term = .list elements := by
  fun_induction «proper_list?/1» term with
  | case1 => exact ⟨[], rfl⟩
  | case2 head tail ih =>
    obtain ⟨elements, rfl⟩ := ih test
    exact ⟨head :: elements, rfl⟩
  | case3 => simp at test

theorem new_list (depth : Nat) (elements : List Term) :
    Elixir.MapSet.«new/1» (Dispatcher.ofTable Erlang.program.fun_table depth) (.list elements) =
      .ok (set (ofList elements)) := by
  have plain : getMapKeys [.atom "__struct__"] (.list elements) = [] := by
    cases elements <;> rfl
  simp only [Elixir.MapSet.«new/1», plain, Elixir.Enum.«to_list/1», Erlang.erlang.«is_list/1_list»]
  simp [Erlang.sets.«from_list/2», Erlang.sets.«from_list/1», set, ofList]

theorem member_set (entries : Entries) (element : Term) :
    Elixir.MapSet.«member?/2» (set entries) element =
      .ok (if has entries element then .atom "true" else .atom "false") := by
  cases found : mapLookup entries element <;>
    simp [Elixir.MapSet.«member?/2», set, getMapKeys, Erlang.sets.«is_element/2», has, found]

theorem put_set (entries : Entries) (element : Term) :
    Elixir.MapSet.«put/2» (set entries) element = .ok (set (put element entries)) := by
  simp [Elixir.MapSet.«put/2», set, getMapKeys, Erlang.sets.«add_element/2», Erlang.maps.«update/3»,
    mapPut, mapLookup_cons, put]

theorem delete_set (entries : Entries) (element : Term) :
    Elixir.MapSet.«delete/2» (set entries) element = .ok (set (drop element entries)) := by
  simp [Elixir.MapSet.«delete/2», set, getMapKeys, Erlang.sets.«del_element/2», Erlang.maps.«update/3»,
    mapPut, mapLookup_cons, drop]

theorem toggle_set (entries : Entries) (element : Term) :
    Elixir.Shoddy.MapSets.«toggle/2» (set entries) element = .ok (set (flip element entries)) := by
  have struct : getMapKeys [.atom "__struct__"] (set entries) = [.atom "Elixir.MapSet"] := by
    simp [getMapKeys, set]
  simp only [Elixir.Shoddy.MapSets.«toggle/2», struct, member_set, put_set, delete_set]
  cases member : has entries element <;> simp [flip, member]

theorem put_or_delete_set (entries : Entries) (element : Term) (member : Bool) :
    Elixir.Shoddy.MapSets.«put_or_delete/3» (set entries) element (.atom (if member then "true" else "false")) =
      .ok (set (if member then put element entries else drop element entries)) := by
  have struct : getMapKeys [.atom "__struct__"] (set entries) = [.atom "Elixir.MapSet"] := by
    simp [getMapKeys, set]
  cases member <;> simp [Elixir.Shoddy.MapSets.«put_or_delete/3», struct, put_set, delete_set]

theorem of_boolean {term : Term} (test : Erlang.erlang.«is_boolean/1» term = .ok (.atom "true")) :
    ∃ member : Bool, term = .atom (if member then "true" else "false") := by
  unfold Erlang.erlang.«is_boolean/1» at test
  split at test
  · exact ⟨Bool.true, rfl⟩
  · exact ⟨Bool.false, rfl⟩
  · simp at test

end Elixir.Shoddy.MapSetsLawsTest

end
