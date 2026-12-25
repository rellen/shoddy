module

public import MapSets.Sets

@[expose] public section

namespace Elixir.Shoddy.MapSetsLawsTest

open Lynx Lynx.Term

/-- The elements that `Enum.uniq/1` keeps. `seen` has the elements before them. -/
def firsts (seen : Entries) : List Term → List Term
  | [] => []
  | head :: rest =>
    if has seen head then firsts seen rest else head :: firsts (mapPut head (.atom "true") seen) rest

/-- `Enum.uniq/1` puts the value `true` into its map for each element. -/
def Marked (seen : Entries) : Prop := ∀ key value, mapLookup seen key = some value → value = .atom "true"

theorem has_mark (seen : Entries) (element other : Term) :
    has (mapPut element (.atom "true") seen) other = (same other element || has seen other) := by
  by_cases equal : compareExact (fuel other element) other element = .eq <;> simp [has, equal]

theorem marked_mark {seen : Entries} (marked : Marked seen) (element : Term) :
    Marked (mapPut element (.atom "true") seen) := by
  intro key value found
  rw [mapLookup_mapPut] at found
  split at found
  · exact (Option.some.inj found).symm
  · exact marked key value found

theorem uniq_list_firsts (depth : Nat) (elements : List Term) (seen : Entries) (marked : Marked seen) :
    Elixir.Enum.«uniq_list/3» (Dispatcher.ofTable Erlang.program.fun_table depth) (.list elements)
      (.map seen) (.function false "Elixir.Enum" "-uniq/1-fun-0-" 1 #[]) =
        .ok (.list (firsts seen elements)) := by
  induction elements generalizing seen with
  | nil => simp [Elixir.Enum.«uniq_list/3», firsts]
  | cons head rest ih =>
    rw [Term.list, Elixir.Enum.«uniq_list/3»]
    cases found : mapLookup seen head with
    | none =>
      simp [Elixir.Enum.«-uniq/1-fun-0-/1», getMapKeys_single, found, firsts, has,
        Erlang.maps.«put/3», ih _ (marked_mark marked head)]
    | some value =>
      simp [Elixir.Enum.«-uniq/1-fun-0-/1», getMapKeys_single, found, firsts, has, marked _ _ found,
        ih _ marked]

theorem uniq_firsts (depth : Nat) (elements : List Term) :
    Elixir.Enum.«uniq/1» (Dispatcher.ofTable Erlang.program.fun_table depth) (.list elements) =
      .ok (.list (firsts [] elements)) := by
  have kept := uniq_list_firsts depth elements [] (by simp [Marked, mapLookup])
  simp [Elixir.Enum.«uniq/1», Elixir.Enum.«uniq_by/2», kept]

def flipAll (elements : List Term) (entries : Entries) : Entries :=
  elements.foldl (fun entries element => flip element entries) entries

theorem plain_flipAll (elements : List Term) {entries : Entries} (plain : Plain entries) :
    Plain (flipAll elements entries) := by
  induction elements generalizing entries with
  | nil => exact plain
  | cons head rest ih => exact ih (plain_flip plain head)

theorem has_flipAll (elements : List Term) (seen entries : Entries) (element : Term) :
    has (flipAll (firsts seen elements) entries) element =
      (has entries element ^^ (listed elements element && !has seen element)) := by
  induction elements generalizing seen entries with
  | nil => simp [firsts, flipAll, listed]
  | cons head rest ih =>
    have moved := has_congr (a := element) (b := head)
    cases known : has seen head with
    | true =>
      simp only [firsts, known, ite_true, ih, listed, List.any_cons]
      cases equal : same element head
      · simp
      · simp [moved equal, known]
    | false =>
      simp only [firsts, known, Bool.false_eq_true, ite_false, flipAll, List.foldl_cons] at ih ⊢
      simp only [ih, has_flip, has_mark, listed, List.any_cons]
      cases equal : same element head
      · simp
      · simp [moved equal, known]

theorem toggle_all_set (depth : Nat) (entries : Entries) (elements : List Term) :
    Elixir.Shoddy.MapSets.«toggle_all/2» (Dispatcher.ofTable Erlang.program.fun_table depth)
      (set entries) (.list elements) = .ok (set (flipAll (firsts [] elements) entries)) := by
  have folded (elements : List Term) :
      Elixir.Enum.«-reduce/3-lists^foldl/2-/3» (Dispatcher.ofTable Erlang.program.fun_table depth)
        (.list elements) (set entries)
        (.function false "Elixir.Shoddy.MapSets" "-toggle_all/2-fun-0-" 2 #[]) =
          .ok (set (flipAll elements entries)) := by
    induction elements generalizing entries with
    | nil => simp [Elixir.Enum.«-reduce/3-lists^foldl/2-/3», flipAll, Erlang.erlang.«is_function/2»]
    | cons head rest ih =>
      rw [Term.list, Elixir.Enum.«-reduce/3-lists^foldl/2-/3»]
      simp [Elixir.Shoddy.MapSets.«-toggle_all/2-fun-0-/2», toggle_set, ih, flipAll]
  have struct : getMapKeys [.atom "__struct__"] (set entries) = [.atom "Elixir.MapSet"] := by
    simp [getMapKeys, set]
  simp only [Elixir.Shoddy.MapSets.«toggle_all/2», struct, uniq_firsts, Elixir.Enum.«reduce/3»,
    Erlang.erlang.«is_list/1_list»]
  simp [folded]

/-- The members of the result of `toggle_all/2`. -/
theorem has_toggled (elements : List Term) (entries : Entries) (element : Term) :
    has (flipAll (firsts [] elements) entries) element =
      (has entries element ^^ listed elements element) := by
  have empty : has [] element = Bool.false := rfl
  simp [has_flipAll, empty]

end Elixir.Shoddy.MapSetsLawsTest

end
