# `Enum.group_by/3` has an old clause that calls the module `:Dict`. That module
# does not exist, and the translation stops if it cannot find a module. The laws
# cut off this module, so Lean proves that no law reaches it. Two test files
# cannot define the same module, so define this module only here.
defmodule :Dict do
  @moduledoc false
  use Lynx.Recorder

  def update(dict, _key, _initial, _fun), do: dict
end

defmodule Shoddy.ListsLawsTest do
  # The file laws_test.exs tells how a law operates, and why this module is not
  # async.
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Shoddy.Lists

  # The result of single/1 tells the elements or the length of the list.
  def single_describes(list) do
    case Lists.single(list) do
      {:ok, element} -> list === [element]
      {:error, :empty} -> list === []
      {:error, {:many, count}} -> count === length(list) and count > 1
    end
  end

  def opposite(:lt), do: :gt
  def opposite(:gt), do: :lt
  def opposite(:eq), do: :eq

  def reject(list, element), do: Enum.reject(list, &(&1 === element))

  def find_by(list, key_fun, key), do: Enum.find(list, &(key_fun.(&1) === key))

  def with_key(list, key_fun, key), do: Enum.filter(list, &(key_fun.(&1) === key))

  def index?(list, index), do: is_integer(index) and index >= 0 and index < length(list)

  def key_fun({_direction, fun}), do: fun
  def key_fun(fun), do: fun

  def key?({direction, fun}), do: direction in [:asc, :desc] and is_function(fun, 1)
  def key?(fun), do: is_function(fun, 1)

  def key_values(element, keys), do: Enum.map(keys, &key_fun(&1).(element))

  # The translation does not load modules, so this function does not accept a
  # key with a module. The argument `values` limits a law to key functions that
  # return for each element of the list.
  def sortable?(list, keys, values) do
    is_list(list) and match?([_ | _], keys) and Enum.all?(keys, &key?/1) and
      Enum.map(list, &key_values(&1, keys)) === values
  end

  def in_order?(list, keys), do: Lists.sorted?(list, &(Lists.compare_by_keys(&1, &2, keys) !== :gt))

  def equal_by_keys(list, element, keys), do: Enum.filter(list, &(Lists.compare_by_keys(&1, element, keys) === :eq))

  def count(list, element), do: Enum.count(list, &(&1 === element))

  @tag timeout: 300_000
  laws "elements" do
    prelude("lists/prelude")
    postlude(["lists/map", "lists/count", "lists/postlude", "lists/elements"])
    cutoff_impls(Enumerable, except: [List])
    cutoff(IO)
    cutoff(&Kernel.inspect/2)
    cutoff(&ArgumentError.exception/1)
    cutoff(&String.Chars.to_string/1)
    cutoff(&:lists.seq/3)
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&Enum.predicate_range/5)
    cutoff(&Enum.take_every_list/3)

    law(single_tells_length(list),
      requires: not List.improper?(list),
      ensures: single_describes(list),
      proof: ~LEAN"""
      simp only [«single_tells_length:requires/1», Lynx.Term.true] at requires
      obtain ⟨xs, rfl⟩ := ListTerms.proper requires
      rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩
      · rfl
      · simp [«single_tells_length:ensures/1», «single_describes/1», Elixir.Shoddy.Lists.«single/1»]
      · have counted := Erlang.erlang.«length/1_list» (x :: y :: xs)
        have several : (1 : Int) < xs.length + 1 + 1 := by omega
        simp [«single_tells_length:ensures/1», «single_describes/1», Elixir.Shoddy.Lists.«single/1»] at counted ⊢
        simp [counted, several]
      """
    )

    law(wrap_when_selects_one_condition(element, condition),
      ensures: Lists.wrap_when(element, condition) ++ Lists.wrap_when(element, !condition) === [element],
      proof: ~LEAN"""
      have alone : Erlang.erlang.«++/2» .nil (.list [element]) = .ok (.list [element]) := rfl
      have joined : Erlang.erlang.«++/2» (.list [element]) .nil = .ok (.list [element]) := rfl
      simp only [«wrap_when_selects_one_condition:ensures/2», Elixir.Shoddy.Lists.«wrap_when/2»]
      generalize falsy : Lynx.Term.isMember condition [.atom "false", .atom "nil"] = answer
      have shape : answer = .atom "true" ∨ answer = .atom "false" := by
        subst falsy
        simp only [Lynx.Term.isMember_cons, Lynx.Term.isMember_nil]
        repeat' split
        all_goals simp
      rcases shape with rfl | rfl
      · simp only [Lynx.Except.guard_eq, Lynx.Except.tryWith_ok, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok]
        simp [alone]
      · simp [joined]
      """
    )

    law(compact_removes_only_nil(list),
      requires: not List.improper?(list),
      ensures:
        nil not in Lists.compact(list) and
          length(Lists.compact(list)) + Enum.count(list, &is_nil/1) === length(list),
      proof: ~LEAN"""
      simp only [«compact_removes_only_nil:requires/1», Lynx.Term.true] at requires
      obtain ⟨xs, rfl⟩ := ListTerms.proper requires
      refine ⟨2, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have counted := ListTerms.count_list (depth + 1)
        (.function false "Elixir.Shoddy.ListsLawsTest" "-compact_removes_only_nil:ensures/1-fun-0-" 1 #[]) ListTerms.isNil xs
        (fun x _ => by simp [«-compact_removes_only_nil:ensures/1-fun-0-/1», ListTerms.equal_nil])
      have none : ¬ ∃ y ∈ xs.filter (!ListTerms.isNil ·), ListTerms.Same y (.atom "nil") := by
        simp [ListTerms.isNil]
      have total := ListTerms.length_split ListTerms.isNil xs
      simp only [Lynx.apply_eq, «compact_removes_only_nil:ensures/1», ListTerms.compact_list,
        Lynx.Except.ok_bind, ListTerms.member_list, none]
      simp [counted]
      omega
      """
    )

    law(compact_keeps_list_without_nil(list),
      requires: is_list(list) and nil not in list,
      ensures: Lists.compact(list) === list,
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned := returned bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «compact_keeps_list_without_nil:requires/1», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨xs, rfl, absent⟩ := ListTerms.absent returned.1 returned.2
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have kept : xs.filter (!ListTerms.isNil ·) = xs :=
        List.filter_eq_self.mpr fun x member => by simp [ListTerms.isNil, absent x member]
      simp [«compact_keeps_list_without_nil:ensures/1», ListTerms.compact_list, kept]
      """
    )

    # The argument `values` limits the law to a function that returns for each
    # element of the list.
    law(map_present_is_compact_map(list, fun, values),
      requires: is_function(fun, 1) and is_list(list) and Enum.map(list, fun) === values,
      ensures: Lists.map_present(list, fun) === Lists.compact(values),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 2, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      have returned := returned (depth + 1) (by omega)
      simp only [Lynx.apply_eq, «map_present_is_compact_map:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨⟨arity, listed⟩, returned⟩ := returned
      obtain ⟨xs, rfl, returns, same⟩ := ListTerms.mapped listed returned
      obtain ⟨ys, rfl, all⟩ := ListTerms.list_of_same same
      have flat := ListTerms.flat_map_list (ListTerms.table (depth + 2))
        (.function false "Elixir.Shoddy.Lists" "-map_present/2-fun-0-" 1 #[«fun»])
        (ListTerms.result (ListTerms.table (depth + 1)) «fun») xs
        (fun x member => by
          have called := returns x member
          simp only [Erlang.program.«Elixir.Shoddy.Lists:-map_present/2-fun-0-/1».pure,
            Elixir.Shoddy.Lists.«-map_present/2-fun-0-/2», called, Lynx.Except.ok_bind, ListTerms.same_atom]
          split <;> simp_all [ListTerms.table, ListTerms.same_atom])
      have equal := ListTerms.same_list.mpr (all.filter (test := (!ListTerms.isNil ·)) fun same => by
        rw [ListTerms.isNil_respects same])
      simp [«map_present_is_compact_map:ensures/3», Elixir.Shoddy.Lists.«map_present/2», arity, flat,
        ListTerms.compact_list, ListTerms.exact, equal]
      """
    )

    law(toggle_changes_only_element(list, element),
      requires: not List.improper?(list),
      ensures:
        element in Lists.toggle(list, element) === element not in list and
          reject(Lists.toggle(list, element), element) === reject(list, element),
      proof: ~LEAN"""
      simp only [«toggle_changes_only_element:requires/2», Lynx.Term.true] at requires
      obtain ⟨xs, rfl⟩ := ListTerms.proper requires
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have rejected (xs : List Lynx.Term) : «reject/2» (.ofTable Erlang.program.fun_table (depth + 1)) (.list xs) element =
          .ok (.list (xs.filter fun y => !decide (ListTerms.Same y element))) := by
        simp only [«reject/2», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
        exact ListTerms.reject_list _ _ (fun y => decide (ListTerms.Same y element)) xs
          (fun y _ => by simp [«-reject/2-fun-0-/2», ListTerms.exact])
      have changed : (∃ y ∈ ListTerms.toggled xs element, ListTerms.Same y element) ↔
          ¬ ∃ y ∈ xs, ListTerms.Same y element := by
        unfold ListTerms.toggled
        split <;> simp_all
      have kept : (ListTerms.toggled xs element).filter (fun y => !decide (ListTerms.Same y element)) =
          xs.filter (fun y => !decide (ListTerms.Same y element)) := by
        unfold ListTerms.toggled
        split <;> simp
      simp only [Lynx.apply_eq, «toggle_changes_only_element:ensures/2», ListTerms.toggle_list, ListTerms.member_list,
        Lynx.Except.ok_bind, changed, rejected, kept]
      by_cases there : ∃ y ∈ xs, ListTerms.Same y element <;> simp [there, Erlang.erlang.«not/1»]
      """
    )

    law(toggle_removes_new_element(list, element),
      requires: is_list(list) and element not in list,
      ensures: Lists.toggle(Lists.toggle(list, element), element) === list,
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned := returned bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «toggle_removes_new_element:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨xs, rfl, absent⟩ := ListTerms.absent returned.1 returned.2
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have kept : xs.filter (fun y => !decide (ListTerms.Same y element)) = xs :=
        List.filter_eq_self.mpr fun x member => by simp [absent x member]
      have back : ListTerms.toggled (ListTerms.toggled xs element) element = xs := by
        have missing : xs.any (fun y => decide (ListTerms.Same y element)) = false := by
          simpa using absent
        simp [ListTerms.toggled, missing, kept]
      simp [«toggle_removes_new_element:ensures/2», ListTerms.toggle_list, back]
      """
    )

    law(key_get_reads_first_list_first(first, second, key, default),
      requires: not List.improper?(first) and not List.improper?(second),
      ensures:
        Lists.key_get(first ++ second, key, default) ===
          Lists.key_get(first, key, Lists.key_get(second, key, default)),
      proof: ~LEAN"""
      have both : ∃ xs ys, first = .list xs ∧ second = .list ys := by
        simp only [«key_get_reads_first_list_first:requires/4», Lynx.Term.true, Lynx.Except.bind_eq_ok] at requires
        obtain ⟨improper, checked, others⟩ := requires
        split at others
        all_goals try (simp at others; done)
        obtain ⟨xs, rfl⟩ := ListTerms.proper (value := first) (by simp [checked, Erlang.erlang.«not/1»])
        obtain ⟨ys, rfl⟩ := ListTerms.proper (value := second) (by simpa using others)
        exact ⟨xs, ys, rfl, rfl⟩
      obtain ⟨xs, ys, rfl, rfl⟩ := both
      simp [«key_get_reads_first_list_first:ensures/4», ListTerms.key_get_list, ListTerms.lookup_append]
      """
    )

    law(key_get_agrees_with_map(map, key, default),
      requires: is_map(map),
      ensures: Lists.key_get(Map.to_list(map), key, default) === Map.get(map, key, default),
      proof: ~LEAN"""
      cases map <;> simp [«key_get_agrees_with_map:requires/3»] at requires
      rename_i entries
      have found := ListTerms.lookup_pairs (Lynx.Term.mapEntries entries) key default
      have single := Lynx.Term.getMapKeys_single key entries
      rw [Lynx.Term.mapLookup_mapEntries] at found
      simp only [«key_get_agrees_with_map:ensures/3», Erlang.maps.«to_list/1», Lynx.Except.ok_bind,
        ListTerms.key_get_list, found, Elixir.Map.«get/3», single]
      cases Lynx.Term.mapLookup entries key <;> simp
      """
    )

    law(move_changes_one_position(list, source, target),
      requires: index?(list, source) and index?(list, target),
      ensures:
        Enum.at(Lists.move(list, source, target), target) === Enum.at(list, source) and
          List.delete_at(Lists.move(list, source, target), target) === List.delete_at(list, source),
      proof: ~LEAN"""
      simp only [«move_changes_one_position:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      have listed : ∃ xs, list = .list xs := by
        have first := requires.1
        simp only [«index?/2», Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at first
        obtain ⟨-, count, counted, -⟩ := first
        exact ListTerms.of_list counted
      obtain ⟨xs, rfl⟩ := listed
      obtain ⟨source, rfl, first⟩ := ListTerms.index_of requires.1
      obtain ⟨target, rfl, second⟩ := ListTerms.index_of requires.2
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have short := List.length_eraseIdx_of_lt first
      have fits : target ≤ (xs.eraseIdx source).length := by omega
      have long := List.length_insertIdx_of_le_length fits xs[source]
      have inside : target < ((xs.eraseIdx source).insertIdx target xs[source]).length := by omega
      have placed : ((xs.eraseIdx source).insertIdx target xs[source])[target]? = some xs[source] := by
        rw [List.getElem?_insertIdx_self, ite_eq_left fits]
      simp [«move_changes_one_position:ensures/3», ListTerms.move_list, first, second, ListTerms.at_list,
        ListTerms.delete_at_list, inside, List.eraseIdx_insertIdx_self]
      """
    )

    law(move_back_restores_list(list, source, target),
      requires: index?(list, source) and index?(list, target),
      ensures: Lists.move(Lists.move(list, source, target), target, source) === list,
      proof: ~LEAN"""
      simp only [«move_back_restores_list:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨xs, rfl⟩ := ListTerms.list_of_index requires.1
      obtain ⟨source, rfl, first⟩ := ListTerms.index_of requires.1
      obtain ⟨target, rfl, second⟩ := ListTerms.index_of requires.2
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have short := List.length_eraseIdx_of_lt first
      have fits : target ≤ (xs.eraseIdx source).length := by omega
      have long := List.length_insertIdx_of_le_length fits xs[source]
      have same : ((xs.eraseIdx source).insertIdx target xs[source]).length = xs.length := by omega
      have placed : ((xs.eraseIdx source).insertIdx target xs[source])[target]'(by omega) = xs[source] :=
        List.getElem_insertIdx_self (by omega)
      have back := ListTerms.move_list depth ((xs.eraseIdx source).insertIdx target xs[source]) target source
        (by omega) (by omega)
      rw [placed, List.eraseIdx_insertIdx_self, ListTerms.insertIdx_eraseIdx_self xs source first] at back
      simp [«move_back_restores_list:ensures/3», ListTerms.move_list depth xs source target first second, back]
      """
    )

    law(cycle_next_rotates(before, current, rest),
      requires: is_list(before) and current not in before and not List.improper?(rest),
      ensures: Lists.cycle_next(before ++ [current | rest], current) === hd(rest ++ before ++ [current]),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned := returned bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «cycle_next_rotates:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨⟨listed, missing⟩, others⟩ := returned
      obtain ⟨xs, rfl, absent⟩ := ListTerms.absent (x := current) (value := before) listed missing
      obtain ⟨ys, rfl⟩ := ListTerms.proper (value := rest) others
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have found : (xs ++ current :: ys).findIdx? (fun x => decide (ListTerms.Same x current)) = some xs.length := by
        have none : xs.findIdx? (fun x => decide (ListTerms.Same x current)) = none := by simpa using absent
        simp [none, List.findIdx?_cons]
      have next := ListTerms.cycle_next_list depth (xs ++ current :: ys) current xs.length found
      have joined := Erlang.erlang.«++/2_lists» xs (current :: ys)
      have turned := Erlang.erlang.«++/2_lists» xs [current]
      have rotated := Erlang.erlang.«++/2_lists» ys (xs ++ [current])
      have first : ys ++ (xs ++ [current]) = ((xs ++ current :: ys)[(xs.length + 1) % (xs ++ current :: ys).length]?.getD (.atom "nil")) ::
          (ys ++ (xs ++ [current])).tail := by
        cases ys with
        | nil => cases xs <;> simp
        | cons y ys => simp [Nat.mod_eq_of_lt]
      rw [first] at rotated
      simp [«cycle_next_rotates:ensures/3», joined, next, turned, rotated, Erlang.erlang.«hd/1»]
      """
    )

    law(map_with_acc_carries_index(list),
      requires: not List.improper?(list),
      ensures:
        Lists.map_with_acc(list, 0, fn element, index -> {{element, index}, index + 1} end) === Enum.with_index(list),
      proof: ~LEAN"""
      simp only [«map_with_acc_carries_index:requires/1», Lynx.Term.true] at requires
      obtain ⟨xs, rfl⟩ := ListTerms.proper requires
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have mapped (xs : List Lynx.Term) (offset : Int) : ∃ last, Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3»
          (.ofTable Erlang.program.fun_table (depth + 1)) (.list xs) (.integer offset)
          (.function false "Elixir.Shoddy.ListsLawsTest" "-map_with_acc_carries_index:ensures/1-fun-0-" 2 #[]) =
            .ok (.tuple #[.list (ListTerms.numbered xs offset), last]) := by
        induction xs generalizing offset with
        | nil => exact ⟨.integer offset, by
            simp [Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3», Erlang.erlang.«is_function/2», ListTerms.numbered]⟩
        | cons x xs ih =>
          obtain ⟨last, rest⟩ := ih (offset + 1)
          exact ⟨last, by simp [Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3»,
            «-map_with_acc_carries_index:ensures/1-fun-0-/2», rest, ListTerms.numbered]⟩
      have indexed (xs : List Lynx.Term) (offset : Int) :
          Elixir.Enum.«with_index_list/2» (.list xs) (.integer offset) = .ok (.list (ListTerms.numbered xs offset)) := by
        induction xs generalizing offset with
        | nil => rfl
        | cons x xs ih => simp [Elixir.Enum.«with_index_list/2», ih, ListTerms.numbered]
      obtain ⟨last, reduced⟩ := mapped xs 0
      simp [«map_with_acc_carries_index:ensures/1», Elixir.Shoddy.Lists.«map_with_acc/3», Elixir.Enum.«map_reduce/3»,
        Erlang.erlang.«is_function/2», reduced, Elixir.Enum.«with_index/1», Elixir.Enum.«with_index/2», indexed]
      """
    )
  end

  @tag timeout: 300_000
  laws "keys" do
    prelude("lists/prelude")
    postlude(["lists/map", "lists/count", "lists/filter", "lists/postlude", "lists/keys"])
    cutoff_impls(Enumerable, except: [List])
    cutoff(:Dict)
    cutoff(IO)
    cutoff(&Kernel.inspect/2)
    cutoff(&ArgumentError.exception/1)
    cutoff(&KeyError.exception/1)
    cutoff(&String.Chars.to_string/1)
    cutoff(&Code.ensure_loaded?/1)
    cutoff(&:lists.seq/3)
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&Enum.predicate_range/5)

    law(duplicates_are_repeated_elements(list),
      requires: not List.improper?(list),
      ensures:
        Lists.duplicates(list) ===
          Enum.filter(Enum.uniq(list), fn element -> Enum.count(list, &(&1 === element)) > 1 end),
      proof: ~LEAN"""
      simp only [«duplicates_are_repeated_elements:requires/1», Lynx.Term.true] at requires
      obtain ⟨xs, rfl⟩ := ListTerms.proper requires
      refine ⟨3, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have kept := ListTerms.filter_list (ListTerms.table (depth + 3))
        (.function false "Elixir.Shoddy.ListsLawsTest" "-duplicates_are_repeated_elements:ensures/1-fun-1-" 1 #[.list xs])
        (fun x => decide (1 < xs.countP fun y => decide (ListTerms.Same y x))) (ListTerms.uniq (fun _ => false) xs)
        (fun x _ => by
          have counted := ListTerms.count_list (depth + 1)
            (.function false "Elixir.Shoddy.ListsLawsTest" "-duplicates_are_repeated_elements:ensures/1-fun-0-" 1 #[x])
            (fun y => decide (ListTerms.Same y x)) xs (fun y _ => by
              simp [«-duplicates_are_repeated_elements:ensures/1-fun-0-/2», ListTerms.exact])
          have cast : (1 : Int) < (xs.countP fun y => decide (ListTerms.Same y x)) ↔
              1 < xs.countP fun y => decide (ListTerms.Same y x) := by omega
          by_cases several : 1 < xs.countP fun y => decide (ListTerms.Same y x) <;>
            simp [«-duplicates_are_repeated_elements:ensures/1-fun-1-/2», counted, cast, several])
      simp [«duplicates_are_repeated_elements:ensures/1», ListTerms.duplicates_list, ListTerms.uniq_list, kept,
        ListTerms.repeated]
      """
    )

    law(has_duplicates_agrees_with_duplicates(list),
      requires: not List.improper?(list),
      ensures: Lists.has_duplicates?(list) === (Lists.duplicates(list) !== []),
      proof: ~LEAN"""
      simp only [«has_duplicates_agrees_with_duplicates:requires/1», Lynx.Term.true] at requires
      obtain ⟨xs, rfl⟩ := ListTerms.proper requires
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have empty := ListTerms.repeated_eq_nil xs
      simp only [Lynx.apply_eq, «has_duplicates_agrees_with_duplicates:ensures/1», ListTerms.has_duplicates_list,
        ListTerms.duplicates_list, ListTerms.not_exact, ListTerms.same_nil, ListTerms.exact, Lynx.Except.ok_bind]
      by_cases distinct : ListTerms.Distinct xs
      · simp [distinct, empty.mpr distinct]
      · cases found : ListTerms.repeated xs with
        | nil => exact absurd (empty.mp found) distinct
        | cons x rest =>
          have some : ¬ ListTerms.Same (.list (x :: rest)) .nil := by simp [ListTerms.same_nil]
          simp only [distinct, some, decide_not, decide_false, Bool.not_false, ListTerms.Same.refl, decide_true, ListTerms.bool_true]
          rfl
      """
    )

    # In this group, the argument `keys` limits each law to a key function that
    # returns for each element of the list.
    law(all_same_by_means_one_key(list, key_fun, keys),
      requires: is_function(key_fun, 1) and is_list(list) and Enum.map(list, key_fun) === keys,
      ensures: Lists.all_same_by?(list, key_fun) === length(Enum.uniq(keys)) <= 1,
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      have outer := returned (depth + 1) (by omega)
      have inner := returned depth (by omega)
      simp only [Lynx.apply_eq, «all_same_by_means_one_key:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at outer inner
      obtain ⟨⟨arity, listed⟩, outer⟩ := outer
      obtain ⟨xs, rfl, returns, same⟩ := ListTerms.mapped listed outer
      obtain ⟨ys, rfl, all⟩ := ListTerms.list_of_same same
      obtain ⟨zs, equal, returns', same'⟩ := ListTerms.mapped listed inner.2
      obtain rfl := ListTerms.list_inj equal
      have all' := ListTerms.same_list.mp same'
      have unique := ListTerms.uniq_list depth ys
      cases xs with
      | nil =>
        cases ys with
        | cons => simp [ListTerms.SameAll] at all
        | nil =>
          simp [ListTerms.uniq] at unique
          simp [«all_same_by_means_one_key:ensures/3», Elixir.Shoddy.Lists.«all_same_by?/2», arity, unique, Erlang.erlang.«length/1»]
      | cons x xs =>
        cases ys with
        | nil => simp [ListTerms.SameAll] at all
        | cons y ys =>
          let key := ListTerms.result (ListTerms.table (depth + 1)) key_fun x
          have called := returns x (.head _)
          have tested := ListTerms.all_list (ListTerms.table (depth + 1))
            (.function false "Elixir.Shoddy.Lists" "-all_same_by?/2-fun-0-" 1 #[key, key_fun])
            (fun z => decide (ListTerms.Same (ListTerms.result (ListTerms.table depth) key_fun z) key)) xs
            (fun z member => by
              have called := returns' z (.tail _ member)
              simp [Elixir.Shoddy.Lists.«-all_same_by?/2-fun-0-/3», called, ListTerms.exact])
          have agree : (xs.all fun z => decide (ListTerms.Same (ListTerms.result (ListTerms.table depth) key_fun z) key)) =
              ys.all fun z => decide (ListTerms.Same z y) := by
            have equal := ListTerms.Respects.all (ListTerms.respects_same y) all'.2
            simp only [List.all_map] at equal
            rw [← equal]
            simp only [key, all.1.right, Function.comp_def]
          have shape : ListTerms.uniq (fun _ => false) (y :: ys) =
              y :: ListTerms.uniq (fun z => decide (ListTerms.Same z y)) ys := by simp [ListTerms.uniq]
          have counted := Erlang.erlang.«length/1_list» (ListTerms.uniq (fun _ => false) (y :: ys))
          have one := ListTerms.uniq_eq_nil (fun z => decide (ListTerms.Same z y)) ys
          have total : ((ListTerms.uniq (fun _ => false) (y :: ys)).length : Int) ≤ 1 ↔
              ys.all (fun z => decide (ListTerms.Same z y)) = true := by
            rw [shape, List.all_eq_true, ← one, ← List.length_eq_zero_iff, List.length_cons]
            omega
          rw [agree] at tested
          simp only [key] at tested
          by_cases single : ys.all (fun z => decide (ListTerms.Same z y)) = true <;>
            simp [«all_same_by_means_one_key:ensures/3», Elixir.Shoddy.Lists.«all_same_by?/2», arity, called, tested, unique,
              counted, total, single]
      """
    )

    law(group_by_in_order_keeps_order(list, key_fun, keys),
      requires: is_function(key_fun, 1) and is_list(list) and Enum.map(list, key_fun) === keys,
      ensures:
        Lists.group_by_in_order(list, key_fun) ===
          Enum.map(Enum.uniq(keys), fn key -> {key, Enum.filter(list, &(key_fun.(&1) === key))} end),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 2, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      have outer := returned (depth + 1) (by omega)
      have inner := returned depth (by omega)
      simp only [Lynx.apply_eq, «group_by_in_order_keeps_order:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at outer inner
      obtain ⟨⟨arity, listed⟩, outer⟩ := outer
      obtain ⟨xs, rfl, returns, same⟩ := ListTerms.mapped listed outer
      obtain ⟨ys, rfl, all⟩ := ListTerms.list_of_same same
      obtain ⟨zs, equal, returns', same'⟩ := ListTerms.mapped listed inner.2
      obtain rfl := ListTerms.list_inj equal
      have agree := ListTerms.agree all (ListTerms.same_list.mp same')
      have unique := ListTerms.uniq_list (depth + 1) ys
      have grouped := ListTerms.group_list (depth + 1) key_fun _ xs arity returns
      have expected := ListTerms.map_list (ListTerms.table (depth + 2))
        (.function false "Elixir.Shoddy.ListsLawsTest" "-group_by_in_order_keeps_order:ensures/3-fun-1-" 1 #[.list xs, key_fun])
        (fun key => .tuple #[key, .list (ListTerms.group (ListTerms.result (ListTerms.table (depth + 1)) key_fun) key xs)])
        (ListTerms.uniq (fun _ => false) ys) rfl (fun key _ => by
          have kept := ListTerms.filter_list (ListTerms.table (depth + 1))
            (.function false "Elixir.Shoddy.ListsLawsTest" "-group_by_in_order_keeps_order:ensures/3-fun-0-" 1 #[key_fun, key])
            (fun x => decide (ListTerms.Same (ListTerms.result (ListTerms.table (depth + 1)) key_fun x) key)) xs
            (fun x member => by
              have called := returns' x member
              simp [«-group_by_in_order_keeps_order:ensures/3-fun-0-/3», called, ListTerms.exact, (agree x member).left])
          simp only [ListTerms.table] at kept
          simp [«-group_by_in_order_keeps_order:ensures/3-fun-1-/3», kept, ListTerms.group])
      have equal := ListTerms.same_list.mpr ((all.uniq (seen := fun _ => false) fun _ => rfl).map
        (f := fun key => .tuple #[key, .list (ListTerms.group (ListTerms.result (ListTerms.table (depth + 1)) key_fun) key xs)])
        (fun key _ other same => (ListTerms.same_tuple _ _ _ _).mpr ⟨same, by rw [ListTerms.group_same same]; exact ListTerms.Same.refl _⟩))
      simp [«group_by_in_order_keeps_order:ensures/3», grouped, unique, expected, ListTerms.exact, equal]
      """
    )

    law(index_by_first_finds_first_element(list, key_fun, keys, key),
      requires: is_function(key_fun, 1) and is_list(list) and Enum.map(list, key_fun) === keys,
      ensures: Map.get(Lists.index_by(list, key_fun, on_duplicate: :first), key) === find_by(list, key_fun, key),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 2, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      have returned := returned (depth + 1) (by omega)
      simp only [Lynx.apply_eq, «index_by_first_finds_first_element:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨⟨arity, listed⟩, returned⟩ := returned
      obtain ⟨xs, rfl, returns, -⟩ := ListTerms.mapped listed returned
      have indexed := ListTerms.index_by_rule depth key_fun _ xs "first" (.inl rfl) arity returns
      have searched := ListTerms.find_list (ListTerms.table (depth + 2))
        (.function false "Elixir.Shoddy.ListsLawsTest" "-find_by/3-fun-0-" 1 #[key_fun, key])
        (fun x => decide (ListTerms.Same (ListTerms.result (ListTerms.table (depth + 1)) key_fun x) key)) xs
        (fun x member => by
          have called := returns x member
          simp [«-find_by/3-fun-0-/3», called, ListTerms.exact])
      rw [ListTerms.index_first] at indexed
      simp [«index_by_first_finds_first_element:ensures/4», «find_by/3», indexed, ListTerms.get_map, ListTerms.lookup_first,
        ListTerms.lookup_keyed, searched]
      """
    )

    # The law `has_duplicates_agrees_with_duplicates` gives the meaning of
    # `has_duplicates?/1`, so the condition can use this function.
    law(index_by_ignores_rule_for_unique_keys(list, key_fun, keys, rule),
      requires:
        is_function(key_fun, 1) and is_list(list) and Enum.map(list, key_fun) === keys and
          not Lists.has_duplicates?(keys) and
          rule in [:first, :last],
      ensures: Lists.index_by(list, key_fun) === Lists.index_by(list, key_fun, on_duplicate: rule),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 2, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      have returned := returned (depth + 1) (by omega)
      simp only [Lynx.apply_eq, «index_by_ignores_rule_for_unique_keys:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨⟨⟨⟨arity, listed⟩, returned⟩, single⟩, known⟩ := returned
      obtain ⟨xs, rfl, returns, same⟩ := ListTerms.mapped listed returned
      obtain ⟨ys, rfl, all⟩ := ListTerms.list_of_same same
      have distinct : ListTerms.Distinct ((ListTerms.keyed (ListTerms.result (ListTerms.table (depth + 1)) key_fun) xs).map Prod.fst) := by
        rw [ListTerms.keyed_keys, all.distinct]
        by_cases distinct : ListTerms.Distinct ys
        · exact distinct
        · simp [ListTerms.has_duplicates_list, distinct, Erlang.erlang.«not/1»] at single
      have default := ListTerms.index_by_default depth key_fun _ xs arity returns
      rw [ListTerms.index_distinct _ distinct] at default
      have rules : rule = .atom "first" ∨ rule = .atom "last" := by
        by_cases first : rule = .atom "first"
        · exact .inl first
        · by_cases last : rule = .atom "last"
          · exact .inr last
          · simp [first, last] at known
      rcases rules with rfl | rfl
      · have indexed := ListTerms.index_by_rule depth key_fun _ xs "first" (.inl rfl) arity returns
        rw [ListTerms.index_first] at indexed
        simp [«index_by_ignores_rule_for_unique_keys:ensures/4», default, indexed, ListTerms.exact, ListTerms.same_index distinct]
      · have indexed := ListTerms.index_by_rule depth key_fun _ xs "last" (.inr rfl) arity returns
        rw [ListTerms.index_last] at indexed
        simp [«index_by_ignores_rule_for_unique_keys:ensures/4», default, indexed]
      """
    )

    law(upsert_by_keeps_other_keys(list, key_fun, keys, element, key, place),
      requires:
        is_function(key_fun, 1) and is_list(list) and Enum.map(list, key_fun) === keys and key_fun.(element) === key and
          place in [:start, :end],
      ensures:
        Enum.map(Lists.upsert_by(list, key_fun, element, at: place), key_fun) ===
          if(key in keys, do: keys, else: if(place === :start, do: [key | keys], else: keys ++ [key])),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      have outer := returned (depth + 1) (by omega)
      have inner := returned depth (by omega)
      simp only [Lynx.apply_eq, «upsert_by_keeps_other_keys:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at outer inner
      obtain ⟨⟨⟨⟨arity, listed⟩, outer⟩, called⟩, known⟩ := outer
      obtain ⟨xs, rfl, returns, same⟩ := ListTerms.mapped listed outer
      obtain ⟨ys, rfl, all⟩ := ListTerms.list_of_same same
      obtain ⟨zs, equal, returns', same'⟩ := ListTerms.mapped listed inner.1.1.2
      obtain rfl := ListTerms.list_inj equal
      obtain ⟨start, rfl⟩ := ListTerms.place_of known
      obtain ⟨called, found⟩ := ListTerms.returned_key called
      have agree := ListTerms.agree (ListTerms.same_list.mp same') all
      have updated := ListTerms.upsert_list depth key_fun _ xs element _ start arity called returns'
      have mapped := ListTerms.map_list _ key_fun _ (ListTerms.upserted (ListTerms.result (ListTerms.table depth) key_fun)
        (ListTerms.result (ListTerms.table (depth + 1)) key_fun element) element start xs) arity (fun x member =>
        (ListTerms.mem_upserted member).elim (fun equal => equal ▸ called) (returns x))
      have there := ListTerms.member_list (ListTerms.table (depth + 1)) key ys
      have members := all.member key
      have placed := Erlang.erlang.«++/2_lists» ys [key]
      simp only [Lynx.apply_eq, «upsert_by_keeps_other_keys:ensures/6», updated, mapped, there, Lynx.Except.ok_bind]
      cases position : xs.findIdx? (fun x => decide (ListTerms.Same (ListTerms.result (ListTerms.table depth) key_fun x)
          (ListTerms.result (ListTerms.table (depth + 1)) key_fun element))) with
      | some index =>
        obtain ⟨kept, x, member, equal⟩ := ListTerms.set_keys agree position (ListTerms.Same.refl _)
        have inside : ∃ y ∈ ys, ListTerms.Same y key :=
          members.mp ⟨_, List.mem_map_of_mem member, equal.trans found⟩
        have equal := (ListTerms.same_list.mpr kept).trans same
        rw [List.map_set] at equal
        simp [inside, ListTerms.upserted, position, ListTerms.exact, equal]
      | none =>
        have outside : ¬ ∃ y ∈ ys, ListTerms.Same y key := by
          rw [← members]
          rintro ⟨_, member, equal⟩
          obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
          simp only [List.findIdx?_eq_none_iff, decide_eq_false_iff_not] at position
          exact position x inside ((agree x inside).trans (equal.trans found.symm))
        cases start
        · have equal := ListTerms.same_list.mpr (all.append (bs := [ListTerms.result (ListTerms.table (depth + 1)) key_fun element])
            (ys := [key]) (by simpa [ListTerms.SameAll] using found))
          simp [outside, ListTerms.upserted, position, ListTerms.exact, ListTerms.place, ListTerms.same_atom] at placed equal ⊢
          simp [placed, equal]
        · have equal := (ListTerms.same_cons _ _ _ _).mpr ⟨found, same⟩
          simp [outside, ListTerms.upserted, position, ListTerms.exact, ListTerms.place] at equal ⊢
          simp [equal]
      """
    )

    law(upsert_by_idempotent(list, key_fun, keys, element, key, place),
      requires:
        is_function(key_fun, 1) and is_list(list) and Enum.map(list, key_fun) === keys and key_fun.(element) === key and
          place in [:start, :end],
      ensures:
        Lists.upsert_by(Lists.upsert_by(list, key_fun, element, at: place), key_fun, element, at: place) ===
          Lists.upsert_by(list, key_fun, element, at: place),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      have outer := returned (depth + 1) (by omega)
      have inner := returned depth (by omega)
      simp only [Lynx.apply_eq, «upsert_by_idempotent:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at outer inner
      obtain ⟨⟨⟨⟨arity, listed⟩, -⟩, called⟩, known⟩ := outer
      obtain ⟨⟨⟨-, inner⟩, called'⟩, -⟩ := inner
      obtain ⟨xs, rfl, returns, -⟩ := ListTerms.mapped listed inner
      obtain ⟨start, rfl⟩ := ListTerms.place_of known
      obtain ⟨called, found⟩ := ListTerms.returned_key called
      obtain ⟨called', found'⟩ := ListTerms.returned_key called'
      have first := ListTerms.upsert_list depth key_fun _ xs element _ start arity called returns
      have second := ListTerms.upsert_list depth key_fun _ (ListTerms.upserted (ListTerms.result (ListTerms.table depth) key_fun)
        (ListTerms.result (ListTerms.table (depth + 1)) key_fun element) element start xs) element _ start arity called (fun x member =>
        (ListTerms.mem_upserted member).elim (fun equal => equal ▸ called') (returns x))
      rw [ListTerms.upserted_twice (found'.trans found.symm)] at second
      simp [«upsert_by_idempotent:ensures/6», first, second]
      """
    )

    law(join_by_finds_partner(left, right, left_key, right_key, left_keys, right_keys),
      requires:
        is_function(left_key, 1) and is_function(right_key, 1) and is_list(left) and is_list(right) and
          Enum.map(left, left_key) === left_keys and
          Enum.map(right, right_key) === right_keys and not Lists.has_duplicates?(Lists.compact(right_keys)),
      ensures:
        Lists.join_by(left, right, left_key, right_key) ===
          Enum.map(left, fn element ->
            key = left_key.(element)
            {element, if(key !== nil, do: find_by(right, right_key, key))}
          end),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 2, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      have outer := returned (depth + 1) (by omega)
      have inner := returned depth (by omega)
      simp only [Lynx.apply_eq, «join_by_finds_partner:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at outer inner
      obtain ⟨⟨⟨⟨⟨⟨left_arity, right_arity⟩, left_listed⟩, right_listed⟩, lefts⟩, rights⟩, single⟩ := outer
      obtain ⟨xs, rfl, left_returns, -⟩ := ListTerms.mapped left_listed lefts
      obtain ⟨ys, rfl, right_returns, same⟩ := ListTerms.mapped right_listed rights
      obtain ⟨keys, rfl, all⟩ := ListTerms.list_of_same same
      obtain ⟨zs, equal, right_returns', same'⟩ := ListTerms.mapped right_listed inner.1.2
      obtain rfl := ListTerms.list_inj equal
      have agree := ListTerms.agree all (ListTerms.same_list.mp same')
      let right := ListTerms.result (ListTerms.table (depth + 1)) right_key
      have distinct : ListTerms.Distinct ((ListTerms.withKey right ys).map right) := by
        have kept := all.filter (test := (!ListTerms.isNil ·)) fun same => by rw [ListTerms.isNil_respects same]
        rw [List.filter_map] at kept
        refine kept.distinct.mpr ?_
        by_cases distinct : ListTerms.Distinct (keys.filter (!ListTerms.isNil ·))
        · exact distinct
        · simp [ListTerms.compact_list, ListTerms.has_duplicates_list, distinct, Erlang.erlang.«not/1»] at single
      have indexed := ListTerms.keyed_index (depth + 1) right_key right ys right_returns distinct
      let partner (x : Lynx.Term) : Lynx.Term :=
        .tuple #[x, (if ListTerms.isNil (ListTerms.result (ListTerms.table (depth + 1)) left_key x) then none
          else ys.find? fun y => decide (ListTerms.Same (right y)
            (ListTerms.result (ListTerms.table (depth + 1)) left_key x))).getD (.atom "nil")]
      have joined := ListTerms.map_list (ListTerms.table (depth + 2))
        (.function false "Elixir.Shoddy.Lists" "-join_by/4-fun-2-" 1
          #[.map (Lynx.Term.mapPutAll [] (ListTerms.keyed right (ListTerms.withKey right ys))), left_key])
        partner xs rfl (fun x member => by
          have called := left_returns x member
          simp [Elixir.Shoddy.Lists.«-join_by/4-fun-2-/3», called, ListTerms.get_map,
            ListTerms.lookup_last (pairs := ListTerms.keyed right (ListTerms.withKey right ys))
              (by rwa [ListTerms.keyed_keys]), ListTerms.lookup_with_key, partner])
      have expected := ListTerms.map_list (ListTerms.table (depth + 2))
        (.function false "Elixir.Shoddy.ListsLawsTest" "-join_by_finds_partner:ensures/6-fun-0-" 1
          #[.list ys, left_key, right_key]) partner xs rfl (fun x member => by
          have called := left_returns x member
          let key := ListTerms.result (ListTerms.table (depth + 1)) left_key x
          have searched := ListTerms.find_list (ListTerms.table (depth + 1))
            (.function false "Elixir.Shoddy.ListsLawsTest" "-find_by/3-fun-0-" 1 #[right_key, key])
            (fun y => decide (ListTerms.Same (right y) key)) ys (fun y member => by
              have called := right_returns' y member
              simp [«-find_by/3-fun-0-/3», called, ListTerms.exact, right, (agree y member).left])
          by_cases absent : ListTerms.Same key (.atom "nil") <;> simp only [key] at absent searched <;>
            simp [«-join_by_finds_partner:ensures/6-fun-0-/4», called, ListTerms.not_exact, absent, «find_by/3», searched, partner,
              ListTerms.isNil])
      simp only [ListTerms.table, Lynx.Except.bind_eq_ok] at indexed
      obtain ⟨pairs, mapped, kept, rejected, indexed⟩ := indexed
      simp [«join_by_finds_partner:ensures/6», Elixir.Shoddy.Lists.«join_by/4», left_arity, right_arity, mapped, rejected, indexed, joined, expected]
      """
    )

    law(duplicates_by_groups_elements_with_repeated_key(list, key_fun, keys, key),
      requires: is_function(key_fun, 1) and is_list(list) and Enum.map(list, key_fun) === keys,
      ensures:
        Map.fetch(Lists.duplicates_by(list, key_fun), key) ===
          case with_key(list, key_fun, key) do
            [_, _ | _] = elements -> {:ok, elements}
            _ -> :error
          end,
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have shape (depth : Nat) (deep : bound ≤ depth) := returned depth deep
      simp only [Lynx.apply_eq, «duplicates_by_groups_elements_with_repeated_key:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at shape
      obtain ⟨xs, rfl, -⟩ := ListTerms.mapped (shape bound (Nat.le_refl _)).1.2 (shape bound (Nat.le_refl _)).2
      refine ⟨bound + xs.length + 1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      obtain ⟨⟨arity, listed⟩, mapped⟩ := shape depth (by omega)
      obtain ⟨ys, same, returns, -⟩ := ListTerms.mapped listed mapped
      obtain rfl := ListTerms.list_inj same
      obtain ⟨kept, repeated, looked⟩ := ListTerms.duplicates_by_list depth key_fun _ xs arity returns (by omega)
      have chosen := ListTerms.with_key_list depth key_fun key _ xs returns
      have found := looked key
      generalize ListTerms.group (ListTerms.result (ListTerms.table depth) key_fun) key xs = elements at chosen found
      rcases elements with _ | ⟨x, _ | ⟨y, elements⟩⟩ <;> simp at chosen found <;>
        simp [«duplicates_by_groups_elements_with_repeated_key:ensures/4», repeated, chosen, Erlang.maps.«find/2», found]
      """
    )

    law(group_join_by_finds_partners(left, right, left_key, right_key, left_keys, right_keys),
      requires:
        is_function(left_key, 1) and is_function(right_key, 1) and is_list(left) and is_list(right) and
          Enum.map(left, left_key) === left_keys and Enum.map(right, right_key) === right_keys,
      ensures:
        Lists.group_join_by(left, right, left_key, right_key) ===
          Enum.map(left, fn element ->
            key = left_key.(element)
            {element, if(key === nil, do: [], else: with_key(right, right_key, key))}
          end),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 2, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      have outer := returned (depth + 1) (by omega)
      have inner := returned depth (by omega)
      simp only [Lynx.apply_eq, «group_join_by_finds_partners:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at outer inner
      obtain ⟨⟨⟨⟨⟨left_arity, right_arity⟩, left_listed⟩, right_listed⟩, lefts⟩, rights⟩ := outer
      obtain ⟨xs, rfl, left_returns, -⟩ := ListTerms.mapped left_listed lefts
      obtain ⟨ys, rfl, right_returns, same⟩ := ListTerms.mapped right_listed rights
      obtain ⟨keys, rfl, all⟩ := ListTerms.list_of_same same
      obtain ⟨zs, equal, right_returns', same'⟩ := ListTerms.mapped right_listed inner.2
      obtain rfl := ListTerms.list_inj equal
      have agree := ListTerms.agree all (ListTerms.same_list.mp same')
      obtain ⟨entries, grouped, looked⟩ := ListTerms.joined_groups (depth + 1) right_key _ ys right_returns
      let right := ListTerms.result (ListTerms.table (depth + 1)) right_key
      let partners (x : Lynx.Term) : Lynx.Term :=
        let key := ListTerms.result (ListTerms.table (depth + 1)) left_key x
        .tuple #[x, .list (if ListTerms.isNil key then [] else ListTerms.group right key ys)]
      have joined := ListTerms.map_list (ListTerms.table (depth + 2))
        (.function false "Elixir.Shoddy.Lists" "-group_join_by/4-fun-4-" 1 #[.map entries, left_key]) partners xs rfl (fun x member => by
          have called := left_returns x member
          have found := looked (ListTerms.result (ListTerms.table (depth + 1)) left_key x)
          simp [Elixir.Shoddy.Lists.«-group_join_by/4-fun-4-/3», called, ListTerms.get_default, found, partners, right])
      have expected := ListTerms.map_list (ListTerms.table (depth + 2))
        (.function false "Elixir.Shoddy.ListsLawsTest" "-group_join_by_finds_partners:ensures/6-fun-0-" 1
          #[.list ys, left_key, right_key]) partners xs rfl (fun x member => by
          have called := left_returns x member
          let key := ListTerms.result (ListTerms.table (depth + 1)) left_key x
          have chosen := ListTerms.with_key_list depth right_key key _ ys right_returns'
          have equal : ListTerms.group (ListTerms.result (ListTerms.table depth) right_key) key ys = ListTerms.group right key ys :=
            List.filter_congr fun y member => by simp [(agree y member).left, right]
          rw [equal] at chosen
          by_cases absent : ListTerms.Same key (.atom "nil") <;> simp only [key] at absent chosen <;>
            simp [«-group_join_by_finds_partners:ensures/6-fun-0-/4», called, ListTerms.exact, absent, chosen, partners, ListTerms.isNil])
      simp only [ListTerms.table, Lynx.Except.bind_eq_ok] at grouped
      obtain ⟨pairs, mapped, kept, rejected, grouped⟩ := grouped
      simp [«group_join_by_finds_partners:ensures/6», Elixir.Shoddy.Lists.«group_join_by/4», left_arity, right_arity, mapped, rejected,
        grouped, joined, expected]
      """
    )
  end

  @tag timeout: 300_000
  laws "order" do
    prelude(["lists/prelude", "lists/stable"])
    postlude(["lists/map", "lists/count", "lists/filter", "lists/order", "lists/sort"])
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Kernel.inspect/2)
    cutoff(&ArgumentError.exception/1)
    cutoff(&Code.ensure_loaded?/1)
    cutoff(&String.Chars.to_string/1)
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&Enum.sort_merge/3)
    cutoff(&:lists.keysplit_1/8)
    cutoff(&:lists.keysplit_2/8)

    # The law uses `==/2`, because `Enum.sort/2` with `:desc` can change the
    # order of 0.0 and -0.0.
    law(sorted_means_sort_keeps_list(list, order),
      requires: order in [:asc, :desc] and not List.improper?(list),
      ensures: Lists.sorted?(list, order) === (Enum.sort(list, order) == list),
      proof: ~LEAN"""
      simp only [«sorted_means_sort_keeps_list:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨known, listed⟩ := requires
      obtain ⟨xs, rfl⟩ := ListTerms.proper listed
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have orders : order = .atom "asc" ∨ order = .atom "desc" := by
        by_cases first : order = .atom "asc"
        · exact .inl first
        · by_cases second : order = .atom "desc"
          · exact .inr second
          · simp [first, second] at known
      have ordered : Erlang.lists.«sort/1» (.list xs) = .ok (.list (Lynx.Term.sort xs)) := by
        simp [Erlang.lists.«sort/1»]
      have reversed : Erlang.lists.«reverse/1» (.list (Lynx.Term.sort xs)) = .ok (.list (Lynx.Term.sort xs).reverse) := by
        rcases Lynx.Term.sort xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
        · rfl
        · rfl
        · rfl
        · have turned := Erlang.lists.«reverse/2_lists» (z :: rest) [y, x]
          simp [Erlang.lists.«reverse/1»] at turned ⊢
          exact turned
      rcases orders with rfl | rfl
      · simp [«sorted_means_sort_keeps_list:ensures/2», ListTerms.sorted_ascending, Elixir.Enum.«sort/2», ordered,
          ListTerms.equal_result, ListTerms.equal_lists]
      · simp [«sorted_means_sort_keeps_list:ensures/2», ListTerms.sorted_descending, Elixir.Enum.«sort/2», ordered,
          reversed, ListTerms.equal_result, ListTerms.equal_lists]
      """
    )

    # A key function can raise, so the condition calls `compare_by_keys/3`. The
    # translation does not load modules, so the law does not include a key with
    # a module.
    law(compare_by_keys_antisymmetric(first, second, keys),
      requires: Lists.compare_by_keys(first, second, keys) in [:lt, :eq, :gt],
      ensures: Lists.compare_by_keys(second, first, keys) === opposite(Lists.compare_by_keys(first, second, keys)),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      have returned := returned (depth + 1) (by omega)
      simp only [Lynx.apply_eq, «compare_by_keys_antisymmetric:requires/3», Lynx.Term.true, Lynx.Except.bind_eq_ok] at returned
      obtain ⟨order, compared, -⟩ := returned
      have unfolded (a b : Lynx.Term) (listed : ∃ head tail, keys = .cons head tail) :
          Elixir.Shoddy.Lists.«compare_by_keys/3» (ListTerms.table (depth + 1)) a b keys = (do
            let specs ← Elixir.Enum.«map/2» (ListTerms.table (depth + 1)) keys (.function false "Elixir.Shoddy.Lists" "key_spec!" 1 #[])
            let firsts ← Elixir.Shoddy.Lists.«key_values/2» (ListTerms.table (depth + 1)) a specs
            let seconds ← Elixir.Shoddy.Lists.«key_values/2» (ListTerms.table (depth + 1)) b specs
            Elixir.Shoddy.Lists.«compare_values/3» (ListTerms.table (depth + 1)) firsts seconds specs) := by
        obtain ⟨head, tail, rfl⟩ := listed
        simp [Elixir.Shoddy.Lists.«compare_by_keys/3»]
      have listed : ∃ head tail, keys = .cons head tail := by
        cases keys <;> simp [Elixir.Shoddy.Lists.«compare_by_keys/3»] at compared ⊢
      rw [unfolded first second listed] at compared
      have proper : Erlang.erlang.«is_list/1» keys = .ok (.atom "true") := by
        obtain ⟨head, tail, rfl⟩ := listed
        simp
      simp only [Lynx.Except.bind_eq_ok] at compared
      obtain ⟨specs, planned, firsts, one, seconds, two, -⟩ := compared
      obtain ⟨parts, parted, returns, rfl⟩ := ListTerms.map_returned proper planned
      have plain : ∀ spec ∈ parts.map (ListTerms.result (ListTerms.table (depth + 1))
          (.function false "Elixir.Shoddy.Lists" "key_spec!" 1 #[])), ListTerms.Plain spec := by
        intro spec member
        obtain ⟨key, inside, rfl⟩ := List.mem_map.mp member
        have called := returns key inside
        rw [Erlang.program.«Elixir.Shoddy.Lists:key_spec!/1».pure] at called
        exact ListTerms.plain_spec _ _ _ called
      simp only [Elixir.Shoddy.Lists.«key_values/2», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind] at one two
      obtain ⟨specs, same, -, rfl⟩ := ListTerms.map_returned (by simp) one
      obtain rfl := ListTerms.list_inj same
      obtain ⟨specs, same, -, rfl⟩ := ListTerms.map_returned (by simp) two
      obtain rfl := ListTerms.list_inj same
      obtain ⟨order, forward, backward⟩ := ListTerms.compare_values_reverse (ListTerms.table (depth + 1))
        (ListTerms.result (ListTerms.table (depth + 1)) (.function false "Elixir.Shoddy.Lists" "-key_values/2-fun-0-" 1 #[first]))
        (ListTerms.result (ListTerms.table (depth + 1)) (.function false "Elixir.Shoddy.Lists" "-key_values/2-fun-0-" 1 #[second]))
        _ plain
      have there := unfolded first second listed
      have back := unfolded second first listed
      simp only [Elixir.Shoddy.Lists.«key_values/2», Lynx.Except.pure_eq_ok, planned, one, two, Lynx.Except.ok_bind, forward] at there
      simp only [Elixir.Shoddy.Lists.«key_values/2», Lynx.Except.pure_eq_ok, planned, one, two, Lynx.Except.ok_bind, backward] at back
      cases order <;> simp only [ListTerms.orderTerm, Ordering.swap] at there back <;>
        simp [«compare_by_keys_antisymmetric:ensures/3», there, back, «opposite/1»]
      """
    )

    law(sort_by_keys_puts_list_in_order(list, keys, values),
      requires: sortable?(list, keys, values),
      ensures: in_order?(Lists.sort_by_keys(list, keys), keys),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned (depth : Nat) (deep : bound ≤ depth) := returned depth deep
      simp only [Lynx.apply_eq, «sort_by_keys_puts_list_in_order:requires/3», Lynx.Term.true] at returned
      obtain ⟨xs, specs, rfl, rfl, some, accepted, steady⟩ := ListTerms.sortable_list returned
      refine ⟨bound + 3 * xs.length + 3, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      obtain ⟨ys, sorted, ordered, stable⟩ := ListTerms.sort_by_keys_list depth some accepted (steady depth (by omega)).1 (by omega)
      have order := ListTerms.fits_order (ListTerms.valueAt depth) specs
      have inside (y : Lynx.Term) (member : y ∈ ys) : y ∈ xs := (stable.perm order).mem_iff.mp member
      have tested := ListTerms.in_order_keys (depth + 1) some accepted (xs := ys)
        fun y member => (steady (depth + 1) (by omega)).1 y (inside y member)
      rw [(ListTerms.chain_fits _ _ _).mpr (ListTerms.Steady.ordered steady (by omega) (by omega) inside ordered)] at tested
      simp [«sort_by_keys_puts_list_in_order:ensures/3», sorted, tested]
      """
    )

    law(sort_by_keys_keeps_order_of_equal_elements(list, keys, element, values),
      requires: sortable?([element | list], keys, values),
      ensures: equal_by_keys(Lists.sort_by_keys(list, keys), element, keys) === equal_by_keys(list, element, keys),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned (depth : Nat) (deep : bound ≤ depth) := returned depth deep
      simp only [Lynx.apply_eq, «sort_by_keys_keeps_order_of_equal_elements:requires/4», Lynx.Term.true] at returned
      obtain ⟨all, specs, same, rfl, some, accepted, steady⟩ := ListTerms.sortable_list returned
      obtain ⟨xs, rfl, rfl⟩ : ∃ xs, list = .list xs ∧ all = element :: xs := by
        cases all <;> simp at same
        exact ⟨_, same.2, by rw [same.1]⟩
      refine ⟨bound + 3 * xs.length + 3, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      obtain ⟨ys, sorted, ordered, stable⟩ := ListTerms.sort_by_keys_list depth some accepted
        (fun x member => (steady depth (by omega)).1 x (.tail _ member)) (by omega)
      have order := ListTerms.fits_order (ListTerms.valueAt depth) specs
      have agree (x : Lynx.Term) (member : x ∈ xs) : ListTerms.tied (ListTerms.fits (ListTerms.valueAt (depth + 1)) specs) element x =
          ListTerms.tied (ListTerms.fits (ListTerms.valueAt depth) specs) element x := by
        simp only [ListTerms.tied, ListTerms.Steady.fits steady (one := depth + 1) (two := depth) (by omega) (by omega)
          (.head _) (List.mem_cons_of_mem _ member), ListTerms.Steady.fits steady (one := depth + 1) (two := depth)
          (by omega) (by omega) (List.mem_cons_of_mem _ member) (.head _)]
      have inside (y : Lynx.Term) (member : y ∈ ys) : y ∈ xs := (stable.perm order).mem_iff.mp member
      have answers := (steady (depth + 1) (by omega)).1
      have first := ListTerms.equal_keys (depth + 1) some accepted answers
      have second := ListTerms.equal_keys (depth + 1) (xs := ys) some accepted fun x member =>
        answers x ((List.mem_cons.mp member).elim (fun same => same ▸ .head _) fun member => .tail _ (inside x member))
      rw [List.filter_congr agree] at first
      rw [List.filter_congr fun x member => agree x (inside x member), stable element] at second
      simp [«sort_by_keys_keeps_order_of_equal_elements:ensures/4», sorted, first, second]
      """
    )

    law(sort_by_keys_keeps_each_element(list, keys, values, element),
      requires: sortable?(list, keys, values),
      ensures: count(Lists.sort_by_keys(list, keys), element) === count(list, element),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned (depth : Nat) (deep : bound ≤ depth) := returned depth deep
      simp only [Lynx.apply_eq, «sort_by_keys_keeps_each_element:requires/4», Lynx.Term.true] at returned
      obtain ⟨xs, specs, rfl, rfl, some, accepted, steady⟩ := ListTerms.sortable_list returned
      refine ⟨bound + 3 * xs.length + 3, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      obtain ⟨ys, sorted, ordered, stable⟩ := ListTerms.sort_by_keys_list depth some accepted (steady depth (by omega)).1 (by omega)
      have order := ListTerms.fits_order (ListTerms.valueAt depth) specs
      simp [«sort_by_keys_keeps_each_element:ensures/4», sorted, ListTerms.count_element, (stable.perm order).countP_eq]
      """
    )

    law(sort_by_keys_keeps_list_in_order(list, keys, values),
      requires: sortable?(list, keys, values),
      ensures: Lists.sort_by_keys(list, keys) === list === in_order?(list, keys),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned (depth : Nat) (deep : bound ≤ depth) := returned depth deep
      simp only [Lynx.apply_eq, «sort_by_keys_keeps_list_in_order:requires/3», Lynx.Term.true] at returned
      obtain ⟨xs, specs, rfl, rfl, some, accepted, steady⟩ := ListTerms.sortable_list returned
      refine ⟨bound + 3 * xs.length + 3, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le deep)
      obtain ⟨ys, sorted, ordered, stable⟩ := ListTerms.sort_by_keys_list depth some accepted (steady depth (by omega)).1 (by omega)
      have order := ListTerms.fits_order (ListTerms.valueAt depth) specs
      have tested := ListTerms.in_order_keys (depth + 1) some accepted (steady (depth + 1) (by omega)).1
      have elements := ListTerms.canonical_elements canonical_list
      have equal : ListTerms.Same (.list ys) (.list xs) ↔
          ListTerms.chain (ListTerms.fits (ListTerms.valueAt (depth + 1)) specs) xs = true := by
        rw [ListTerms.chain_fits]
        constructor
        · intro same
          have same := ListTerms.same_canonical (fun y member => elements y ((stable.perm order).mem_iff.mp member)) elements
            (ListTerms.same_list.mp same)
          exact ListTerms.Steady.ordered steady (by omega) (by omega) (fun _ => id) (same ▸ ordered)
        · intro kept
          rw [stable.unique order ordered (ListTerms.Steady.ordered steady (by omega) (by omega) (fun _ => id) kept)]
          simp
      cases ordered : ListTerms.chain (ListTerms.fits (ListTerms.valueAt (depth + 1)) specs) xs <;> rw [ordered] at tested equal <;>
        simp [«sort_by_keys_keeps_list_in_order:ensures/3», sorted, tested, ListTerms.exact, equal]
      """
    )
  end
end
