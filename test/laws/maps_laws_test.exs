defmodule Shoddy.MapsLawsTest do
  # The file laws_test.exs tells how a law operates, and why this module is not
  # async.
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Shoddy.Maps

  def plain?(map), do: is_non_struct_map(map)

  # A struct accepts only its fields.
  def writable?(map, key) do
    is_map(map) and key !== :__struct__ and (plain?(map) or is_map_key(map, key))
  end

  def puts_one_entry?(old, new, key, value, other) do
    Map.fetch(new, key) === {:ok, value} and
      (other === key or Map.fetch(new, other) === Map.fetch(old, other))
  end

  def second_call_reads?(map, key, fun, other_fun) do
    {value, new} = Maps.get_or_put_lazy(map, key, fun)
    Maps.get_or_put_lazy(new, key, other_fun) === {value, new}
  end

  # Applies the result of diff/2 to the old map.
  def patch(old, %{added: added, removed: removed, changed: changed}) do
    old
    |> Map.drop(Map.keys(removed))
    |> Map.merge(added)
    |> Map.merge(Map.new(changed, fn {key, {_old, new}} -> {key, new} end))
  end

  # Some functions raise for some arguments, for example if a function argument
  # raises. The laws about these functions apply only if the call returns.
  @tag timeout: 300_000
  laws "Maps" do
    prelude("maps/prelude")
    postlude("maps/postlude")

    cutoff_impls(Enumerable, except: [Map, List])
    cutoff_impls(String.Chars, except: [BitString])
    cutoff(Range)
    cutoff(IO)
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&Enum.sort/1)
    cutoff(&Kernel.inspect/2)
    cutoff(&ArgumentError.exception/1)
    cutoff(&Protocol.UndefinedError.exception/1)
    cutoff(&Shoddy.Lists.duplicates/1)

    law(put_present_changes_one_entry(map, key, value, other),
      requires: writable?(map, key) and value !== nil,
      ensures: puts_one_entry?(map, Maps.put_present(map, key, value), key, value, other),
      proof: ~LEAN"""
      simp only [«put_present_changes_one_entry:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨es, rfl, writable⟩ := of_writable requires.1
      have some : absent value = Bool.false := Bool.eq_false_iff.mpr fun none => of_name requires.2 ((absent_iff _).mp none)
      refine ⟨0, fun depth _ => ?_⟩
      simp only [Lynx.apply, «put_present_changes_one_entry:ensures/4», «puts_one_entry?/5», put_present_eq writable, some]
      by_cases same : other ≐ key <;> simp [Erlang.erlang.«=:=/2», find_eq, fetched, same]
      """
    )

    law(put_present_ignores_nil(map, key),
      requires: writable?(map, key),
      ensures: Maps.put_present(map, key, nil) === map,
      proof: ~LEAN"""
      obtain ⟨es, rfl, writable⟩ := of_writable requires
      exact ⟨0, fun depth _ => by simp [Lynx.apply, «put_present_ignores_nil:ensures/2», put_present_eq writable, absent]⟩
      """
    )

    law(put_if_also_ignores_false(map, key, value),
      requires: writable?(map, key),
      ensures:
        Maps.put_if(map, key, value) ===
          if(value === false, do: map, else: Maps.put_present(map, key, value)),
      proof: ~LEAN"""
      obtain ⟨es, rfl, writable⟩ := of_writable requires
      refine ⟨0, fun depth _ => ?_⟩
      by_cases same : value = .atom "false"
      · subst same
        simp [Lynx.apply, «put_if_also_ignores_false:ensures/3», put_if_false writable]
      · have unequal : Erlang.erlang.«=:=/2» value (.atom "false") = .ok (.atom "false") := by simp [Erlang.erlang.«=:=/2», same]
        simp [Lynx.apply, «put_if_also_ignores_false:ensures/3», put_if_eq writable _ _ same, put_present_eq writable, unequal]
      """
    )

    law(get_present_never_returns_nil(map, key, default),
      requires: is_map(map) and default !== nil,
      ensures: Maps.get_present(map, key, default) !== nil,
      proof: ~LEAN"""
      simp only [«get_present_never_returns_nil:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨es, rfl⟩ := of_is_map requires.1
      have other := of_name requires.2
      cases found : Lynx.Term.mapLookup es key with
      | none =>
        simp [«get_present_never_returns_nil:ensures/3», Elixir.Shoddy.Maps.«get_present/3», Lynx.Term.getMapKeys_single, found,
          Erlang.erlang.«=/=/2», other]
      | some value =>
        by_cases nil : value = .atom "nil" <;>
          simp [«get_present_never_returns_nil:ensures/3», Elixir.Shoddy.Maps.«get_present/3», Lynx.Term.getMapKeys_single, found,
            Erlang.erlang.«=/=/2», Erlang.erlang.«/=/2», other, nil]
      """
    )

    law(get_path_present_reads_put_path(map, path, value, default),
      requires: is_map(Maps.put_path(map, path, value)) and value !== nil,
      ensures: Maps.get_path_present(Maps.put_path(map, path, value), path, default) === value,
      proof: ~LEAN"""
      simp only [Lynx.apply] at requires
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [«get_path_present_reads_put_path:requires/4», Lynx.Term.true, Lynx.Except.bind_eq_ok, Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨out, made, -, some⟩ := returned
      obtain ⟨es, key, rest, rfl, rfl, put⟩ := of_put_path made
      obtain ⟨new, rfl, got, -⟩ := get_put_path rest (of_name some) put default
      simp only [Lynx.apply, «get_path_present_reads_put_path:ensures/4», made, Lynx.Except.ok_bind,
        Elixir.Shoddy.Maps.«get_path_present/3», got]
      simp
      """
    )

    law(put_path_keeps_other_entries(map, first, rest, value, other),
      requires: is_map(Maps.put_path(map, [first | rest], value)) and other !== first,
      ensures: Map.fetch(Maps.put_path(map, [first | rest], value), other) === Map.fetch(map, other),
      proof: ~LEAN"""
      simp only [Lynx.apply] at requires
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [«put_path_keeps_other_entries:requires/5», Lynx.Term.true, Lynx.Except.bind_eq_ok, Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨out, made, -, apart⟩ := returned
      obtain ⟨es, key, tail, rfl, same, put⟩ := of_put_path made
      cases same
      obtain ⟨new, rfl⟩ := put_path_other rest put
      have apart : ¬ (other ≐ first) := by simpa [Erlang.erlang.«=/=/2»] using apart
      simp only [Lynx.apply, «put_path_keeps_other_entries:ensures/5», made, Lynx.Except.ok_bind, find_eq, Lynx.Term.mapLookup_mapPut, apart]
      simp
      """
    )

    law(map_values_keeps_keys(map, fun, key),
      requires: is_map(Maps.map_values(map, fun)),
      ensures: is_map_key(Maps.map_values(map, fun), key) === is_map_key(map, key),
      proof: ~LEAN"""
      simp only [Lynx.apply] at requires
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [«map_values_keeps_keys:requires/3», Lynx.Except.bind_eq_ok] at returned
      obtain ⟨out, made, -⟩ := returned
      obtain ⟨es, rfl, plain, built⟩ := of_map_values made
      obtain ⟨values, rfl, same⟩ := map_values_ok plain built
      simp only [Lynx.apply, «map_values_keeps_keys:ensures/3», made, Lynx.Except.ok_bind, Erlang.erlang.«is_map_key/2», same]
      simp
      """
    )

    law(compact_removes_only_nil(map, key),
      requires: plain?(map),
      ensures:
        Map.fetch(Maps.compact(map), key) !== {:ok, nil} and
          Map.get(Maps.compact(map), key) === Map.get(map, key),
      proof: ~LEAN"""
      obtain ⟨es, rfl, plain⟩ := of_plain requires
      obtain ⟨out, compacted, lookup⟩ := compact_plain plain
      refine ⟨(Lynx.Term.mapEntries es).length + 1, fun depth deep => ?_⟩
      have value := lookup key
      have done := compacted depth (by omega)
      cases found : Lynx.Term.mapLookup es key with
      | none =>
        simp [Lynx.apply, «compact_removes_only_nil:ensures/2», Elixir.Map.«get/2», get_or, done, find_eq, value,
          found, fetched, error_not_ok]
      | some v =>
        by_cases nil : v = .atom "nil"
        · simp [Lynx.apply, «compact_removes_only_nil:ensures/2», Elixir.Map.«get/2», get_or, done, find_eq, value,
            found, fetched, error_not_ok, nil, absent]
        · simp [Lynx.apply, «compact_removes_only_nil:ensures/2», Elixir.Map.«get/2», get_or, done, find_eq, value,
            found, fetched, ok_not_nil nil, nil, absent]
      """
    )

    law(increments_add_up(map, key, a, b),
      requires:
        plain?(map) and key !== :__struct__ and is_integer(Map.get(map, key, 0)) and is_integer(a) and
          is_integer(b),
      ensures: Maps.increment(Maps.increment(map, key, a), key, b) === Maps.increment(map, key, a + b),
      proof: ~LEAN"""
      simp only [«increments_add_up:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at requires
      obtain ⟨⟨⟨⟨is_plain, name⟩, value, got, whole⟩, whole_a⟩, whole_b⟩ := requires
      obtain ⟨es, rfl, plain⟩ := of_plain is_plain
      obtain ⟨n, rfl⟩ := of_is_integer whole
      obtain ⟨a, rfl⟩ := of_is_integer whole_a
      obtain ⟨b, rfl⟩ := of_is_integer whole_b
      have name := of_name name
      have other : ¬ (struct ≐ key) := fun same => name ((Lynx.Term.compareExact_eq_atom _ _).mp (Lynx.Term.compareExact_eq_symm same))
      rw [get_or, Except.ok.injEq] at got
      refine ⟨0, fun depth _ => ?_⟩
      obtain ⟨one, first, lookup⟩ := increment_plain plain name (by' := a) got depth
      have still : Plain one := plain.of_same (by simp [lookup, other])
      have there : (Lynx.Term.mapLookup one key).getD (.integer 0) = .integer (n + a) := by simp [lookup]
      obtain ⟨two, second, relookup⟩ := increment_plain still name (by' := b) there depth
      obtain ⟨sum, direct, summed⟩ := increment_plain plain name (by' := a + b) got depth
      have equal := equal_maps (a := two) (b := sum) fun q => rel_of_eq (by
        rw [relookup, summed, lookup, Int.add_assoc]
        split <;> rfl)
      simp [Lynx.apply, «increments_add_up:ensures/4», first, second, direct, equal]
      """
    )

    law(get_and_increment_returns_sum(map, key, by),
      requires: plain?(map) and key !== :__struct__ and is_integer(Map.get(map, key, 0)) and is_integer(by),
      ensures: Maps.get_and_increment(map, key, by) === {Map.get(map, key, 0) + by, Maps.increment(map, key, by)},
      proof: ~LEAN"""
      simp only [«get_and_increment_returns_sum:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at requires
      obtain ⟨⟨⟨is_plain, name⟩, value, got, whole⟩, whole_by⟩ := requires
      obtain ⟨es, rfl, plain⟩ := of_plain is_plain
      obtain ⟨n, rfl⟩ := of_is_integer whole
      obtain ⟨m, rfl⟩ := of_is_integer whole_by
      have value := got
      rw [get_or, Except.ok.injEq] at value
      refine ⟨0, fun depth _ => ?_⟩
      obtain ⟨out, first, lookup⟩ := increment_plain plain (of_name name) (by' := m) value depth
      have sum := lookup key
      rcases plain.cases with none | ⟨v, some, other, -⟩ <;>
        simp_all [Lynx.apply, «get_and_increment_returns_sum:ensures/3», Elixir.Shoddy.Maps.«get_and_increment/3»,
          Erlang.erlang.«is_map_key/2», Erlang.erlang.«map_get/2», Erlang.erlang.«not/1»]
      """
    )

    # The second call does not call its function.
    law(get_or_put_lazy_calls_one_time(map, key, fun, other_fun),
      requires: tuple_size(Maps.get_or_put_lazy(map, key, fun)) === 2 and is_function(other_fun, 0),
      ensures: second_call_reads?(map, key, fun, other_fun),
      proof: ~LEAN"""
      simp only [Lynx.apply] at requires
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [«get_or_put_lazy_calls_one_time:requires/4», Lynx.Term.true, Lynx.Except.bind_eq_ok, Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨out, made, _, -, -, nullary⟩ := returned
      obtain ⟨value, es, rfl, plain, found⟩ := of_get_or_put made
      simp only [Lynx.apply, «get_or_put_lazy_calls_one_time:ensures/4», «second_call_reads?/4», made, Lynx.Except.ok_bind,
        get_or_put_there plain found nullary]
      simp
      """
    )

    law(rename_key_moves_value(map, old, new),
      requires: plain?(map) and new !== :__struct__ and not is_map_key(map, new),
      ensures:
        Map.fetch(Maps.rename_key(map, old, new), new) === Map.fetch(map, old) and
          not is_map_key(Maps.rename_key(map, old, new), old),
      proof: ~LEAN"""
      simp only [«rename_key_moves_value:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨is_plain, name⟩, free⟩ := requires
      obtain ⟨es, rfl, plain⟩ := of_plain is_plain
      have free := of_free free
      obtain ⟨out, renamed, lookup⟩ := rename_plain plain (old := old) (of_name name) free
      have gone : Lynx.Term.mapLookup out old = none := by
        rw [lookup]
        by_cases same : old ≐ new
        · simp [same, Lynx.Term.mapLookup_congr same es, free]
        · simp [same]
      have moved := lookup new
      cases found : Lynx.Term.mapLookup es old <;>
        simp_all [«rename_key_moves_value:ensures/3», find_eq, Erlang.erlang.«is_map_key/2», Erlang.erlang.«not/1»]
      """
    )

    law(rename_key_has_inverse(map, old, new),
      requires: plain?(map) and old !== :__struct__ and new !== :__struct__ and not is_map_key(map, new),
      ensures: Maps.rename_key(Maps.rename_key(map, old, new), new, old) === map,
      proof: ~LEAN"""
      simp only [«rename_key_has_inverse:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨⟨is_plain, name_old⟩, name_new⟩, free⟩ := requires
      obtain ⟨es, rfl, plain⟩ := of_plain is_plain
      have name_old := of_name name_old
      have name_new := of_name name_new
      have free := of_free free
      have apart {key : Lynx.Term} (name : key ≠ struct) : ¬ (struct ≐ key) := fun same =>
        name ((Lynx.Term.compareExact_eq_atom _ _).mp (Lynx.Term.compareExact_eq_symm same))
      obtain ⟨out, renamed, lookup⟩ := rename_plain plain (old := old) name_new free
      have still : Plain out := plain.of_same (by simp [lookup, apart name_new, apart name_old])
      have gone : Lynx.Term.mapLookup out old = none := by
        rw [lookup]
        by_cases same : old ≐ new
        · simp [same, Lynx.Term.mapLookup_congr same es, free]
        · simp [same]
      obtain ⟨last, back, relookup⟩ := rename_plain still (old := new) name_old gone
      have equal := equal_maps (a := last) (b := es) fun q => rel_of_eq (by
        rw [relookup, lookup, lookup]
        by_cases hit : q ≐ old
        · simp [hit, Lynx.Term.mapLookup_congr hit es]
        · by_cases other : q ≐ new
          · simp [hit, other, Lynx.Term.mapLookup_congr other es, free]
          · simp [hit, other])
      simp [«rename_key_has_inverse:ensures/3», renamed, back, equal]
      """
    )

    law(diff_of_equal_maps_is_empty(map),
      requires: plain?(map),
      ensures: Maps.diff(map, map) === %{added: %{}, removed: %{}, changed: %{}},
      proof: ~LEAN"""
      obtain ⟨es, rfl, plain⟩ := of_plain requires
      obtain ⟨added, removed, changed, made, added_eq, removed_eq, changed_eq⟩ := diff_plain plain plain
      have none_added := eq_nil fun q => (added_eq q).trans (by cases found : Lynx.Term.mapLookup es q <;> simp)
      have none_removed := eq_nil fun q => (removed_eq q).trans (by cases found : Lynx.Term.mapLookup es q <;> simp)
      have none_changed := eq_nil fun q => (changed_eq q).trans (no_change q)
      subst none_added none_removed none_changed
      refine ⟨2, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      simp only [Lynx.apply, «diff_of_equal_maps_is_empty:ensures/1», made, Lynx.Except.ok_bind]
      rfl
      """
    )

    law(diff_gives_new_map(old, new),
      requires: plain?(old) and plain?(new),
      ensures: patch(old, Maps.diff(old, new)) === new,
      proof: ~LEAN"""
      simp only [«diff_gives_new_map:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨is_old, is_new⟩ := requires
      obtain ⟨before, rfl, plain_old⟩ := of_plain is_old
      obtain ⟨after, rfl, plain_new⟩ := of_plain is_new
      obtain ⟨added, removed, changed, made, added_eq, removed_eq, changed_eq⟩ := diff_plain plain_old plain_new
      refine ⟨(Lynx.Term.mapEntries changed).length + 2, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left _ _) deep)
      obtain ⟨out, patched, same⟩ := patch_plain removed_eq changed_eq added_eq (depth + 1) (by omega)
      simp [Lynx.apply, «diff_gives_new_map:ensures/2», made, patched, equal_maps same]
      """
    )

    law(invert_has_inverse(map),
      requires: map_size(Maps.invert(map)) >= 0 and not is_map_key(map, :__struct__),
      ensures: Maps.invert(Maps.invert(map)) === map,
      proof: ~LEAN"""
      simp only [Lynx.apply] at requires
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 2, fun depth deep => ?_⟩
      have returned := returned depth (by omega)
      simp only [«invert_has_inverse:requires/1», Lynx.Term.true, Lynx.Except.bind_eq_ok, Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 2 bound) deep)
      obtain ⟨out, made, _, -, -, free⟩ := returned
      obtain ⟨es, rfl, plain⟩ := of_invert made
      have free := of_free (by simpa only [Lynx.Except.bind_eq_ok] using free)
      have distinct := distinct_of_canonical canonical_map
      have result := made
      rw [invert_eq plain distinct] at result
      obtain ⟨rfl, none, length⟩ := new_map_ok result
      have size (l : List (Lynx.Term × Lynx.Term)) (apart : Distinct l) : (swapped l).length = l.length := by
        simp [swapped, length_entries apart]
      have once := (distinct_of_length (swapped es) [] (by simp [length, size es distinct])).1
      obtain ⟨twice, same⟩ := invert_twice once rfl
      have free_again : Lynx.Term.mapLookup (swapped (Lynx.Term.mapPutAll [] (swapped es))) struct = .none := by
        have rel := same struct
        rw [free] at rel
        cases found : Lynx.Term.mapLookup (swapped (Lynx.Term.mapPutAll [] (swapped es))) struct with
        | none => rfl
        | some => rw [found] at rel; contradiction
      have inverse := new_map_of twice free_again
      rw [size _ (distinct_putAll _)] at inverse
      have equal := equal_maps (b := es) fun q => by rw [lookup_putAll twice]; exact same q
      simp only [Lynx.apply, «invert_has_inverse:ensures/1», made, Lynx.Except.ok_bind, invert_eq (.of_none none) (distinct_putAll _),
        inverse, equal, Lynx.Term.true]
      """
    )

    law(text_fields_twice_changes_nothing(fields),
      ensures: Maps.text_fields(Maps.text_fields(fields)) === Maps.text_fields(fields),
      proof: ~LEAN"""
      have empty : Plain [] := .of_none rfl
      have twice (es : List (Lynx.Term × Lynx.Term)) (plain : Plain es) : ∃ out last, Plain out ∧
          (∀ depth, Elixir.Shoddy.Maps.«text_fields/1» (calls (depth + 2)) (.map es) = .ok (.map out)) ∧
          (∀ depth, Elixir.Shoddy.Maps.«text_fields/1» (calls (depth + 2)) (.map out) = .ok (.map last)) ∧
          Erlang.erlang.«=:=/2» (.map last) (.map out) = .ok (.atom "true") := by
        obtain ⟨out, once, still, lookup⟩ := text_fields_plain plain
        obtain ⟨last, again, -, relookup⟩ := text_fields_plain still
        refine ⟨out, last, still, once, again, equal_maps fun q => rel_of_eq ?_⟩
        rw [relookup, lookup]
        cases Lynx.Term.mapLookup es q with
        | none => rfl
        | some v =>
          cases text : is_text q <;> cases nil : absent (text_of v) <;> simp [text_entry, text, nil, text_of_twice]
      refine ⟨2, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      by_cases plain : ∃ es, fields = .map es ∧ Plain es
      · obtain ⟨es, rfl, plain⟩ := plain
        obtain ⟨out, last, -, once, again, equal⟩ := twice es plain
        simp [Lynx.apply, «text_fields_twice_changes_nothing:ensures/1», once, again, equal]
      · have none := fun d => text_fields_other (fun es same plain' => plain ⟨es, same, plain'⟩) d
        obtain ⟨out, once, -, lookup⟩ := text_fields_plain empty
        have nothing := eq_nil fun q => (lookup q).trans rfl
        subst nothing
        simp [Lynx.apply, «text_fields_twice_changes_nothing:ensures/1», none, once]
      """
    )

    law(text_fields_keeps_text(fields, key),
      requires: plain?(fields) and is_binary(key) and is_binary(Map.get(fields, key)),
      ensures: Map.fetch(Maps.text_fields(fields), key) === Map.fetch(fields, key),
      proof: ~LEAN"""
      simp only [«text_fields_keeps_text:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at requires
      obtain ⟨⟨is_plain, name⟩, value, got, text⟩ := requires
      obtain ⟨es, rfl, plain⟩ := of_plain is_plain
      obtain ⟨out, once, -, lookup⟩ := text_fields_plain plain
      have binary {v : Lynx.Term} (test : Erlang.erlang.«is_binary/1» v = .ok (.atom "true")) :
          ∃ bytes valid, v = .bitstring bytes 0 valid := by
        unfold Erlang.erlang.«is_binary/1» at test
        split at test
        · exact ⟨_, _, rfl⟩
        · simp at test
      obtain ⟨bytes, valid, rfl⟩ := binary name
      obtain ⟨bytes', valid', rfl⟩ := binary text
      simp only [Elixir.Map.«get/2», get_or, Except.ok.injEq] at got
      have same := lookup (.bitstring bytes 0 valid)
      cases found : Lynx.Term.mapLookup es (.bitstring bytes 0 valid) with
      | none => simp [found] at got
      | some v =>
        simp only [found, Option.getD_some] at got
        subst got
        refine ⟨2, fun depth deep => ?_⟩
        obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
        simp [Lynx.apply, «text_fields_keeps_text:ensures/2», once, find_eq, same, found, text_entry, is_text, text_of, absent]
      """
    )
  end
end
