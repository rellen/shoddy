defmodule Shoddy.MapSetsLawsTest do
  # The file laws_test.exs tells how a law operates, and why this module is not
  # async.
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Shoddy.MapSets

  def proper_list?([]), do: true
  def proper_list?([_head | tail]), do: proper_list?(tail)
  def proper_list?(_other), do: false

  def raises_function_clause?(map_set, element, member) do
    MapSets.put_or_delete(map_set, element, member)
    false
  catch
    :error, :function_clause -> true
  end

  # Each map set is the result of MapSet.new/1 for some list. Thus a law for
  # each list is a law for each map set.
  laws "MapSets" do
    postlude("map_sets/postlude")

    # Each enumerable in these laws is a list. Lynx does not translate the code
    # for the other enumerables.
    cutoff(Enumerable)
    cutoff(Range)
    cutoff(&Enum.reduce_range/5)

    law(toggle_changes_one_membership(members, element, other),
      requires: proper_list?(members),
      ensures:
        MapSet.member?(MapSets.toggle(MapSet.new(members), element), other) ===
          (MapSet.member?(MapSet.new(members), other) !== (other === element)),
      proof: ~LEAN"""
      obtain ⟨members, rfl⟩ := of_proper_list requires
      refine ⟨0, fun depth _ => ?_⟩
      simp only [Lynx.apply, «toggle_changes_one_membership:ensures/3», new_list, toggle_set, member_set,
        has_flip, Lynx.Except.ok_bind]
      cases has (ofList members) other <;> cases equal : same other element <;>
        simp_all [Erlang.erlang.«=:=/2», Erlang.erlang.«=/=/2»]
      """
    )

    law(toggle_twice_restores(members, element),
      requires: proper_list?(members),
      ensures:
        MapSets.toggle(MapSets.toggle(MapSet.new(members), element), element) ===
          MapSet.new(members),
      proof: ~LEAN"""
      obtain ⟨members, rfl⟩ := of_proper_list requires
      refine ⟨0, fun depth _ => ?_⟩
      simp only [Lynx.apply, «toggle_twice_restores:ensures/2», new_list, toggle_set, Lynx.Except.ok_bind]
      have plain := (ofList_spec members).1
      exact set_equal (plain_flip (plain_flip plain _) _) plain fun other => by simp [has_flip]
      """
    )

    law(put_or_delete_decides_one_membership(members, element, member, other),
      requires: proper_list?(members) and is_boolean(member),
      ensures:
        MapSet.member?(MapSets.put_or_delete(MapSet.new(members), element, member), other) ===
          if(other === element, do: member, else: MapSet.member?(MapSet.new(members), other)),
      proof: ~LEAN"""
      simp only [«put_or_delete_decides_one_membership:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨list, flag⟩ := requires
      obtain ⟨members, rfl⟩ := of_proper_list list
      obtain ⟨member, rfl⟩ := of_boolean flag
      refine ⟨0, fun depth _ => ?_⟩
      simp only [Lynx.apply, «put_or_delete_decides_one_membership:ensures/4», new_list, put_or_delete_set,
        member_set, Lynx.Except.ok_bind]
      cases equal : same other element <;> cases member <;> cases found : has (ofList members) other <;>
        simp_all [Erlang.erlang.«=:=/2», has_put, has_drop]
      """
    )

    law(put_or_delete_idempotent(members, element, member),
      requires: proper_list?(members) and is_boolean(member),
      ensures:
        MapSets.put_or_delete(
          MapSets.put_or_delete(MapSet.new(members), element, member),
          element,
          member
        ) === MapSets.put_or_delete(MapSet.new(members), element, member),
      proof: ~LEAN"""
      simp only [«put_or_delete_idempotent:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨list, flag⟩ := requires
      obtain ⟨members, rfl⟩ := of_proper_list list
      obtain ⟨member, rfl⟩ := of_boolean flag
      refine ⟨0, fun depth _ => ?_⟩
      simp only [Lynx.apply, «put_or_delete_idempotent:ensures/3», new_list, put_or_delete_set, Lynx.Except.ok_bind]
      have plain := (ofList_spec members).1
      cases member
      · exact set_equal (plain_drop (plain_drop plain _) _) (plain_drop plain _) fun other => by simp [has_drop]
      · exact set_equal (plain_put (plain_put plain _) _) (plain_put plain _) fun other => by simp [has_put]
      """
    )

    law(put_or_delete_raises_for_other_values(members, element, member),
      requires: proper_list?(members) and not is_boolean(member),
      ensures: raises_function_clause?(MapSet.new(members), element, member),
      proof: ~LEAN"""
      simp only [«put_or_delete_raises_for_other_values:requires/3», Lynx.Term.true, Lynx.Except.bind_eq_ok,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨list, _, flag, other⟩ := requires
      obtain ⟨members, rfl⟩ := of_proper_list list
      refine ⟨0, fun depth _ => ?_⟩
      have on : member ≠ .atom "true" := by
        rintro rfl
        simp only [Erlang.erlang.«is_boolean/1», Except.ok.injEq] at flag
        subst flag
        simp [Erlang.erlang.«not/1»] at other
      have off : member ≠ .atom "false" := by
        rintro rfl
        simp only [Erlang.erlang.«is_boolean/1», Except.ok.injEq] at flag
        subst flag
        simp [Erlang.erlang.«not/1»] at other
      simp [«put_or_delete_raises_for_other_values:ensures/3», «raises_function_clause?/3», new_list,
        Elixir.Shoddy.MapSets.«put_or_delete/3», Lynx.Exception.classTerm, Lynx.Exception.reason]
      """
    )

    # Thus toggle_all/2 returns the symmetric difference of the two sets.
    law(toggle_all_changes_each_listed_membership(members, elements, other),
      requires: proper_list?(members) and proper_list?(elements),
      ensures:
        MapSet.member?(MapSets.toggle_all(MapSet.new(members), elements), other) ===
          (MapSet.member?(MapSet.new(members), other) !== MapSet.member?(MapSet.new(elements), other)),
      proof: ~LEAN"""
      simp only [«toggle_all_changes_each_listed_membership:requires/3», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨members, rfl⟩ := of_proper_list requires.1
      obtain ⟨elements, rfl⟩ := of_proper_list requires.2
      refine ⟨0, fun depth _ => ?_⟩
      simp only [Lynx.apply, «toggle_all_changes_each_listed_membership:ensures/3», new_list, toggle_all_set,
        member_set, has_toggled, (ofList_spec elements).2, Lynx.Except.ok_bind]
      cases has (ofList members) other <;> cases listed elements other <;>
        simp [Erlang.erlang.«=:=/2», Erlang.erlang.«=/=/2»]
      """
    )

    law(toggle_all_twice_restores(members, elements),
      requires: proper_list?(members) and proper_list?(elements),
      ensures:
        MapSets.toggle_all(MapSets.toggle_all(MapSet.new(members), elements), elements) ===
          MapSet.new(members),
      proof: ~LEAN"""
      simp only [«toggle_all_twice_restores:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨members, rfl⟩ := of_proper_list requires.1
      obtain ⟨elements, rfl⟩ := of_proper_list requires.2
      refine ⟨0, fun depth _ => ?_⟩
      simp only [Lynx.apply, «toggle_all_twice_restores:ensures/2», new_list, toggle_all_set, Lynx.Except.ok_bind]
      have plain := (ofList_spec members).1
      exact set_equal (plain_flipAll _ (plain_flipAll _ plain)) plain fun element => by simp [has_toggled]
      """
    )

    law(toggle_all_ignores_order_and_repetition(members, elements, others),
      requires:
        proper_list?(members) and proper_list?(elements) and proper_list?(others) and
          MapSet.new(elements) === MapSet.new(others),
      ensures:
        MapSets.toggle_all(MapSet.new(members), elements) ===
          MapSets.toggle_all(MapSet.new(members), others),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned := returned bound (Nat.le_refl _)
      simp only [Lynx.apply, «toggle_all_ignores_order_and_repetition:requires/3», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨⟨⟨list, second⟩, third⟩, equal⟩ := returned
      obtain ⟨members, rfl⟩ := of_proper_list list
      obtain ⟨elements, rfl⟩ := of_proper_list second
      obtain ⟨others, rfl⟩ := of_proper_list third
      simp only [new_list, Lynx.Except.ok_bind] at equal
      refine ⟨0, fun depth _ => ?_⟩
      simp only [Lynx.apply, «toggle_all_ignores_order_and_repetition:ensures/3», new_list, toggle_all_set,
        Lynx.Except.ok_bind]
      have plain := (ofList_spec members).1
      exact set_equal (plain_flipAll _ plain) (plain_flipAll _ plain) fun element => by
        rw [has_toggled, has_toggled, ← (ofList_spec elements).2, ← (ofList_spec others).2,
          members_of_equal equal]
      """
    )
  end
end
