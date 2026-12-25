defmodule Shoddy.KeywordsLawsTest do
  # The file laws_test.exs tells how a law operates, and why this module is not
  # async.
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Shoddy.Keywords

  # The list has one entry for the key, and that entry has the value. Each other
  # entry of the initial list stays in its order.
  def replaced?(result, keywords, key, value) do
    Keyword.get_values(result, key) === [value] and
      Keyword.delete(result, key) === Keyword.delete(keywords, key)
  end

  def no_nil?([]), do: true
  def no_nil?([{_key, value} | rest]), do: value !== nil and no_nil?(rest)

  laws "Keywords" do
    postlude("keywords/postlude")

    law(put_if_replaces_each_entry_or_changes_nothing(keywords, key, value),
      requires: Keyword.keyword?(keywords) and is_atom(key),
      ensures:
        if(value,
          do: replaced?(Keywords.put_if(keywords, key, value), keywords, key, value),
          else: Keywords.put_if(keywords, key, value) === keywords
        ),
      proof: ~LEAN"""
      simp only [«put_if_replaces_each_entry_or_changes_nothing:requires/3», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨entries, rfl⟩ := of_keyword requires.1
      obtain ⟨name, rfl⟩ := of_atom requires.2
      simp only [«put_if_replaces_each_entry_or_changes_nothing:ensures/3», Elixir.Shoddy.Keywords.«put_if/3»,
        put_kw, is_list_kw]
      by_cases empty : value = .atom "nil" <;> by_cases no : value = .atom "false" <;> simp [empty, no, replaced_kw]
      """
    )

    law(put_present_replaces_each_entry_or_changes_nothing(keywords, key, value),
      requires: Keyword.keyword?(keywords) and is_atom(key),
      ensures:
        if(value === nil,
          do: Keywords.put_present(keywords, key, value) === keywords,
          else: replaced?(Keywords.put_present(keywords, key, value), keywords, key, value)
        ),
      proof: ~LEAN"""
      simp only [«put_present_replaces_each_entry_or_changes_nothing:requires/3», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨entries, rfl⟩ := of_keyword requires.1
      obtain ⟨name, rfl⟩ := of_atom requires.2
      simp only [«put_present_replaces_each_entry_or_changes_nothing:ensures/3»,
        Elixir.Shoddy.Keywords.«put_present/3», put_kw, is_list_kw]
      by_cases empty : value = .atom "nil" <;>
        simp [Erlang.erlang.«=:=/2», Erlang.erlang.«==/2», empty, replaced_kw]
      """
    )

    law(put_if_equals_put_present_unless_false(keywords, key, value),
      requires: Keyword.keyword?(keywords) and is_atom(key) and value !== false,
      ensures: Keywords.put_if(keywords, key, value) === Keywords.put_present(keywords, key, value),
      proof: ~LEAN"""
      simp only [«put_if_equals_put_present_unless_false:requires/3», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨entries, rfl⟩ := of_keyword requires.1.1
      obtain ⟨name, rfl⟩ := of_atom requires.1.2
      have no : value ≠ .atom "false" := by simpa [Erlang.erlang.«=/=/2»] using requires.2
      simp only [«put_if_equals_put_present_unless_false:ensures/3», Elixir.Shoddy.Keywords.«put_if/3»,
        Elixir.Shoddy.Keywords.«put_present/3», put_kw, is_list_kw]
      by_cases empty : value = .atom "nil" <;> simp [Erlang.erlang.«==/2», empty, no]
      """
    )

    law(get_present_reads_what_put_present_puts(keywords, key, value, default),
      requires: Keyword.keyword?(keywords) and is_atom(key) and value !== nil,
      ensures: Keywords.get_present(Keywords.put_present(keywords, key, value), key, default) === value,
      proof: ~LEAN"""
      simp only [«get_present_reads_what_put_present_puts:requires/4», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨entries, rfl⟩ := of_keyword requires.1.1
      obtain ⟨name, rfl⟩ := of_atom requires.1.2
      have some : value ≠ .atom "nil" := by simpa [Erlang.erlang.«=/=/2»] using requires.2
      simp only [«get_present_reads_what_put_present_puts:ensures/4», Elixir.Shoddy.Keywords.«get_present/3»,
        Elixir.Shoddy.Keywords.«put_present/3», put_kw, is_list_kw]
      simp [Erlang.erlang.«==/2», some, get_kw]
      """
    )

    law(get_present_returns_nil_only_for_a_nil_default(keywords, key, default),
      requires: Keyword.keyword?(keywords) and is_atom(key),
      ensures: Keywords.get_present(keywords, key, default) !== nil or default === nil,
      proof: ~LEAN"""
      simp only [«get_present_returns_nil_only_for_a_nil_default:requires/3», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨entries, rfl⟩ := of_keyword requires.1
      obtain ⟨name, rfl⟩ := of_atom requires.2
      obtain ⟨found, got⟩ : ∃ found, Elixir.Keyword.«get/2» (kw entries) (.atom name) = .ok found :=
        ⟨_, get_kw _ _⟩
      simp only [«get_present_returns_nil_only_for_a_nil_default:ensures/3»,
        Elixir.Shoddy.Keywords.«get_present/3», got, is_list_kw]
      by_cases empty : found = .atom "nil" <;> by_cases none : default = .atom "nil" <;>
        simp [Erlang.erlang.«=/=/2», Erlang.erlang.«=:=/2», empty, none]
      """
    )

    law(compact_removes_each_nil(keywords),
      requires: Keyword.keyword?(keywords),
      ensures: no_nil?(Keywords.compact(keywords)),
      proof: ~LEAN"""
      obtain ⟨entries, rfl⟩ := of_keyword requires
      refine ⟨0, fun depth _ => ?_⟩
      simp only [Lynx.apply, «compact_removes_each_nil:ensures/1», compact_kw, Lynx.Except.ok_bind]
      exact (no_nil_kw _).mpr (by simp [present])
      """
    )

    law(compact_changes_nothing_without_nil(keywords),
      requires: Keyword.keyword?(keywords) and no_nil?(keywords),
      ensures: Keywords.compact(keywords) === keywords,
      proof: ~LEAN"""
      simp only [«compact_changes_nothing_without_nil:requires/1», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨entries, rfl⟩ := of_keyword requires.1
      refine ⟨0, fun depth _ => ?_⟩
      simp [«compact_changes_nothing_without_nil:ensures/1», compact_kw, (no_nil_kw _).mp requires.2]
      """
    )

    # Thus compact/1 examines each entry alone, and it keeps the order.
    law(compact_distributes_over_append(left, right),
      requires: Keyword.keyword?(left) and Keyword.keyword?(right),
      ensures: Keywords.compact(left ++ right) === Keywords.compact(left) ++ Keywords.compact(right),
      proof: ~LEAN"""
      simp only [«compact_distributes_over_append:requires/2», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨first, rfl⟩ := of_keyword requires.1
      obtain ⟨second, rfl⟩ := of_keyword requires.2
      refine ⟨0, fun depth _ => ?_⟩
      have joined (a b : List (String × Lynx.Term)) :
          Erlang.erlang.«++/2» (kw a) (kw b) = .ok (kw (a ++ b)) := by simp [kw]
      simp [Lynx.apply, «compact_distributes_over_append:ensures/2», joined, compact_kw, present]
      """
    )
  end
end
