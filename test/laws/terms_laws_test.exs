defmodule Shoddy.TermsLawsTest do
  # The file laws_test.exs tells how a law operates, and why this module is not
  # async.
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Shoddy.Terms

  # The form of a term is all that shape/2 can show of the term. The function
  # inspect/1 reaches too much code for a proof. Thus form/2 raises if shape/2
  # shows an atom or the name of a module, and the law does not include such a
  # term.
  def form(term, _depth) when is_binary(term), do: :binary
  def form(term, _depth) when is_bitstring(term), do: :bitstring
  def form(term, _depth) when is_integer(term), do: :integer
  def form(term, _depth) when is_float(term), do: :float
  def form(term, _depth) when is_pid(term), do: :pid
  def form(term, _depth) when is_reference(term), do: :reference
  def form(term, _depth) when is_port(term), do: :port
  def form(term, _depth) when is_function(term), do: :function
  def form([], _depth), do: :empty_list

  def form(term, _depth) when is_list(term) do
    false = exceptions?(term)
    :list
  end

  def form(term, _depth) when is_map(term) do
    false = named?(term)
    {:map, map_size(term)}
  end

  def form(term, 0) when is_tuple(term), do: {:tuple, tuple_size(term)}
  def form(term, depth) when is_tuple(term), do: forms(Tuple.to_list(term), depth - 1)

  def forms([], _depth), do: []
  def forms([term | rest], depth), do: [form(term, depth) | forms(rest, depth)]

  def exceptions?([]), do: true
  def exceptions?([%{__exception__: true} | rest]), do: exceptions?(rest)
  def exceptions?(_list), do: false

  def named?(%{__exception__: true}), do: true
  def named?(%{__struct__: module}) when is_atom(module), do: true
  def named?(_map), do: false

  def has_form?(term, depth) do
    form(term, depth)
    true
  end

  def same_form?(a, b, depth), do: form(a, depth) === form(b, depth)

  def same_shape?(a, b, depth) do
    Terms.shape(a, depth: depth) === Terms.shape(b, depth: depth)
  end

  @tag timeout: 300_000
  laws "Terms.shape/2" do
    prelude("terms/prelude")
    postlude("terms/postlude")
    termination_suffix(&__MODULE__.form/2, ~LEAN"partial_fixpoint", recur: true)
    cutoff(&Kernel.inspect/1)
    cutoff(&Kernel.inspect/2)
    cutoff_impls(Enumerable, except: [List])
    cutoff_impls(String.Chars, except: [Integer, BitString])
    cutoff(&Shoddy.Option.invalid!/3)
    cutoff(&Enum.take/2)
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&Enum.predicate_range/5)
    cutoff(&ArgumentError.exception/1)
    cutoff(&KeyError.exception/1)
    cutoff(&Protocol.UndefinedError.exception/1)

    # Two terms with the same form have the same shape. Thus the shape shows no
    # value from a term. Two terms with different forms have different shapes.
    law(shape_shows_only_the_form(a, b, depth),
      requires: is_integer(depth) and depth >= 0 and has_form?(a, depth) and has_form?(b, depth),
      ensures: same_shape?(a, b, depth) === same_form?(a, b, depth),
      proof: ~LEAN"""
      simp only [«shape_shows_only_the_form:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨⟨number, positive⟩, has_a⟩, has_b⟩ := requires
      cases depth <;> simp at number positive
      obtain ⟨levels, rfl⟩ := Int.eq_ofNat_of_zero_le positive
      obtain ⟨form_a, formed_a, shown_a⟩ := Shapes.has_form has_a
      obtain ⟨form_b, formed_b, shown_b⟩ := Shapes.has_form has_b
      obtain ⟨equal, texts, terms⟩ := Shapes.same_text_same_form form_a form_b
      refine ⟨2 * levels, fun depth deep => ?_⟩
      simp only [Lynx.apply, «shape_shows_only_the_form:ensures/3», «same_shape?/3», «same_form?/3»]
      rw [Shapes.shape_options, Shapes.shape_options, shown_a _ _ deep, shown_b _ _ deep, formed_a, formed_b]
      simp [texts, terms]
      """
    )
  end
end
