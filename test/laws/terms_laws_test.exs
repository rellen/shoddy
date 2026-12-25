defmodule Shoddy.TermsLawsTest do
  # The file laws_test.exs tells how a law operates, and why this module is not
  # async.
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Shoddy.Terms

  # The form of a term is all that shape/2 can show of the term. Lynx cannot
  # translate inspect/1, because Kernel and Inspect.Opts call each other. Thus
  # form/2 raises if shape/2 shows an atom or the name of a module, and the law
  # does not include such a term.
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
  def exceptions?([%_{__exception__: true} | rest]), do: exceptions?(rest)
  def exceptions?(_list), do: false

  def named?(%{__struct__: module}) when is_atom(module), do: true
  def named?(_map), do: false

  # Each list of options that shape/2 accepts.
  def options?([]), do: true
  def options?(fields: fields), do: atoms?(fields)
  def options?(depth: depth), do: levels?(depth)
  def options?(fields: fields, depth: depth), do: atoms?(fields) and levels?(depth)
  def options?(depth: depth, fields: fields), do: levels?(depth) and atoms?(fields)
  def options?(_options), do: false

  def atoms?(fields), do: is_list(fields) and Enum.all?(fields, &is_atom/1)
  def levels?(depth), do: is_integer(depth) and depth >= 0

  def depth(options), do: Keyword.get(options, :depth, 4)

  def has_form?(term, options) do
    form(term, depth(options))
    true
  end

  def same_form?(a, b, options_a, options_b), do: form(a, depth(options_a)) === form(b, depth(options_b))
  def same_shape?(a, b, options_a, options_b), do: Terms.shape(a, options_a) === Terms.shape(b, options_b)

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
    # The options change the shape only if they change the form.
    law(shape_shows_only_the_form(a, b, options_a, options_b),
      requires:
        options?(options_a) and options?(options_b) and has_form?(a, options_a) and
          has_form?(b, options_b),
      ensures: same_shape?(a, b, options_a, options_b) === same_form?(a, b, options_a, options_b),
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      have parts := fun depth deep => by
        simpa only [Lynx.apply, «shape_shows_only_the_form:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true]
          using requires depth deep
      obtain ⟨⟨⟨valid_a, valid_b⟩, has_a⟩, has_b⟩ := parts bound (Nat.le_refl _)
      obtain ⟨levels_a, depth_a, -⟩ := Shapes.selected valid_a
      obtain ⟨levels_b, depth_b, -⟩ := Shapes.selected valid_b
      obtain ⟨form_a, formed_a, shown_a⟩ := Shapes.has_form depth_a has_a
      obtain ⟨form_b, formed_b, shown_b⟩ := Shapes.has_form depth_b has_b
      obtain ⟨equal, texts, terms⟩ := Shapes.same_text_same_form form_a form_b
      refine ⟨bound + 2 * levels_a + 2 * levels_b, fun depth deep => ?_⟩
      obtain ⟨⟨⟨valid_a, valid_b⟩, -⟩, -⟩ := parts depth (by omega)
      obtain ⟨levels, same_a, fields_a, shape_a⟩ := Shapes.selected valid_a
      obtain rfl : levels_a = levels := by simpa [depth_a, Int.ofNat_inj] using same_a
      obtain ⟨levels, same_b, fields_b, shape_b⟩ := Shapes.selected valid_b
      obtain rfl : levels_b = levels := by simpa [depth_b, Int.ofNat_inj] using same_b
      simp only [Lynx.apply, «shape_shows_only_the_form:ensures/4», «same_shape?/4», «same_form?/4»]
      rw [shape_a, shape_b, shown_a _ _ (by omega), shown_b _ _ (by omega), depth_a, depth_b]
      simp [formed_a, formed_b, texts, terms]
      """
    )
  end
end
