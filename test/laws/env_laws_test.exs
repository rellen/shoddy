defmodule Shoddy.EnvLawsTest do
  # The file laws_test.exs tells how a law operates, and why this module is not
  # async.
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Shoddy.Env
  alias Shoddy.Parse

  def blank_value?(raw), do: String.trim(raw || "") === ""

  def option?(opts, name), do: Keyword.keyword?(opts) and Keyword.has_key?(opts, name)

  def ok?(result), do: match?({:ok, _value}, result)

  def boolean_or_default(result, opts), do: is_boolean(result) or Keyword.fetch(opts, :default) === {:ok, result}

  def allowed_or_default(result, allowed, opts),
    do: result in allowed or Keyword.fetch(opts, :default) === {:ok, result}

  # Lynx has no model of System.get_env/1. Each public function of Env passes
  # the value of the variable, its options and its parse function to convert/6.
  # A law that is true for all parse functions is thus true for each public
  # function.
  @tag timeout: 300_000
  laws "Env.convert/6" do
    prelude("prelude")
    postlude("env/postlude")
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Kernel.inspect/1)
    cutoff(&Kernel.inspect/2)
    cutoff(&ArgumentError.exception/1)
    cutoff(&KeyError.exception/1)
    cutoff(&Shoddy.Option.invalid!/3)
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&Enum.predicate_range/5)

    termination_suffix(&String.Break.do_trim_trailing_s/1, ~LEAN"""
    termination_by sizeOf _0
    decreasing_by all_goals (apply Binaries.first_byte_smaller <;> assumption)
    """)

    termination_suffix(&String.Break.trim_trailing/2, ~LEAN"partial_fixpoint")

    # The value nil is an absent variable. The parse function must return for an
    # empty text, but its result has no effect.
    law(blank_value_gives_default(raw, name, opts, hint, parse, details),
      requires: blank_value?(raw) and option?(opts, :default) and is_list([parse.("")]),
      ensures: Env.convert(raw, name, opts, hint, parse, details) === Keyword.fetch!(opts, :default),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [Lynx.apply, «blank_value_gives_default:requires/6», «option?/2», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at returned
      obtain ⟨⟨blank, keyword, first⟩, result, called, -⟩ := returned
      obtain ⟨value, fetched, default⟩ := Conversions.option keyword first
      have settled := (Conversions.settles _ raw name opts hint parse details value).mpr
        ⟨[], result, Conversions.blank blank, called, .inl ⟨.inr (.inl rfl), fetched⟩⟩
      simp [Lynx.apply, «blank_value_gives_default:ensures/6», settled, default]
      """
    )

    # A value such as "," has no list element, and list/2 returns the default.
    law(absent_result_gives_default(raw, name, opts, hint, parse, details),
      requires: is_binary(raw) and option?(opts, :default) and parse.(String.trim(raw)) === :absent,
      ensures: Env.convert(raw, name, opts, hint, parse, details) === Keyword.fetch!(opts, :default),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [Lynx.apply, «absent_result_gives_default:requires/6», «option?/2», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at returned
      obtain ⟨⟨binary, keyword, first⟩, _, trimmed, result, called, absent⟩ := returned
      obtain ⟨value, fetched, default⟩ := Conversions.option keyword first
      obtain ⟨bytes, inner, rfl, rfl, -⟩ := Conversions.of_trim trimmed
      have absent : result = .atom "absent" := by simpa [Erlang.erlang.«=:=/2»] using absent
      have settled := (Conversions.settles _ (Trims.text bytes) name opts hint parse details value).mpr
        ⟨inner, result, trimmed, called, .inl ⟨.inr (.inr absent), fetched⟩⟩
      simp [Lynx.apply, «absent_result_gives_default:ensures/6», settled, default]
      """
    )

    # The default has no effect on a value that is not blank.
    law(parsed_value_is_returned(raw, name, opts, hint, parse, details),
      requires: is_binary(raw) and not blank_value?(raw) and ok?(parse.(String.trim(raw))),
      ensures: {:ok, Env.convert(raw, name, opts, hint, parse, details)} === parse.(String.trim(raw)),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [Lynx.apply, «parsed_value_is_returned:requires/6», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at returned
      obtain ⟨⟨binary, filled⟩, _, trimmed, result, called, accepted⟩ := returned
      obtain ⟨bytes, inner, rfl, some_text, -, again⟩ :=
        Conversions.filled binary (Lynx.Except.bind_eq_ok _ _ _ |>.mpr filled)
      cases trimmed.symm.trans again
      obtain ⟨value, rfl⟩ : ∃ value, result = .tuple #[.atom "ok", value] := by
        unfold «ok?/1» at accepted
        split at accepted
        · exact ⟨_, rfl⟩
        · simp at accepted
      have settled := (Conversions.settles _ (Trims.text bytes) name opts hint parse details value).mpr
        ⟨inner, _, trimmed, called, .inr ⟨by simp [some_text], rfl⟩⟩
      simp [Lynx.apply, «parsed_value_is_returned:ensures/6», settled, trimmed, called]
      """
    )

    # The call raises for a wrong value, so the law requires that it returns.
    law(outer_whitespace_has_no_effect(raw, before, later, name, opts, hint, parse, details),
      requires:
        is_binary(raw) and blank_value?(before) and blank_value?(later) and is_binary(before) and
          is_binary(later) and is_list([Env.convert(raw, name, opts, hint, parse, details)]),
      ensures:
        Env.convert(before <> raw <> later, name, opts, hint, parse, details) ===
          Env.convert(raw, name, opts, hint, parse, details),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [Lynx.apply, «outer_whitespace_has_no_effect:requires/8», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at returned
      obtain ⟨⟨⟨⟨⟨binary, first⟩, second⟩, one⟩, two⟩, value, made, -⟩ := returned
      obtain ⟨⟨⟨bytes⟩⟩, rfl⟩ := Binaries.of_is_binary binary
      obtain ⟨⟨⟨start⟩⟩, rfl⟩ := Binaries.of_is_binary one
      obtain ⟨⟨⟨tail⟩⟩, rfl⟩ := Binaries.of_is_binary two
      obtain ⟨inner, result, trimmed, called, settled⟩ :=
        (Conversions.settles _ _ _ _ _ _ _ _).mp made
      have whole := Conversions.pad (Conversions.blank first) (Conversions.blank second) trimmed
      have again := (Conversions.settles _ (Trims.text (start ++ bytes ++ tail)) name opts hint parse details value).mpr
        ⟨inner, result, whole, called, by simpa using settled⟩
      have joined (a b : List UInt8) := Lynx.Term.Bitstring.append_bytes a b
      simp [Lynx.apply, «outer_whitespace_has_no_effect:ensures/8», Lynx.Term.Bitstring.binarySegment_aligned,
        Except.bind, joined, made]
      simp at again
      simp [again]
      """
    )

    law(text_has_no_outer_whitespace(raw, name, opts, hint, details),
      requires: is_binary(raw) and not blank_value?(raw),
      ensures:
        String.trim(Env.convert(raw, name, opts, hint, &{:ok, &1}, details)) ===
          Env.convert(raw, name, opts, hint, &{:ok, &1}, details),
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      simp only [«text_has_no_outer_whitespace:requires/5», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨binary, filled⟩ := requires
      obtain ⟨bytes, inner, rfl, some_text, trims, trimmed⟩ := Conversions.filled binary filled
      have settled (index : String) (called : (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth).pure
          (.function false "Elixir.Shoddy.EnvLawsTest" index 1 #[]) #[Trims.text inner] =
            .ok (.tuple #[.atom "ok", Trims.text inner])) :=
        (Conversions.settles _ (Trims.text bytes) name opts hint
          (.function false "Elixir.Shoddy.EnvLawsTest" index 1 #[]) details (Trims.text inner)).mpr
            ⟨inner, _, trimmed, called, .inr ⟨by simp [some_text], rfl⟩⟩
      have one := settled "-text_has_no_outer_whitespace:ensures/5-fun-0-" (by
        simp [«-text_has_no_outer_whitespace:ensures/5-fun-0-/1»])
      have two := settled "-text_has_no_outer_whitespace:ensures/5-fun-1-" (by
        simp [«-text_has_no_outer_whitespace:ensures/5-fun-1-/1»])
      simp [Lynx.apply, «text_has_no_outer_whitespace:ensures/5», one, two, Conversions.trim_of trims.self]
      """
    )

    law(boolean_returns_boolean_or_default(raw, name, opts, hint, lists, details),
      requires: is_list([Env.convert(raw, name, opts, hint, &Parse.boolean(&1, lists), details)]),
      ensures: boolean_or_default(Env.convert(raw, name, opts, hint, &Parse.boolean(&1, lists), details), opts),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ less, depth = less + 1 := ⟨depth - 1, by omega⟩
      have returned := returned (depth + 1) (by omega)
      simp only [Lynx.apply, «boolean_returns_boolean_or_default:requires/6», Lynx.Term.true,
        Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, Lynx.Except.bind_eq_ok] at returned
      obtain ⟨value, made, -⟩ := returned
      obtain ⟨inner, result, trimmed, called, settled⟩ :=
        (Conversions.settles _ _ _ _ _ _ _ _).mp made
      have again := (Conversions.settles (Parsers.run (depth + 1)) raw name opts hint
        (.function false "Elixir.Shoddy.EnvLawsTest" "-boolean_returns_boolean_or_default:ensures/6-fun-0-" 1
          #[lists]) details value).mpr ⟨inner, result, trimmed, called, settled⟩
      simp only [Lynx.apply, «boolean_returns_boolean_or_default:ensures/6», Lynx.Except.pure_eq_ok, again,
        Lynx.Except.ok_bind, «boolean_or_default/2», Lynx.Term.true, Lynx.Except.orElse_eq_true]
      rcases settled with ⟨-, default⟩ | ⟨-, rfl⟩
      · unfold Erlang.erlang.«is_boolean/1»
        split <;> simp [default]
      · rcases Parsers.boolean_ok called with rfl | rfl <;> exact .inl rfl
      """
    )

    law(one_of_returns_allowed_or_default(raw, name, opts, hint, allowed, details),
      requires:
        is_list(allowed) and Enum.all?(allowed, &is_atom/1) and
          is_list([Env.convert(raw, name, opts, hint, &Parse.one_of(&1, allowed), details)]),
      ensures:
        allowed_or_default(Env.convert(raw, name, opts, hint, &Parse.one_of(&1, allowed), details), allowed, opts),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ less, depth = less + 1 := ⟨depth - 1, by omega⟩
      have returned := returned (depth + 1) (by omega)
      simp only [Lynx.apply, «one_of_returns_allowed_or_default:requires/6», Lynx.Term.true,
        Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at returned
      obtain ⟨⟨proper, atoms⟩, value, made, -⟩ := returned
      obtain ⟨names, rfl⟩ := Parsers.all_atoms proper atoms
      obtain ⟨inner, result, trimmed, called, settled⟩ :=
        (Conversions.settles _ _ _ _ _ _ _ _).mp made
      have again := (Conversions.settles (Parsers.run (depth + 1)) raw name opts hint
        (.function false "Elixir.Shoddy.EnvLawsTest" "-one_of_returns_allowed_or_default:ensures/6-fun-0-" 1
          #[.list (names.map .atom)]) details value).mpr ⟨inner, result, trimmed, called, settled⟩
      simp only [Lynx.apply, «one_of_returns_allowed_or_default:ensures/6», Lynx.Except.pure_eq_ok, again,
        Lynx.Except.ok_bind, «allowed_or_default/3», Lynx.Term.true, Lynx.Except.orElse_eq_true]
      rcases settled with ⟨-, default⟩ | ⟨-, rfl⟩
      · by_cases listed : ∃ name ∈ names, value = .atom name
        · obtain ⟨name, listed, rfl⟩ := listed
          exact .inl (Parsers.in_atoms _ listed)
        · refine .inr ⟨Parsers.not_in_atoms _ listed, ?_⟩
          simp [default]
      · obtain ⟨name, listed, rfl⟩ := Parsers.one_of_ok called
        exact .inl (Parsers.in_atoms _ listed)
      """
    )
  end
end
