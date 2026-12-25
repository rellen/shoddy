defmodule Shoddy.ParseLawsTest do
  # The file laws_test.exs tells how a law operates, and why this module is not
  # async.
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Shoddy.Parse

  def boolean_describes_text(text) do
    case Parse.boolean(text) do
      {:ok, true} -> text === "true"
      {:ok, false} -> text === "false"
      {:error, :not_a_boolean} -> is_binary(text) and text !== "true" and text !== "false"
      {:error, :not_a_string} -> not is_binary(text)
    end
  end

  def boolean_names_list(text, true_values, false_values) do
    case Parse.boolean(text, true_values: true_values, false_values: false_values) do
      {:ok, true} -> text in true_values
      {:ok, false} -> text in false_values
      {:error, :not_a_boolean} -> is_binary(text) and text not in true_values and text not in false_values
      {:error, :not_a_string} -> not is_binary(text)
    end
  end

  def one_of_stays_in_list(text, allowed) do
    case Parse.one_of(text, allowed) do
      {:ok, atom} -> atom in allowed and Atom.to_string(atom) === text
      {:error, :not_allowed} -> is_binary(text) and text not in Enum.map(allowed, &Atom.to_string/1)
      {:error, :not_a_string} -> not is_binary(text)
    end
  end

  laws "Parse.boolean/2 and Parse.one_of/2" do
    prelude("prelude")
    postlude("parse/postlude")
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&Enum.predicate_range/5)
    cutoff(&Kernel.inspect/2)
    cutoff(&ArgumentError.exception/1)
    cutoff(&KeyError.exception/1)
    cutoff(&Shoddy.Option.invalid!/3)

    # Without options, each result tells what the text is. This law has no
    # requirement, so boolean/1 returns a result for each value.
    law(boolean_result_describes_text(text),
      ensures: boolean_describes_text(text),
      proof: ~LEAN"""
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ less, depth = less + 1 := ⟨depth - 1, by omega⟩
      have valid : Elixir.Keyword.«validate!/2» (Choices.run (depth + 1)) .nil Choices.defaults =
          .ok (.list [.tuple #[.atom "false_values", Choices.texts [⟨#[102, 97, 108, 115, 101]⟩]],
            .tuple #[.atom "true_values", Choices.texts [⟨#[116, 114, 117, 101]⟩]]]) := rfl
      have apart : ∀ value ∈ [(⟨#[116, 114, 117, 101]⟩ : ByteArray)], value ∉ [(⟨#[102, 97, 108, 115, 101]⟩ : ByteArray)] := by
        simp
      simp only [Lynx.apply, «boolean_result_describes_text:ensures/1», «boolean_describes_text/1», Elixir.Shoddy.Parse.«boolean/1»]
      by_cases string : Erlang.erlang.«is_binary/1» text = .ok (.atom "true")
      · obtain ⟨bytes, rfl⟩ := Binaries.of_is_binary string
        rw [Choices.boolean_text valid rfl rfl rfl apart]
        by_cases yes : bytes = ⟨#[116, 114, 117, 101]⟩
        · simp [yes]
        by_cases no : bytes = ⟨#[102, 97, 108, 115, 101]⟩
        · simp [no]
        simp [yes, no, Choices.same_bin, Erlang.erlang.«=/=/2»]
      · have other := Binaries.not_binary string
        rw [Choices.boolean_other valid rfl rfl rfl apart other]
        simp [other, Choices.not_false]
      """
    )

    # The result agrees with the list that contains the text.
    law(boolean_result_names_list(text, true_values, false_values),
      requires:
        is_list(true_values) and is_list(false_values) and Enum.all?(true_values, &is_binary/1) and
          Enum.all?(false_values, &is_binary/1) and not Enum.any?(true_values, &(&1 in false_values)),
      ensures: boolean_names_list(text, true_values, false_values),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ less, depth = less + 1 := ⟨depth - 1, by omega⟩
      have returned := returned (depth + 1) (by omega)
      simp only [Lynx.apply, «boolean_result_names_list:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, Lynx.Except.bind_eq_ok] at returned
      obtain ⟨⟨⟨⟨first, second⟩, firsts⟩, seconds⟩, common, tested, none⟩ := returned
      obtain ⟨values, rfl⟩ := Choices.all_texts first firsts
      obtain ⟨others, rfl⟩ := Choices.all_texts second seconds
      have absent : common = .atom "false" := by
        unfold Erlang.erlang.«not/1» at none
        split at none <;> simp_all
      subst absent
      have apart := Choices.none_common tested
      simp only [Lynx.apply, «boolean_result_names_list:ensures/3», «boolean_names_list/3»]
      have valid : Elixir.Keyword.«validate!/2» (Choices.run (depth + 1))
          (.list [.tuple #[.atom "true_values", Choices.texts values],
            .tuple #[.atom "false_values", Choices.texts others]]) Choices.defaults =
              .ok (.list [.tuple #[.atom "true_values", Choices.texts values],
                .tuple #[.atom "false_values", Choices.texts others]]) := rfl
      by_cases string : Erlang.erlang.«is_binary/1» text = .ok (.atom "true")
      · obtain ⟨bytes, rfl⟩ := Binaries.of_is_binary string
        rw [Choices.boolean_text valid rfl rfl rfl apart]
        by_cases yes : bytes ∈ values <;> by_cases no : bytes ∈ others <;>
          simp [yes, no, Choices.in_texts, Choices.not_false]
      · have other := Binaries.not_binary string
        rw [Choices.boolean_other valid rfl rfl rfl apart other]
        simp [other, Choices.not_false]
      """
    )

    # one_of/2 returns only an atom of the list, and that atom has the text as
    # its name. It returns the error only if no atom of the list has that name.
    law(one_of_returns_only_allowed(text, allowed),
      requires: is_list(allowed) and Enum.all?(allowed, &is_atom/1),
      ensures: one_of_stays_in_list(text, allowed),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [Lynx.apply, «one_of_returns_only_allowed:requires/2», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨proper, atoms⟩ := returned
      obtain ⟨names, rfl⟩ := Choices.all_atoms proper atoms
      simp only [Lynx.apply, «one_of_returns_only_allowed:ensures/2», «one_of_stays_in_list/2»]
      by_cases string : Erlang.erlang.«is_binary/1» text = .ok (.atom "true")
      · obtain ⟨bytes, rfl⟩ := Binaries.of_is_binary string
        rw [Choices.one_of_text proper (Choices.allowed_atoms depth names)]
        cases found : (names.map fun name => (name, Lynx.Term.atom name)).find?
            (fun pair => pair.1.toByteArray = bytes) with
        | none =>
          have absent : bytes ∉ names.map String.toByteArray := by simpa using found
          simp [Choices.names_text, Choices.in_texts, absent, Choices.not_false]
        | some pair =>
          obtain ⟨name, member, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
          have same : name.toByteArray = bytes := by simpa using List.find?_some found
          subst same
          simp [Choices.in_atoms, member, Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2»]
      · have other := Binaries.not_binary string
        rw [Choices.one_of_other proper (Choices.allowed_atoms depth names) other]
        simp [other, Choices.not_false]
      """
    )

    law(one_of_reads_allowed_atom(atom, allowed),
      requires: is_list(allowed) and Enum.all?(allowed, &is_atom/1) and atom in allowed,
      ensures: Parse.one_of(Atom.to_string(atom), allowed) === {:ok, atom},
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [Lynx.apply, «one_of_reads_allowed_atom:requires/2», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨⟨proper, atoms⟩, member⟩ := returned
      obtain ⟨names, rfl⟩ := Choices.all_atoms proper atoms
      obtain ⟨name, listed, rfl⟩ : ∃ name ∈ names, atom = .atom name := by
        simp only [Elixir.Enum.«__in__/2», Erlang.lists.«member/2_list»] at member
        simp at member
        obtain ⟨name, listed, same⟩ := member
        exact ⟨name, listed, (Lynx.Term.eq_of_canonical (.atom name) canonical_atom same).symm⟩
      simp only [Lynx.apply, «one_of_reads_allowed_atom:ensures/2», Erlang.erlang.«atom_to_binary/1»,
        Erlang.erlang.«atom_to_binary/2», Lynx.Except.ok_bind]
      rw [Choices.one_of_text proper (Choices.allowed_atoms depth names)]
      cases found : (names.map fun name => (name, Lynx.Term.atom name)).find?
          (fun pair => pair.1.toByteArray = name.toUTF8) with
      | none =>
        simp at found
        exact absurd rfl (found name listed)
      | some pair =>
        obtain ⟨other, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
        have same : other = name := by simpa [String.toByteArray_inj] using List.find?_some found
        simp [same]
      """
    )

    # Keyword.fetch/2 returns the value of the first entry with the key.
    law(one_of_returns_first_value(key, choices),
      requires: is_atom(key) and Keyword.keyword?(choices) and Keyword.has_key?(choices, key),
      ensures: Parse.one_of(Atom.to_string(key), choices) === Keyword.fetch(choices, key),
      proof: ~LEAN"""
      simp only [«one_of_returns_first_value:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨atomic, keyword⟩, member⟩ := requires
      cases key <;> simp at atomic
      rename_i name
      obtain ⟨pairs, rfl⟩ := Choices.all_choices keyword
      have filled : pairs ≠ [] := by
        rintro rfl
        simp [Elixir.Keyword.«has_key?/2», Erlang.lists.«keymember/3», Choices.find_key] at member
      refine ⟨0, fun depth _ => ?_⟩
      simp only [Lynx.apply, «one_of_returns_first_value:ensures/2», Erlang.erlang.«atom_to_binary/1»,
        Erlang.erlang.«atom_to_binary/2», Lynx.Except.ok_bind]
      rw [Choices.one_of_text (by simp) (Choices.allowed_choices depth pairs filled)]
      simp only [Elixir.Keyword.«has_key?/2», Erlang.lists.«keymember/3», Choices.find_key] at member
      simp only [Elixir.Keyword.«fetch/2», Choices.find_key]
      cases found : pairs.find? (fun pair => pair.1.toByteArray = name.toByteArray) with
      | none => simp [found] at member
      | some pair => simp [found]
      """
    )
  end

  # Lynx has no model of the functions that convert digits for Integer.parse/1
  # and Float.parse/1. Thus these laws do not cover a text that is a number.
  laws "Parse.integer/2, Parse.float/2 and Parse.uri/2" do
    prelude("prelude")
    cutoff(Enum)
    cutoff(&String.Chars.to_string/1)
    cutoff(&Kernel.inspect/2)
    cutoff(&ArgumentError.exception/1)
    cutoff(&KeyError.exception/1)
    cutoff(&Shoddy.Option.invalid!/3)
    cutoff(&Integer.parse/1)
    cutoff(&Float.parse_unsigned/4)
    cutoff(String)
    cutoff(URI)

    law(other_type_is_not_a_string(value, min, max),
      requires: not is_binary(value) and is_integer(min) and is_integer(max) and min <= max,
      ensures:
        Parse.integer(value, min: min, max: max) === {:error, :not_a_string} and
          Parse.float(value, min: min, max: max) === {:error, :not_a_string} and
          Parse.uri(value) === {:error, :not_a_string},
      proof: ~LEAN"""
      unfold «other_type_is_not_a_string:requires/3» at requires
      by_cases string : Erlang.erlang.«is_binary/1» value = .ok (.atom "true")
      · simp [string] at requires
      have other := Binaries.not_binary string
      cases min <;> simp [other] at requires
      rename_i lo
      cases max <;> simp at requires
      rename_i hi
      have ordered : ¬ hi < lo := by omega
      have limits (kind : String) (known : kind = "integer" ∨ kind = "number") :
          Elixir.Shoddy.Parse.«limits!/2»
            (.list [.tuple #[.atom "min", .integer lo], .tuple #[.atom "max", .integer hi]]) (.atom kind) =
              .ok (.tuple #[.integer lo, .integer hi]) := by
        have options : Elixir.Keyword.«validate!/2»
            (.list [.tuple #[.atom "min", .integer lo], .tuple #[.atom "max", .integer hi]])
            (.list [.tuple #[.atom "min", .atom "nil"], .tuple #[.atom "max", .atom "nil"]]) =
              .ok (.list [.tuple #[.atom "min", .integer lo], .tuple #[.atom "max", .integer hi]]) := rfl
        have low : Elixir.Shoddy.Parse.«limit!/3»
            (.list [.tuple #[.atom "min", .integer lo], .tuple #[.atom "max", .integer hi]])
              (.atom "min") (.atom kind) = .ok (.integer lo) := by rcases known with rfl | rfl <;> rfl
        have high : Elixir.Shoddy.Parse.«limit!/3»
            (.list [.tuple #[.atom "min", .integer lo], .tuple #[.atom "max", .integer hi]])
              (.atom "max") (.atom kind) = .ok (.integer hi) := by rcases known with rfl | rfl <;> rfl
        simp [Elixir.Shoddy.Parse.«limits!/2», options, low, high, ordered, Lynx.Term.compareExact_step,
          Lynx.Term.Compare.compareStep]
      have schemes : Elixir.Keyword.«validate!/2» .nil
        (.list [.tuple #[.atom "schemes", .atom "nil"]]) = .ok (.list [.tuple #[.atom "schemes", .atom "nil"]]) := rfl
      have integer : Elixir.Shoddy.Parse.«parse_integer/1» value = .ok (.atom "not_a_string") := by
        unfold Elixir.Shoddy.Parse.«parse_integer/1»
        split
        · simp at string
        · rfl
      have float : Elixir.Shoddy.Parse.«parse_float/1» value = .ok (.atom "not_a_string") := by
        simp [Elixir.Shoddy.Parse.«parse_float/1», other, Erlang.erlang.«not/1»]
      have text : Elixir.Shoddy.Parse.«string/1» value =
          .ok (.tuple #[.atom "error", .atom "not_a_string"]) := by
        unfold Elixir.Shoddy.Parse.«string/1»
        split
        · simp at string
        · rfl
      simp [«other_type_is_not_a_string:ensures/3», limits, schemes, integer, float, text,
        Elixir.Shoddy.Parse.«integer/2», Elixir.Shoddy.Parse.«float/2», Elixir.Shoddy.Parse.«uri/1»,
        Elixir.Shoddy.Parse.«uri/2», Elixir.Shoddy.Parse.«schemes!/1», Elixir.Keyword.«fetch!/2»,
        Erlang.lists.«keyfind/3»]
      """
    )

    # A space at the start is one example. float/2 does not trim the text.
    law(float_starts_with_sign_or_digit(byte, rest),
      requires:
        is_integer(byte) and byte >= 0 and byte <= 255 and (byte < ?0 or byte > ?9) and byte !== ?+ and
          byte !== ?- and is_binary(rest),
      ensures: Parse.float(<<byte, rest::binary>>) === {:error, :not_a_float},
      proof: ~LEAN"""
      simp only [«float_starts_with_sign_or_digit:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨⟨⟨⟨⟨number, low⟩, high⟩, digit⟩, plus⟩, minus⟩, text⟩ := requires
      obtain ⟨⟨⟨tail⟩⟩, rfl⟩ := Binaries.of_is_binary text
      cases byte <;> simp at number
      rename_i n
      have low : 0 ≤ n := by simpa using low
      have high : n ≤ 255 := by simpa using high
      have digit : n < 48 ∨ 57 < n := by
        simp at digit
        omega
      obtain ⟨b, rfl⟩ : ∃ b : UInt8, n = b.toNat := ⟨UInt8.ofNat n.toNat, by simp; omega⟩
      have built : (Lynx.Term.Bitstring.integerSegment (.integer b.toNat) (.integer 8) 1 false).bind
          (fun first => (Lynx.Term.Bitstring.binarySegment (Binaries.bin ⟨⟨tail⟩⟩) (.atom "all") 8).bind
            (fun last => Lynx.Term.Bitstring.append first last)) =
              .ok (.bitstring ⟨(b :: tail).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
        rw [Lynx.Term.Bitstring.integerSegment_byte, Lynx.Term.Bitstring.binarySegment_aligned]
        exact Lynx.Term.Bitstring.append_bytes [b] tail
      have minus : ¬ (b.toNat : Int) = 45 := by simpa using minus
      have plus : ¬ (b.toNat : Int) = 43 := by simpa using plus
      have digits : Elixir.Float.«parse_unsigned/1»
          (.bitstring ⟨(b :: tail).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok (.atom "error") := by
        simp only [Elixir.Float.«parse_unsigned/1», Lynx.Term.Bitstring.matchInteger_byte, Lynx.Term.Bitstring.extract]
        split
        · rcases digit with below | above
          · simp [show ¬ 48 ≤ (b.toNat : Int) by omega]
          · simp [show ¬ (b.toNat : Int) ≤ 57 by omega]
        · rfl
      have parsed : Elixir.Float.«parse/1»
          (.bitstring ⟨(b :: tail).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok (.atom "error") := by
        simp only [Elixir.Float.«parse/1», Lynx.Term.Bitstring.matchInteger_byte, Lynx.Term.Bitstring.extract, digits]
        split
        · rename_i same
          exact absurd (Lynx.Term.integer.inj same) minus
        · split
          · rename_i same
            exact absurd (Lynx.Term.integer.inj same) plus
          · rfl
      have limits : Elixir.Shoddy.Parse.«limits!/2» .nil (.atom "number") =
          .ok (.tuple #[.atom "nil", .atom "nil"]) := rfl
      simp only [«float_starts_with_sign_or_digit:ensures/2», built]
      simp [Elixir.Shoddy.Parse.«float/1», Elixir.Shoddy.Parse.«float/2», limits,
        Elixir.Shoddy.Parse.«parse_float/1», parsed, Erlang.erlang.«not/1»]
      """
    )
  end
end
