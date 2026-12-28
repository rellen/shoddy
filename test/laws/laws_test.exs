defmodule Shoddy.LawsTest do
  # Lynx translates the code of each law to Lean, and Lean examines each proof.
  # Each laws group is one test with the tag :laws. `mix test` excludes this
  # tag, and `mix test --only laws` runs these groups. Lynx advises one group at
  # a time, so this module is not async.
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Shoddy.Numbers
  alias Shoddy.Strings
  alias Shoddy.Tagging

  require Strings

  # ceil_div/2 returns the lowest quotient whose product with the divisor is
  # not lower than the dividend.
  def ceil_div_bounds(dividend, divisor) do
    quotient = Numbers.ceil_div(dividend, divisor)
    quotient * divisor >= dividend and (quotient - 1) * divisor < dividend
  end

  # The result of clamp/3 is in the range, and a value in the range does not
  # change.
  def clamp_in_range(value, min, max) do
    result = Numbers.clamp(value, min, max)
    in_range = min <= result and result <= max

    if min <= value and value <= max do
      in_range and result === value
    else
      in_range
    end
  end

  # The result of ensure_prefix/2 starts with the prefix and ends with the
  # string. A second call does not change the result.
  def prefix_added(string, prefix) do
    result = Strings.ensure_prefix(string, prefix)

    String.starts_with?(result, prefix) and String.ends_with?(result, string) and
      Strings.ensure_prefix(result, prefix) === result
  end

  # The result of ensure_suffix/2 ends with the suffix and starts with the
  # string. A second call does not change the result.
  def suffix_added(string, suffix) do
    result = Strings.ensure_suffix(string, suffix)

    String.ends_with?(result, suffix) and String.starts_with?(result, string) and
      Strings.ensure_suffix(result, suffix) === result
  end

  laws "Strings.presence/1" do
    law(presence_idempotent(value),
      ensures: Strings.presence(Strings.presence(value)) === Strings.presence(value),
      proof: ~LEAN"""
      simp only [«presence_idempotent:ensures/1», Elixir.Shoddy.Strings.«presence/1»]
      split <;> simp
      """
    )
  end

  laws "Tagging.reply_with/2" do
    law(reply_with_is_reply(state, reply),
      ensures: Tagging.reply_with(state, reply) === Tagging.reply(reply, state),
      proof: ~LEAN"""
      simp [«reply_with_is_reply:ensures/2», Elixir.Shoddy.Tagging.«reply_with/2»,
        Elixir.Shoddy.Tagging.«reply/2», Elixir.Shoddy.Tagging.«tag/3»]
      """
    )
  end

  laws "Numbers.ceil_div/2" do
    law(ceil_div_is_tight(dividend, divisor),
      requires: is_integer(dividend) and is_integer(divisor) and divisor > 0,
      ensures: ceil_div_bounds(dividend, divisor),
      proof: ~LEAN"""
      cases dividend <;> simp [«ceil_div_is_tight:requires/2»] at requires
      rename_i a
      cases divisor <;> simp at requires
      rename_i b
      have nonzero : b ≠ 0 := by omega
      have notNegative : ¬ b < 0 := by omega
      have identity := Int.tmod_add_tdiv_mul a b
      have upper := Int.tmod_lt_of_pos a requires
      have lower := Int.lt_tmod_of_pos a requires
      have nonnegative : 0 ≤ a → 0 ≤ a.tmod b := Int.tmod_nonneg b
      have nonpositive : a ≤ 0 → a.tmod b ≤ 0 := by
        intro h
        have negated := Int.tmod_nonneg (a := -a) b (by omega)
        simp [Int.neg_tmod] at negated
        omega
      simp [«ceil_div_is_tight:ensures/2», «ceil_div_bounds/2», Elixir.Shoddy.Numbers.«ceil_div/2»,
        Elixir.Integer.«floor_div/2», nonzero, notNegative]
      generalize a.tdiv b = q at *
      generalize a.tmod b = r at *
      by_cases positive : 0 < a <;> by_cases exact : r = 0 <;>
        simp [positive, exact, Erlang.erlang.«xor/2», Int.sub_mul, Int.neg_mul, Int.one_mul] <;>
          omega
      """
    )
  end

  laws "Numbers.clamp/3" do
    # clamp/3 raises ArgumentError for a minimum that is higher than the
    # maximum. The law excludes that case. Lynx does not translate the
    # functions after a cutoff, so the translation stays small.
    cutoff(&ArgumentError.exception/1)
    cutoff(&Kernel.inspect/2)

    law(clamp_stays_in_range(value, min, max),
      requires: is_integer(value) and is_integer(min) and is_integer(max) and min <= max,
      ensures: clamp_in_range(value, min, max),
      proof: ~LEAN"""
      cases value <;> simp [«clamp_stays_in_range:requires/3»] at requires
      rename_i v
      cases min <;> simp at requires
      rename_i lo
      cases max <;> simp at requires
      rename_i hi
      have ordered : ¬ hi < lo := by omega
      simp [«clamp_stays_in_range:ensures/3», «clamp_in_range/3», Elixir.Shoddy.Numbers.«clamp/3»,
        ordered]
      by_cases below : v < lo <;> by_cases above : hi < v <;> by_cases low : lo ≤ v <;>
        by_cases high : v ≤ hi <;> simp [below, above, low, high, requires] <;> omega
      """
    )
  end

  # A cutoff tells Lynx not to translate a function. The laws below cut off only
  # the code that raises and the code for other types of input. A call with a
  # string or a list does not reach that code.
  #
  # Some laws require that the call returns a value. Such a law makes a statement
  # about each result, but it does not prove that the call returns.
  laws "Strings.is_non_empty_string/1" do
    prelude("prelude")

    # The guard accepts each string that presence/1 returns.
    law(guard_accepts_present(value),
      ensures: Strings.is_non_empty_string(Strings.presence(value)) === is_binary(Strings.presence(value)),
      proof: ~LEAN"""
      simp only [«guard_accepts_present:ensures/1», Elixir.Shoddy.Strings.«presence/1»]
      split
      · simp
      · rename_i present
        by_cases string : Erlang.erlang.«is_binary/1» value = .ok (.atom "true")
        · obtain ⟨bytes, rfl⟩ := Binaries.of_is_binary string
          have filled : bytes ≠ ⟨#[]⟩ := fun empty => present _ (by subst empty; rfl)
          simp [Binaries.ne_bin, filled]
        · simp [Binaries.not_binary string]
      """
    )
  end

  laws "Strings.ensure_prefix/2" do
    prelude("prelude")
    cutoff(Enum)
    cutoff(IO)

    law(ensure_prefix_adds_prefix(text, affix),
      requires: is_binary(text) and is_binary(affix),
      ensures: prefix_added(text, affix),
      proof: ~LEAN"""
      simp only [«ensure_prefix_adds_prefix:requires/2», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨string, rfl⟩ := Binaries.of_is_binary requires.1
      obtain ⟨pre, rfl⟩ := Binaries.of_is_binary requires.2
      have starts (a b : ByteArray) : Elixir.String.«starts_with?/2» (Binaries.bin a) (Binaries.bin b) =
          .ok (if b.size ≤ a.size ∧ b = a.extract 0 b.size then .atom "true" else .atom "false") := by
        by_cases fits : b.size ≤ a.size <;>
          simp [Elixir.String.«starts_with?/2», Erlang.erlang.«byte_size/1», fits, Binaries.part_first,
            Binaries.eq_bin]
      have ends (a b : ByteArray) : Elixir.String.«ends_with?/2» (Binaries.bin a) (Binaries.bin b) =
          .ok (if b.size ≤ a.size ∧ b = a.extract (a.size - b.size) a.size then .atom "true" else .atom "false") := by
        by_cases fits : b.size ≤ a.size <;>
          simp [Elixir.String.«ends_with?/2», Erlang.erlang.«byte_size/1», fits, Binaries.part_last,
            Binaries.eq_bin]
      have added (a b : ByteArray) : Elixir.Shoddy.Strings.«ensure_prefix/2» (Binaries.bin a) (Binaries.bin b) =
          .ok (Binaries.bin (if b.size ≤ a.size ∧ b = a.extract 0 b.size then a else b ++ a)) := by
        rw [Elixir.Shoddy.Strings.«ensure_prefix/2»]
        simp only [starts]
        split <;> simp [Lynx.Term.Bitstring.binarySegment_aligned, Lynx.Term.Bitstring.append, Except.bind]
      simp only [«ensure_prefix_adds_prefix:ensures/2», «prefix_added/2», added, starts, ends,
        Lynx.Except.ok_bind]
      by_cases there : pre.size ≤ string.size ∧ pre = string.extract 0 pre.size
      · simp [ite_eq_left there]
      · simp [ite_eq_right there, Binaries.joined_first, Binaries.joined_last]
      """
    )
  end

  laws "Strings.ensure_suffix/2" do
    prelude("prelude")
    cutoff(Enum)
    cutoff(IO)

    law(ensure_suffix_adds_suffix(text, affix),
      requires: is_binary(text) and is_binary(affix),
      ensures: suffix_added(text, affix),
      proof: ~LEAN"""
      simp only [«ensure_suffix_adds_suffix:requires/2», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨string, rfl⟩ := Binaries.of_is_binary requires.1
      obtain ⟨suf, rfl⟩ := Binaries.of_is_binary requires.2
      have starts (a b : ByteArray) : Elixir.String.«starts_with?/2» (Binaries.bin a) (Binaries.bin b) =
          .ok (if b.size ≤ a.size ∧ b = a.extract 0 b.size then .atom "true" else .atom "false") := by
        by_cases fits : b.size ≤ a.size <;>
          simp [Elixir.String.«starts_with?/2», Erlang.erlang.«byte_size/1», fits, Binaries.part_first,
            Binaries.eq_bin]
      have ends (a b : ByteArray) : Elixir.String.«ends_with?/2» (Binaries.bin a) (Binaries.bin b) =
          .ok (if b.size ≤ a.size ∧ b = a.extract (a.size - b.size) a.size then .atom "true" else .atom "false") := by
        by_cases fits : b.size ≤ a.size <;>
          simp [Elixir.String.«ends_with?/2», Erlang.erlang.«byte_size/1», fits, Binaries.part_last,
            Binaries.eq_bin]
      have added (a b : ByteArray) : Elixir.Shoddy.Strings.«ensure_suffix/2» (Binaries.bin a) (Binaries.bin b) =
          .ok (Binaries.bin (if b.size ≤ a.size ∧ b = a.extract (a.size - b.size) a.size then a else a ++ b)) := by
        rw [Elixir.Shoddy.Strings.«ensure_suffix/2»]
        simp only [ends]
        split <;> simp [Lynx.Term.Bitstring.binarySegment_aligned, Lynx.Term.Bitstring.append, Except.bind]
      simp only [«ensure_suffix_adds_suffix:ensures/2», «suffix_added/2», added, starts, ends,
        Lynx.Except.ok_bind]
      by_cases there : suf.size ≤ string.size ∧ suf = string.extract (string.size - suf.size) string.size
      · simp [ite_eq_left there]
      · simp [ite_eq_right there, Binaries.joined_first, Binaries.joined_last]
      """
    )
  end

  laws "Strings.blank?/1 and Strings.non_blank/1" do
    prelude("prelude")

    termination_suffix(&String.Break.do_trim_trailing_s/1, ~LEAN"""
    termination_by sizeOf _0
    decreasing_by all_goals (apply Binaries.first_byte_smaller <;> assumption)
    """)

    termination_suffix(&String.Break.trim_trailing/2, ~LEAN"partial_fixpoint")

    # non_blank/1 returns nil for a blank value, and it does not change another
    # string.
    law(blank_string_has_no_value(value),
      requires: Strings.blank?(value),
      ensures: Strings.non_blank(value) === nil,
      proof: ~LEAN"""
      unfold «blank_string_has_no_value:requires/1» at requires
      by_cases string : Erlang.erlang.«is_binary/1» value = .ok (.atom "true")
      · obtain ⟨bytes, rfl⟩ := Binaries.of_is_binary string
        simp [«blank_string_has_no_value:ensures/1», Elixir.Shoddy.Strings.«non_blank/1», requires]
      · unfold «blank_string_has_no_value:ensures/1» Elixir.Shoddy.Strings.«non_blank/1»
        split
        · simp at string
        · simp
      """
    )

    law(filled_string_keeps_value(value),
      requires: is_binary(value) and not Strings.blank?(value),
      ensures: Strings.non_blank(value) === value,
      proof: ~LEAN"""
      simp only [«filled_string_keeps_value:requires/1», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨string, filled⟩ := requires
      obtain ⟨bytes, rfl⟩ := Binaries.of_is_binary string
      cases tested : Elixir.Shoddy.Strings.«blank?/1» (Binaries.bin bytes) with
      | error => simp [tested] at filled
      | ok blank =>
        simp only [tested, Lynx.Except.ok_bind] at filled
        unfold Erlang.erlang.«not/1» at filled
        split at filled <;> simp at filled
        simp [«filled_string_keeps_value:ensures/1», Elixir.Shoddy.Strings.«non_blank/1», tested]
      """
    )
  end

  laws "Strings.split_trim/2" do
    prelude("prelude")
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&Enum.predicate_range/5)
    cutoff(&Kernel.inspect/2)
    cutoff(&ArgumentError.exception/1)
    cutoff(Regex)
    cutoff(&String.split_empty/3)
    cutoff(&String.split_each/4)
    cutoff(&:binary.compile_pattern/1)

    termination_suffix(&String.Break.do_trim_trailing_s/1, ~LEAN"""
    termination_by sizeOf _0
    decreasing_by all_goals (apply Binaries.first_byte_smaller <;> assumption)
    """)

    termination_suffix(&String.Break.trim_trailing/2, ~LEAN"partial_fixpoint")

    # No part of the result is an empty string. The law assumes that
    # String.split/2 returns a list.
    law(split_trim_drops_empty_parts(text, separator),
      requires: is_list(String.split(text, separator)) and is_list(Strings.split_trim(text, separator)),
      ensures: "" not in Strings.split_trim(text, separator),
      proof: ~LEAN"""
      have mapped (d : Lynx.Dispatcher) (f x y : Lynx.Term)
          (returned : Elixir.Enum.«-map/2-lists^map/1-/2» d x f = .ok y) : ∃ values,
            y = Lynx.Term.list values := by
        induction x using Lynx.Term.induct generalizing y <;>
          rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def] at returned
        case nil =>
          simp only [Lynx.Except.guard_eq, Lynx.Except.tryWith, Erlang.erlang.«error/2»] at returned
          repeat' split at returned
          all_goals first
            | (cases returned; exact ⟨[], rfl⟩)
            | cases returned
        case cons head tail _ ih =>
          simp only [Lynx.Except.bind_eq_ok] at returned
          obtain ⟨first, -, rest, others, built⟩ := returned
          obtain ⟨values, rfl⟩ := ih rest others
          cases built
          exact ⟨first :: values, rfl⟩
        all_goals simp [Erlang.erlang.«error/2»] at returned
      have rejected (depth : Nat) (x y : Lynx.Term)
          (returned : Elixir.Enum.«reject_list/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth) x
            (.function false "Elixir.Shoddy.Strings" "-split_trim/2-fun-0-" 1 #[]) = .ok y) :
          ∃ values, y = Lynx.Term.list values ∧ ∀ value ∈ values,
            Lynx.Term.compareExact (Lynx.Term.fuel value (Binaries.bin ⟨#[]⟩)) value (Binaries.bin ⟨#[]⟩) ≠ .eq := by
        induction x using Lynx.Term.induct generalizing y <;>
          rw [Elixir.Enum.«reject_list/2».eq_def] at returned
        case nil => cases returned; exact ⟨[], rfl, by simp⟩
        case cons head tail _ ih =>
          simp only [Erlang.program.«Elixir.Shoddy.Strings:-split_trim/2-fun-0-/1».pure,
            Elixir.Shoddy.Strings.«-split_trim/2-fun-0-/1», Lynx.Except.bind_eq_ok,
              Lynx.Except.guard_ok] at returned
          obtain ⟨test, tested, returned⟩ := returned
          split at returned
          · rename_i kept
            simp only [Lynx.Except.bind_eq_ok] at returned
            obtain ⟨rest, others, built⟩ := returned
            obtain ⟨values, rfl, filled⟩ := ih rest others
            cases built
            refine ⟨head :: values, rfl, fun value member => ?_⟩
            rcases List.mem_cons.mp member with rfl | member
            · intro empty
              have same := Lynx.Term.compare_eq_of_compareExact_eq _ _ empty
              simp [Erlang.erlang.«==/2», Lynx.Term.equal_eq_decide, same] at tested
              subst tested
              simp at kept
            · exact filled value member
          · exact ih y returned
        all_goals simp at returned
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [Lynx.apply, «split_trim_drops_empty_parts:requires/2»,
        «split_trim_drops_empty_parts:ensures/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Lynx.Except.bind_eq_ok] at returned ⊢
      obtain ⟨pieces, split, list, parts, made, -⟩ := returned
      have shape : ∃ values, parts = Lynx.Term.list values ∧ ∀ value ∈ values,
        Lynx.Term.compareExact (Lynx.Term.fuel value (Binaries.bin ⟨#[]⟩)) value (Binaries.bin ⟨#[]⟩) ≠ .eq := by
        unfold Elixir.Shoddy.Strings.«split_trim/2» at made
        simp only [Lynx.Except.guard_eq] at made
        generalize (Lynx.Except.andAlso _ _) = guarded at made
        simp only [Lynx.Except.tryWith] at made
        repeat' split at made
        all_goals try contradiction
        · simp only [Lynx.Except.bind_eq_ok] at made
          obtain ⟨pattern, checked, again, splitted, trimmed, trim, reject, same, made⟩ := made
          cases same
          have whole : pattern = separator := by
            unfold Elixir.Shoddy.Strings.«separator!/1» at checked
            simp only [Lynx.Except.bind_eq_ok, Lynx.Except.guard_ok] at checked
            obtain ⟨wrapped, -, test, -, checked⟩ := checked
            split at checked
            · simp only [Lynx.Except.bind_eq_ok] at checked
              obtain ⟨_, _, _, _, _, _, raised⟩ := checked
              cases raised
            · cases checked; rfl
          subst whole
          rw [split] at splitted
          cases splitted
          simp [Elixir.Enum.«map/2», list] at trim
          obtain ⟨trimmed, rfl⟩ := mapped _ _ _ _ trim
          simp [Elixir.Enum.«reject/2»] at made
          exact rejected _ _ _ made
      obtain ⟨values, rfl, filled⟩ := shape
      refine ⟨_, made, .atom "false", ?_, rfl⟩
      simpa [Elixir.Enum.«__in__/2»] using filled
      """
    )
  end

  laws "Strings.join_present/3" do
    prelude("prelude")
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff_impls(String.Chars, except: [BitString])
    cutoff(&Kernel.inspect/2)
    cutoff(&ArgumentError.exception/1)
    cutoff(&KeyError.exception/1)
    cutoff(&Protocol.UndefinedError.exception/1)

    # A part that is nil or an empty string does not change the result.
    law(join_present_skips_absent_part(skipped, parts, separator),
      requires: (skipped === nil or skipped === "") and is_binary(Strings.join_present(parts, separator)),
      ensures: Strings.join_present([skipped | parts], separator) === Strings.join_present(parts, separator),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [Lynx.apply, «join_present_skips_absent_part:requires/3»,
        «join_present_skips_absent_part:ensures/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Lynx.Except.bind_eq_ok] at returned ⊢
      obtain ⟨empty, joined, made, -⟩ := returned
      have absent : Elixir.Shoddy.Strings.«present_part!/1» skipped = .ok (.atom "false") := by
        simp only [Except.ok.injEq, Lynx.Term.isMember_cons, Lynx.Term.isMember_nil] at empty
        split at empty
        · rename_i same
          rw [Lynx.Term.eq_of_canonical canonical_skipped (by constructor) same]
          rfl
        · split at empty
          · rename_i same
            rw [Lynx.Term.eq_of_canonical canonical_skipped (by constructor) same]
            rfl
          · simp at empty
      have listed : Erlang.erlang.«is_list/1» parts = .ok (.atom "true") := by
        cases parts <;> first | rfl | (simp [Elixir.Shoddy.Strings.«join_present/2»,
          Elixir.Shoddy.Strings.«join_present/3»] at made; done)
      have same : Elixir.Shoddy.Strings.«join_present/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth) (.cons skipped parts) separator =
          Elixir.Shoddy.Strings.«join_present/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth) parts separator := by
        simp [Elixir.Shoddy.Strings.«join_present/2», Elixir.Shoddy.Strings.«join_present/3», listed,
          Elixir.Enum.«filter/2», Elixir.Enum.«filter_list/2», absent]
      exact ⟨joined, same.trans made, joined, made, by simp⟩
      """
    )

    # Two parts that are not empty get the separator between them.
    law(join_present_puts_separator(a, b, separator),
      requires: is_binary(a) and is_binary(b) and is_binary(separator) and a !== "" and b !== "",
      ensures: Strings.join_present([a, b], separator) === a <> separator <> b,
      proof: ~LEAN"""
      simp only [«join_present_puts_separator:requires/3», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨⟨⟨first, second⟩, between⟩, some_first⟩, some_second⟩ := requires
      obtain ⟨a, rfl⟩ := Binaries.of_is_binary first
      obtain ⟨b, rfl⟩ := Binaries.of_is_binary second
      obtain ⟨separator, rfl⟩ := Binaries.of_is_binary between
      have present (bytes : ByteArray) (filled : Erlang.erlang.«=/=/2» (Binaries.bin bytes) (Binaries.bin ⟨#[]⟩) = .ok (.atom "true")) :
          Elixir.Shoddy.Strings.«present_part!/1» (Binaries.bin bytes) = .ok (.atom "true") := by
        unfold Elixir.Shoddy.Strings.«present_part!/1»
        split <;> simp_all [Erlang.erlang.«=/=/2»]
      refine ⟨0, fun depth _ => ?_⟩
      simp [Lynx.apply, «join_present_puts_separator:ensures/3», Elixir.Shoddy.Strings.«join_present/2»,
        Elixir.Shoddy.Strings.«join_present/3»,
        Elixir.Enum.«filter/2», Elixir.Enum.«filter_list/2», present _ some_first, present _ some_second]
      have options (d : Lynx.Dispatcher) (values : Lynx.Term) :
          Elixir.Keyword.«validate!/2» d .nil (.list [.tuple #[.atom "default", values]]) =
            .ok (.list [.tuple #[.atom "default", values]]) := by
        simp [Elixir.Keyword.«validate!/2», Elixir.Keyword.«validate/2», Elixir.Keyword.«validate/5»,
          Elixir.Keyword.«move_pairs!/2»]
      have joined : Elixir.Enum.«join/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
          (.cons (Binaries.bin a) (.cons (Binaries.bin b) .nil)) (Binaries.bin separator) = .ok (Binaries.bin (a ++ (separator ++ b))) := by
        unfold Elixir.Enum.«join/2»
        split
        · simp [Elixir.Enum.«map/2», Elixir.Enum.«-map/2-lists^map/1-/2», Elixir.Enum.«entry_to_string/1»]
          rename_i none
          simp at none
          subst none
          simp [Erlang.erlang.«is_function/2», Erlang.erlang.«iolist_to_binary/1»,
            Lynx.Conversions.iodataBytes]
          exact (ByteArray.append_empty (b := b)).trans (ByteArray.empty_append (b := b)).symm
        · simp [Elixir.Enum.«join_list/2», Elixir.Enum.«join_non_empty_list/3», Erlang.lists.«reverse/1»,
            Erlang.lists.«reverse/2»,
            Erlang.erlang.«iolist_to_binary/1», Lynx.Conversions.iodataBytes]
          exact ByteArray.append_empty
      simp [options, joined, Lynx.Term.Bitstring.binarySegment_aligned, Lynx.Term.Bitstring.append, Except.bind]
      """
    )
  end

  # These functions read graphemes, so Lynx translates the Unicode tables. Lean
  # needs a higher recursion limit for the tables.
  @tag timeout: 300_000
  laws "Strings functions that read graphemes", options: [maxRecDepth: 100_000, maxHeartbeats: 0] do
    prelude("prelude")
    postlude("postlude")
    termination_suffix(&:unicode_util.gc/1, ~LEAN"partial_fixpoint")
    termination_suffix(&:unicode_util.gc_1/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:unicode_util.gc_extend2/3, ~LEAN"partial_fixpoint")
    termination_suffix(&:unicode_util.gc_ext_pict/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:unicode_util.gc_indic/4, ~LEAN"partial_fixpoint")
    termination_suffix(&:unicode_util.gc_h_L/2, ~LEAN"partial_fixpoint")
    termination_suffix(&:unicode_util.gc_h_T/2, ~LEAN"partial_fixpoint")
    termination_suffix(&:unicode_util.gc_h_V/2, ~LEAN"partial_fixpoint")
    termination_suffix(&:unicode_util.cp/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:unicode_util.cp_no_bin/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:unicode_util.cpl_cont/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:unicode_util.cpl_cont2/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:unicode_util.cpl_cont3/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&String.length/2, ~LEAN"partial_fixpoint")
    termination_suffix(&String.byte_size_remaining_at/2, ~LEAN"partial_fixpoint")
    termination_suffix(&String.do_graphemes/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Strings.prefix_size/3, ~LEAN"partial_fixpoint")
    # Erlang/OTP 29.1.3 and later versions use the full Unicode table to find a
    # spacing mark. Lean cannot process that table, because its stack overflows.
    # Thus these laws make no statement about a text that needs the table. For
    # example, an emoji with a skin tone needs it.
    cutoff(&:unicode_util.lookup/1)
    cutoff(IO)
    cutoff(&Enum.take_every_list/3)
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&Enum.predicate_range/5)
    cutoff_impls(String.Chars, except: [BitString])
    cutoff(&Shoddy.Option.invalid!/3)
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Kernel.inspect/2)
    cutoff(&ArgumentError.exception/1)
    cutoff(&KeyError.exception/1)
    cutoff(&Protocol.UndefinedError.exception/1)

    law(truncate_keeps_short_string(text, max),
      requires: String.length(text) <= max and is_binary(Strings.truncate(text, max)),
      ensures: Strings.truncate(text, max) === text,
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [Lynx.apply, «truncate_keeps_short_string:requires/2»,
        «truncate_keeps_short_string:ensures/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Lynx.Except.bind_eq_ok] at returned ⊢
      obtain ⟨size, sized, short, result, made, -⟩ := returned
      have same : result = text := by
        have made := made
        unfold Elixir.Shoddy.Strings.«truncate/2» Elixir.Shoddy.Strings.«truncate/3» at made
        simp only [Lynx.Except.guard_eq, Lynx.Except.tryWith] at made
        repeat' split at made
        all_goals try contradiction
        all_goals simp only [Lynx.Except.bind_eq_ok, sized, Except.ok.injEq] at made
        obtain ⟨_, -, _, rfl, _, compared, picked⟩ := made
        rw [short] at compared
        cases compared
        cases picked
        rfl
      subst same
      exact ⟨_, made, by simp⟩
      """
    )

    # The directory postlude/Graphemes has the proof. The requirement is there
    # because String.length/1 raises for some strings that are not valid UTF-8.
    law(truncate_has_max_graphemes(text, max),
      requires: is_integer(String.length(Strings.truncate(text, max))),
      ensures: String.length(Strings.truncate(text, max)) <= max,
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [Lynx.apply, «truncate_has_max_graphemes:requires/2», «truncate_has_max_graphemes:ensures/2»,
        Lynx.Except.bind_eq_ok] at returned ⊢
      obtain ⟨result, made, size, counted, -⟩ := returned
      exact ⟨result, made, size, counted, Graphemes.truncate_bounded _ _ _ _ _ made counted⟩
      """
    )

    law(truncate_bytes_keeps_short_string(text, max),
      requires: is_binary(text) and is_integer(max) and byte_size(text) <= max,
      ensures: Strings.truncate_bytes(text, max) === text,
      proof: ~LEAN"""
      simp only [«truncate_bytes_keeps_short_string:requires/2», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨string, number⟩, fits⟩ := requires
      obtain ⟨bytes, rfl⟩ := Binaries.of_is_binary string
      cases max <;> simp at number
      simp [Erlang.erlang.«byte_size/1»] at fits
      rename_i most
      have positive : 0 ≤ most := by omega
      simp [«truncate_bytes_keeps_short_string:ensures/2», Elixir.Shoddy.Strings.«truncate_bytes/2»,
        Erlang.erlang.«byte_size/1», fits, positive]
      """
    )

    # The result has max bytes or fewer, and the string starts with it.
    law(truncate_bytes_returns_start(text, max),
      requires: is_binary(Strings.truncate_bytes(text, max)),
      ensures:
        byte_size(Strings.truncate_bytes(text, max)) <= max and
          String.starts_with?(text, Strings.truncate_bytes(text, max)),
      proof: ~LEAN"""
      have bounded (most : Lynx.Term) : ∀ (rest size result : Lynx.Term),
          Elixir.Shoddy.Strings.«prefix_size/3» rest most size = .ok result →
          Erlang.erlang.«=</2» size most = .ok (.atom "true") → Erlang.erlang.«=</2» result most = .ok (.atom "true") := by
        refine Elixir.Shoddy.Strings.«prefix_size/3».fixpoint_induct most
          (fun run => ∀ (rest size result : Lynx.Term), run rest size = .ok result →
            Erlang.erlang.«=</2» size most = .ok (.atom "true") → Erlang.erlang.«=</2» result most = .ok (.atom "true")) ?_ ?_
        · exact Lynx.Except.admissible_returns2 _
        · intro run ih rest size result returned fits
          simp only [Lynx.Except.bind_eq_ok] at returned
          obtain ⟨next, -, returned⟩ := returned
          split at returned
          · rename_i step tail
            simp only [Lynx.Except.guard_eq] at returned
            cases more : Erlang.erlang.«+/2» size step with
            | error =>
              simp only [more, Lynx.Except.tryWith] at returned
              repeat' split at returned
              all_goals first
                | contradiction
                | (cases returned; exact fits)
                | skip
            | ok total =>
              simp only [more, Lynx.Except.tryWith, Lynx.Except.ok_bind] at returned
              cases test : Erlang.erlang.«=</2» total most <;> simp only [test] at returned
              all_goals repeat' split at returned
              all_goals first
                | contradiction
                | (cases returned; exact fits)
                | skip
              exact ih _ _ _ returned (by rw [test]; assumption)
          · cases returned
            exact fits
      simp only [«truncate_bytes_returns_start:requires/2», Lynx.Term.true,
        Lynx.Except.bind_eq_ok] at requires
      obtain ⟨result, made, string⟩ := requires
      obtain ⟨part, rfl⟩ := Binaries.of_is_binary string
      have whole := made
      unfold Elixir.Shoddy.Strings.«truncate_bytes/2» at made
      simp only [Lynx.Except.guard_eq, Lynx.Except.tryWith] at made
      repeat' split at made
      all_goals try contradiction
      rename_i valid
      simp only [Lynx.Except.andAlso_eq_true] at valid
      obtain ⟨text, number, positive⟩ := valid
      obtain ⟨bytes, rfl⟩ := Binaries.of_is_binary text
      cases max <;> simp at number
      rename_i most
      simp only [Lynx.Except.bind_eq_ok] at made
      obtain ⟨_, sized, test, compared, made⟩ := made
      have ends : ∃ size : Nat, size ≤ bytes.size ∧ (size : Int) ≤ most ∧ part = bytes.extract 0 size := by
        split at made
        · simp only [Lynx.Except.bind_eq_ok] at made
          obtain ⟨last, found, made⟩ := made
          have fits := bounded _ _ _ _ found (by simpa using positive)
          cases last <;> simp only [Erlang.erlang.«binary_part/3»] at made <;> try contradiction
          rename_i last
          simp at fits
          repeat' split at made
          all_goals try contradiction
          all_goals cases made
          · exact ⟨0, by omega, by omega, by congr 1; omega⟩
          · exact ⟨last.toNat, by omega, by omega, by congr 1; omega⟩
        · cases made
          cases sized
          exact ⟨part.size, Nat.le_refl _, by simpa using compared, by simp⟩
        · cases made
      obtain ⟨size, inside, small, rfl⟩ := ends
      refine ⟨0, fun depth _ => ?_⟩
      simp [Lynx.apply, «truncate_bytes_returns_start:ensures/2», whole, small,
        Elixir.String.«starts_with?/2», Erlang.erlang.«byte_size/1», Nat.min_eq_left inside, inside,
          Binaries.part_first]
      """
    )

    # By default, mask/2 hides each grapheme of a string with fewer than eight
    # graphemes.
    law(mask_hides_short_string(text),
      requires: length(String.graphemes(text)) < 8 and is_binary(Strings.mask(text)),
      ensures: Strings.mask(text) === String.duplicate("*", length(String.graphemes(text))),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [Lynx.apply, «mask_hides_short_string:requires/1», «mask_hides_short_string:ensures/1»,
        Lynx.Term.true, Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at returned ⊢
      obtain ⟨graphemes, split, size, counted, few, result, made, -⟩ := returned
      refine ⟨_, made, _, split, _, counted, ?_⟩
      unfold Elixir.Shoddy.Strings.«mask/1» Elixir.Shoddy.Strings.«mask/2» at made
      simp only [Lynx.Except.guard_eq, Lynx.Except.tryWith] at made
      repeat' split at made
      all_goals try contradiction
      simp only [Lynx.Except.bind_eq_ok, split, Except.ok.injEq] at made
      obtain ⟨options, valid, first, kept_first, last, kept_last, char, chosen, _, rfl, _, again, shown,
        less, hidden, fewer, masked, copied, total, added, test, compared, picked⟩ := made
      simp [Elixir.Keyword.«validate!/2», Elixir.Keyword.«validate/2», Elixir.Keyword.«validate/5»,
        Elixir.Keyword.«move_pairs!/2»] at valid
      subst valid
      have named (key : String) (value : Lynx.Term) (options : List Lynx.Term)
          (there : Erlang.lists.«keyfind/3» (.atom key) (.integer 1) (.list options) = .ok (.tuple #[.atom key, value])) :
          Elixir.Keyword.«fetch!/2» (.list options) (.atom key) = .ok value := by
        simp [Elixir.Keyword.«fetch!/2», there]
      rw [Elixir.Shoddy.Strings.«count!/2», named "keep_first" (.integer 0) [_, _, _]
        (by simp [Erlang.lists.«keyfind/3»])] at kept_first
      rw [Elixir.Shoddy.Strings.«count!/2», named "keep_last" (.integer 4) [_, _, _]
        (by simp [Erlang.lists.«keyfind/3»])] at kept_last
      rw [Elixir.Shoddy.Strings.«char!/1», named "char" (Binaries.bin ⟨#[42]⟩) [_, _, _]
        (by simp [Erlang.lists.«keyfind/3»])] at chosen
      simp at kept_first kept_last
      subst kept_first kept_last
      have star : char = Binaries.bin ⟨#[42]⟩ := by
        simp only [Lynx.Except.ok_bind, Lynx.Except.bind_eq_ok] at chosen
        obtain ⟨_, -, _, -, _, -, chosen⟩ := chosen
        split at chosen
        · simp [Elixir.Shoddy.Strings.«raise_char!/1», Elixir.Shoddy.Option.«invalid!/3»] at chosen
        · cases chosen
          rfl
        · cases chosen
      subst star
      obtain ⟨elements, rfl, rfl⟩ := Erlang.erlang.«length/1_eq_ok».mp counted
      rw [counted] at again
      cases again
      simp at few less
      subst less
      simp at fewer added
      subst fewer added
      have below : (elements.length : Int) - 4 < 4 := by omega
      simp [below] at compared
      subst compared
      cases picked
      exact ⟨_, copied, by simp⟩
      """
    )

    # The text after the first grapheme does not change.
    law(upcase_first_keeps_rest(text),
      requires: byte_size(Strings.upcase_first(text)) >= 0 and String.next_grapheme(text) !== nil,
      ensures: String.ends_with?(Strings.upcase_first(text), elem(String.next_grapheme(text), 1)),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [Lynx.apply, «upcase_first_keeps_rest:requires/1», «upcase_first_keeps_rest:ensures/1»,
        Lynx.Term.true, Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at returned ⊢
      obtain ⟨result, made, -, -, -, next, stepped, some_next⟩ := returned
      refine ⟨_, made, _, stepped, ?_⟩
      unfold Elixir.Shoddy.Strings.«upcase_first/1» at made
      split at made <;> try contradiction
      simp only [stepped, Lynx.Except.ok_bind] at made
      split at made
      · simp only [Lynx.Except.bind_eq_ok] at made
        obtain ⟨upper, -, joined⟩ := made
        cases first : Lynx.Term.Bitstring.binarySegment upper (.atom "all") 8 <;> simp only [first, Except.bind] at joined
        · contradiction
        split at joined
        · contradiction
        rename_i second
        obtain ⟨a, -, rfl⟩ := Binaries.of_segment first
        obtain ⟨b, rfl, rfl⟩ := Binaries.of_segment second
        simp [Lynx.Term.Bitstring.append] at joined
        subst joined
        refine ⟨Binaries.bin b, rfl, ?_⟩
        have ends (d : Lynx.Dispatcher) (whole part : ByteArray) (fits : part.size ≤ whole.size)
            (same : part = whole.extract (whole.size - part.size) whole.size) :
            Elixir.String.«ends_with?/2» d (Binaries.bin whole) (Binaries.bin part) = .ok (.atom "true") := by
          simp [Elixir.String.«ends_with?/2», Erlang.erlang.«byte_size/1», fits, Binaries.part_last, ← same]
        exact ends _ _ _ (by simp) (by simp [Binaries.joined_last])
      · rw [Erlang.erlang.«=/=/2».eq_def] at some_next
        simp at some_next
      · contradiction
      """
    )
  end

  laws "Numbers.mean/1" do
    cutoff_impls(Enumerable, except: [List])
    cutoff(Range)
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)

    # mean/1 returns the error only for an empty list.
    law(mean_rejects_empty_list(list),
      requires: is_list(list) and Numbers.mean(list) === {:error, :empty},
      ensures: list === [],
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      have returned := returned bound (Nat.le_refl _)
      simp only [Lynx.apply, «mean_rejects_empty_list:requires/1», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at returned
      cases list <;> simp [«mean_rejects_empty_list:ensures/1», Elixir.Shoddy.Numbers.«mean/1»] at returned ⊢
      simp only [Lynx.Except.bind_eq_ok] at returned
      obtain ⟨count, -, mean, -, same⟩ := returned
      simp only [Erlang.erlang.«=:=/2», Lynx.Term.equalExact_eq_decide, decide_eq_true_eq] at same
      rw [Lynx.Term.compareExact_step] at same
      have different : compare "ok" "error" = .gt := by decide
      simp [Lynx.Term.Compare.compareStep, List.compareLex, different] at same
      """
    )

    # For another list, mean/1 returns the sum divided by the length.
    law(mean_divides_sum(list),
      requires: list !== [] and is_float(Enum.sum(list) / length(list)),
      ensures: Numbers.mean(list) === {:ok, Enum.sum(list) / length(list)},
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [Lynx.apply, «mean_divides_sum:requires/1», «mean_divides_sum:ensures/1», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at returned ⊢
      obtain ⟨filled, sum, summed, count, counted, quotient, divided, -⟩ := returned
      refine ⟨.tuple #[.atom "ok", quotient], ?_, sum, summed, count, counted, quotient, divided, by simp⟩
      cases list <;> try (simp [Erlang.erlang.«length/1»] at counted; done)
      · simp [Erlang.erlang.«length/1»] at counted
        rw [Erlang.erlang.«=/=/2».eq_def] at filled
        simp at filled
      · simp [Elixir.Shoddy.Numbers.«mean/1», Elixir.Shoddy.Numbers.«mean_of/2», counted, summed, divided]
      """
    )
  end
end
