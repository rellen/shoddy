defmodule Shoddy.ResultLawsTest do
  # The file laws_test.exs tells how a law operates, and why this module is not
  # async.
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Shoddy.Result

  def result?(value), do: Result.ok?(value) or Result.error?(value)

  def passes_ok_steps(error, fun) do
    Result.map_ok(error, fun) === error and Result.then_ok(error, fun) === error and
      Result.then_keep(error, fun) === error and Result.tap_ok(error, fun) === error
  end

  def passes_error_steps(ok, fun) do
    Result.map_error(ok, fun) === ok and Result.recover(ok, fun) === ok and Result.tap_error(ok, fun) === ok
  end

  laws "Result functions for one result" do
    postlude("result/results")

    termination_suffix(&Result.ensure/3, ~LEAN"""
    termination_by (match _1 with | .function _ _ _ 0 _ => 1 | _ => 0)
    decreasing_by
      rename_i passed same
      cases same
      cases «_v_predicate@1» <;> simp [Erlang.erlang.«is_function/2», Lynx.Except.guardPassed] at passed
      split at passed <;> simp_all
    """)

    cutoff(&ArgumentError.exception/1)
    cutoff(&Kernel.inspect/2)
    cutoff(&Exception.message/1)

    law(ok_excludes_error(value),
      ensures: not (Result.ok?(value) and Result.error?(value)),
      proof: ~LEAN"""
      open Elixir.Shoddy.Result in
      rcases Results.ok_or_not value with (rfl | ⟨inner, rfl⟩) | failed
      case inr => simp [«ok_excludes_error:ensures/1», failed]
      all_goals simp [Erlang.erlang.«not/1», «ok_excludes_error:ensures/1», «ok?/1», «error?/1», Erlang.erlang.«==/2»,
        Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2»]
      """
    )

    law(flatten_removes_ok(result),
      requires: result?(result),
      ensures: Result.flatten({:ok, result}) === result,
      proof: ~LEAN"""
      open Erlang.erlang Elixir.Shoddy.Result in
      rcases Results.of_result requires with (rfl | ⟨value, rfl⟩) | (rfl | ⟨reason, rfl⟩) <;>
        simp [«flatten_removes_ok:ensures/1», «flatten/1», «==/2», «tuple_size/1», «element/2»]
      """
    )

    law(normalize_keeps_data(tag, first, second),
      requires: tag in [:ok, :error],
      ensures: Result.normalize({tag, first, second}) === {tag, {first, second}},
      proof: ~LEAN"""
      have known : tag = .atom "ok" ∨ tag = .atom "error" := by
        simpa [«normalize_keeps_data:requires/3», Classical.or_iff_not_imp_left] using requires
      rcases known with rfl | rfl <;>
        simp [«normalize_keeps_data:ensures/3», Elixir.Shoddy.Result.«normalize/1»]
      """
    )

    law(normalize_keeps_result(result),
      requires: result?(result),
      ensures: Result.normalize(result) === result,
      proof: ~LEAN"""
      open Erlang.erlang Elixir.Shoddy.Result in
      rcases Results.of_result requires with (rfl | ⟨value, rfl⟩) | (rfl | ⟨reason, rfl⟩) <;>
        simp [«normalize_keeps_result:ensures/1», «normalize/1», «==/2», «tuple_size/1», «element/2»]
      """
    )

    law(from_nil_keeps_value(value, reason),
      ensures: Result.unwrap(Result.from_nil(value, reason), nil) === value,
      proof: ~LEAN"""
      simp only [«from_nil_keeps_value:ensures/2», Elixir.Shoddy.Result.«from_nil/2»]
      split <;> simp [Elixir.Shoddy.Result.«unwrap/2»]
      """
    )

    law(ignore_removes_only_value(result),
      requires: result?(result),
      ensures: Result.ignore(result) === Result.then_ok(result, fn _value -> :ok end),
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      open Elixir.Shoddy.Result in
      rcases Results.of_result requires with (rfl | ⟨value, rfl⟩) | (rfl | ⟨reason, rfl⟩) <;>
        simp [«ignore_removes_only_value:ensures/1», «-ignore_removes_only_value:ensures/1-fun-0-/1»,
          «ignore/1», «then_ok/2», Erlang.erlang.«is_function/2»]
      """
    )

    law(ok_if_agrees_with_ensure(condition, value, reason),
      requires: not is_function(reason, 0),
      ensures: Result.ok_if(condition, reason) === Result.ignore(Result.ensure(value, fn -> condition end, reason)),
      proof: ~LEAN"""
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have plain : Erlang.erlang.«is_function/2» reason (.integer 0) = .ok (.atom "false") := by
        unfold «ok_if_agrees_with_ensure:requires/3» at requires
        cases reason <;> simp [Erlang.erlang.«is_function/2»] at requires ⊢
        split at requires <;> simp_all [Erlang.erlang.«not/1»]
      have called (module name : String) (captures : Array Lynx.Term) :
          Erlang.erlang.«is_function/2» (.function false module name 1 captures) (.integer 0) = .ok (.atom "false") ∧
            Erlang.erlang.«is_function/2» (.function false module name 1 captures) (.integer 1) = .ok Lynx.Term.true := by
        simp [Erlang.erlang.«is_function/2»]
      have wrapped (d : Lynx.Dispatcher) (module name : String) (captures : Array Lynx.Term) :
          Elixir.Shoddy.Result.«ensure/3» d value (.function false module name 0 captures) reason =
            Elixir.Shoddy.Result.«ensure/3» d value
              (.function false "Elixir.Shoddy.Result" "-ensure/3-fun-0-" 1 #[.function false module name 0 captures])
              reason := by
        rw [Elixir.Shoddy.Result.«ensure/3»]
        simp [Erlang.erlang.«is_function/2»]
      simp only [Lynx.apply, «ok_if_agrees_with_ensure:ensures/3», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
        wrapped]
      rw [Elixir.Shoddy.Result.«ensure/3»]
      by_cases falsy : condition = .atom "nil" ∨ condition = .atom "false"
      · rcases falsy with rfl | rfl <;>
          simp [«-ok_if_agrees_with_ensure:ensures/3-fun-0-/1», Elixir.Shoddy.Result.«ok_if/2», Elixir.Shoddy.Result.«-ensure/3-fun-0-/2», Elixir.Shoddy.Result.«ignore/1»,
            Erlang.erlang.«=:=/2», plain, called]
      · rw [not_or] at falsy
        simp [«-ok_if_agrees_with_ensure:ensures/3-fun-0-/1», Elixir.Shoddy.Result.«ok_if/2», Elixir.Shoddy.Result.«-ensure/3-fun-0-/2», Elixir.Shoddy.Result.«ignore/1»,
            Erlang.erlang.«=:=/2», called, falsy]
      """
    )

    law(from_errors_keeps_errors(errors, fun),
      requires: is_list(errors) and errors !== [] and is_function(fun, 0),
      ensures: Result.from_errors(errors, fun) === {:error, errors},
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      simp only [«from_errors_keeps_errors:requires/2», Erlang.erlang.«=/=/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨list, some_error⟩, function⟩ := requires
      cases errors <;> simp at list some_error
      simp [«from_errors_keeps_errors:ensures/2», Elixir.Shoddy.Result.«from_errors/2», function]
      """
    )

    law(unwrap_functions_agree(result, default, message),
      requires: Result.ok?(result) and is_binary(message),
      ensures:
        Result.unwrap!(result) === Result.unwrap(result, default) and
          Result.unwrap!(result, message) === Result.unwrap(result, default),
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      simp only [«unwrap_functions_agree:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨ok, binary⟩ := requires
      open Elixir.Shoddy.Result in
      rcases Results.of_ok ok with rfl | ⟨value, rfl⟩ <;>
        simp [«unwrap_functions_agree:ensures/3», «unwrap!/1», «unwrap!/2», «unwrap/2», binary]
      """
    )

    law(unwrap_lazy_agrees_with_unwrap(result, default),
      requires: result?(result),
      ensures: Result.unwrap_lazy(result, fn -> default end) === Result.unwrap(result, default),
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      open Elixir.Shoddy.Result in
      rcases Results.of_result requires with (rfl | ⟨value, rfl⟩) | (rfl | ⟨reason, rfl⟩) <;>
        simp [«unwrap_lazy_agrees_with_unwrap:ensures/2», «-unwrap_lazy_agrees_with_unwrap:ensures/2-fun-0-/1»,
          «unwrap_lazy/2», «unwrap/2», Erlang.erlang.«is_function/2»]
      """
    )

    law(recover_gives_default(result, default),
      requires: result?(result),
      ensures:
        Result.unwrap!(Result.recover(result, fn _error -> {:ok, default} end)) === Result.unwrap(result, default),
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      open Erlang.erlang Elixir.Shoddy.Result in
      rcases Results.of_result requires with (rfl | ⟨value, rfl⟩) | (rfl | ⟨reason, rfl⟩) <;>
        simp [«recover_gives_default:ensures/2», «-recover_gives_default:ensures/2-fun-0-/2»,
          «recover/2», «unwrap!/1», «unwrap/2», «is_function/2», «==/2», «tuple_size/1», «element/2», «=:=/2»]
      """
    )

    # `fun` can be a function that raises, because no step calls it.
    law(error_passes_ok_steps(error, fun),
      requires: Result.error?(error) and is_function(fun, 1),
      ensures: passes_ok_steps(error, fun),
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      simp only [«error_passes_ok_steps:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨failed, function⟩ := requires
      open Elixir.Shoddy.Result in
      rcases Results.of_error failed with rfl | ⟨reason, rfl⟩ <;>
        simp [«error_passes_ok_steps:ensures/2», «passes_ok_steps/2», function, «map_ok/2», «then_ok/2»,
          «then_keep/2», «tap_ok/2»]
      """
    )

    law(ok_passes_error_steps(ok, fun),
      requires: Result.ok?(ok) and is_function(fun, 1),
      ensures: passes_error_steps(ok, fun),
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      simp only [«ok_passes_error_steps:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨succeeded, function⟩ := requires
      open Elixir.Shoddy.Result in
      rcases Results.of_ok succeeded with rfl | ⟨value, rfl⟩ <;>
        simp [«ok_passes_error_steps:ensures/2», «passes_error_steps/2», function, «map_error/2», «recover/2»,
          «tap_error/2»]
      """
    )

    law(then_keep_keeps_value(value, step),
      requires: result?(step),
      ensures: Result.then_keep({:ok, value}, fn _value -> step end) === Result.after_ok(step, fn -> {:ok, value} end),
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      open Erlang.erlang Elixir.Shoddy.Result in
      rcases Results.of_result requires with (rfl | ⟨value, rfl⟩) | (rfl | ⟨reason, rfl⟩) <;>
        simp [«then_keep_keeps_value:ensures/2», «-then_keep_keeps_value:ensures/2-fun-0-/1»,
          «-then_keep_keeps_value:ensures/2-fun-1-/2», «then_keep/2», «after_ok/2», «is_function/2», «==/2»,
          «tuple_size/1», «element/2», «=:=/2»]
      """
    )

    law(tap_ignores_return_value(result, returned),
      requires: result?(result),
      ensures:
        Result.tap_ok(result, fn _value -> returned end) === result and
          Result.tap_error(result, fn _reason -> returned end) === result,
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      open Elixir.Shoddy.Result in
      rcases Results.of_result requires with (rfl | ⟨value, rfl⟩) | (rfl | ⟨reason, rfl⟩) <;>
        simp [«tap_ignores_return_value:ensures/2», «-tap_ignores_return_value:ensures/2-fun-0-/2»,
          «-tap_ignores_return_value:ensures/2-fun-1-/2», «tap_ok/2», «tap_error/2», Erlang.erlang.«is_function/2»]
      """
    )
  end

  def collect_all(results) do
    reasons = for result <- results, Result.error?(result), do: reason(result)
    if reasons == [], do: Result.collect(results), else: {:error, reasons}
  end

  defp reason({:error, reason}), do: reason
  defp reason(:error), do: nil

  laws "Result functions for lists" do
    postlude(["result/results", "result/lists"])

    cutoff_impls(Enumerable, except: [List])
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&Enum.predicate_range/5)
    cutoff(&ArgumentError.exception/1)
    cutoff(&Kernel.inspect/2)
    cutoff(&Shoddy.Option.invalid!/3)
    cutoff(&KeyError.exception/1)
    cutoff(&Protocol.UndefinedError.exception/1)

    # The function `length/1` accepts only a proper list.
    law(collect_keeps_values(values),
      requires: length(values) > -1,
      ensures: Result.collect(Enum.map(values, &{:ok, &1})) === {:ok, values},
      proof: ~LEAN"""
      obtain ⟨elements, rfl⟩ := Results.of_length requires
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have read := Results.mapped (d := Results.dispatcher (depth + 1))
        (step := .function false "Elixir.Shoddy.ResultLawsTest" "-collect_keeps_values:ensures/1-fun-0-" 1 #[])
        (next := fun value => .tuple #[.atom "ok", value]) rfl
        (by simp [«-collect_keeps_values:ensures/1-fun-0-/1»]) elements
      have collected := Results.collect_values (depth := depth)
        (results := elements.map fun value => .tuple #[.atom "ok", value]) (by simp [Results.IsOk])
      simp [Results.value, Function.comp_def] at collected
      simp [«collect_keeps_values:ensures/1», read, collected]
      """
    )

    law(collect_returns_first_error(values, error, rest),
      requires: length(values) > -1 and Result.error?(error),
      ensures: Result.collect(Enum.map(values, &{:ok, &1}) ++ [error | rest]) === error,
      proof: ~LEAN"""
      simp only [«collect_returns_first_error:requires/3», Lynx.Except.bind_eq_ok, Lynx.Term.true] at requires
      obtain ⟨size, counted, requires⟩ := requires
      rw [Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨elements, rfl, -⟩ := Erlang.erlang.«length/1_eq_ok».mp counted
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have read := Results.mapped (d := Results.dispatcher (depth + 1))
        (step := .function false "Elixir.Shoddy.ResultLawsTest" "-collect_returns_first_error:ensures/3-fun-0-" 1 #[])
        (next := fun value => .tuple #[.atom "ok", value]) rfl
        (by simp [«-collect_returns_first_error:ensures/3-fun-0-/1»]) elements
      have collected := Results.collect_error (depth := depth) rest
        (before := elements.map fun value => .tuple #[.atom "ok", value]) (by simp [Results.IsOk])
        (Results.of_error requires.2)
      simp only [Lynx.apply, «collect_returns_first_error:ensures/3», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
        read, Erlang.erlang.«++/2_list», collected, Erlang.erlang.«=:=/2_self»]
      """
    )

    law(collect_skips_errors(results),
      requires: is_list(results) and Enum.all?(results, &result?/1),
      ensures: Result.collect(results, on_error: :skip) === Result.collect(Enum.filter(results, &Result.ok?/1)),
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      obtain ⟨elements, rfl, each⟩ := Results.of_all (requires bound (Nat.le_refl _))
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have collected := Results.collect_values (depth := depth) (results := elements.filter Results.passed)
        fun result member => Results.of_passed (List.mem_filter.mp member).2
      simp only [Lynx.apply, «collect_skips_errors:ensures/1», Results.skipped elements each,
        Results.filtered elements each, collected, Lynx.Except.ok_bind, Erlang.erlang.«=:=/2_self»]
      """
    )

    law(collect_accumulates_each_reason(results),
      requires: is_list(results) and Enum.all?(results, &result?/1),
      ensures: Result.collect(results, on_error: :accumulate) === collect_all(results),
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      obtain ⟨elements, rfl, each⟩ := Results.of_all (requires bound (Nat.le_refl _))
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      rw [Lynx.apply, «collect_accumulates_each_reason:ensures/1», Results.accumulate elements each,
        Results.all_reasons elements each]
      simp
      """
    )

    law(traverse_agrees_with_collect(results),
      requires: is_list(results) and Enum.all?(results, &result?/1),
      ensures:
        Result.traverse(results, & &1) === Result.collect(results) and
          Result.each_ok(results, & &1) === Result.ignore(Result.collect(results)),
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      obtain ⟨elements, rfl, each⟩ := Results.of_all (requires bound (Nat.le_refl _))
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have first (result : Lynx.Term) : (Results.dispatcher depth).pure
          (.function false "Elixir.Shoddy.ResultLawsTest" "-traverse_agrees_with_collect:ensures/1-fun-0-" 1 #[])
          #[result] = .ok result := by simp [«-traverse_agrees_with_collect:ensures/1-fun-0-/1»]
      have second (result : Lynx.Term) : (Results.dispatcher depth).pure
          (.function false "Elixir.Shoddy.ResultLawsTest" "-traverse_agrees_with_collect:ensures/1-fun-1-" 1 #[])
          #[result] = .ok result := by simp [«-traverse_agrees_with_collect:ensures/1-fun-1-/1»]
      rcases Results.first_split each with all | ⟨before, error, rest, rfl, all, failed⟩
      · simp [«traverse_agrees_with_collect:ensures/1», Results.traverse_values rfl first all,
          Results.collect_values all, Results.each_values rfl second all, Elixir.Shoddy.Result.«ignore/1»]
      · have ignored : Elixir.Shoddy.Result.«ignore/1» error = .ok error := by
          rcases failed with rfl | ⟨reason, rfl⟩ <;> simp [Elixir.Shoddy.Result.«ignore/1»]
        simp only [Results.joined]
        simp [«traverse_agrees_with_collect:ensures/1», Results.traverse_error rfl first _ all failed,
          Results.collect_error _ all failed, Results.each_error rfl second _ all failed, ignored]
      """
    )

    # `fun` can raise, or return a term that is not a result. The law is about a call that returns a result.
    law(reduce_ok_joins(first, second, acc, fun),
      requires: length(first) > -1 and is_list(second) and result?(Result.reduce_ok(first ++ second, acc, fun)),
      ensures: Result.reduce_ok(first ++ second, acc, fun) === reduce_both(first, second, acc, fun),
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      refine ⟨bound + 1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 bound) deep)
      have returned := requires (depth + 1) (by omega)
      simp only [Lynx.apply, «reduce_ok_joins:requires/4», Lynx.Except.bind_eq_ok, Lynx.Term.true] at returned
      obtain ⟨size, counted, returned⟩ := returned
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at returned
      obtain ⟨elements, rfl, -⟩ := Erlang.erlang.«length/1_eq_ok».mp counted
      obtain ⟨⟨-, listed⟩, _, appended, result, made, -⟩ := returned
      rw [Erlang.erlang.«++/2_list»] at appended
      cases appended
      have both := Results.reduce_ok_joined listed made
      simp only [Lynx.apply, «reduce_ok_joins:ensures/4», Erlang.erlang.«++/2_list», Lynx.Except.ok_bind, made,
        both, Erlang.erlang.«=:=/2_self»]
      """
    )

    law(find_error_finds_element(values, bad),
      requires: length(values) > -1,
      ensures: Result.find_error(values, &(&1 === bad), & &1) === if(bad in values, do: {:error, bad}, else: :ok),
      proof: ~LEAN"""
      obtain ⟨elements, rfl⟩ := Results.of_length requires
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      have test (element : Lynx.Term) : (Results.dispatcher depth).pure
          (.function false "Elixir.Shoddy.ResultLawsTest" "-find_error_finds_element:ensures/2-fun-1-" 1 #[bad])
          #[element] = Erlang.erlang.«=:=/2» element bad := by
        simp [«-find_error_finds_element:ensures/2-fun-1-/2»]
      have reason (element : Lynx.Term) : (Results.dispatcher depth).pure
          (.function false "Elixir.Shoddy.ResultLawsTest" "-find_error_finds_element:ensures/2-fun-0-" 1 #[])
          #[element] = .ok element := by simp [«-find_error_finds_element:ensures/2-fun-0-/1»]
      have good (element : Lynx.Term) (canonical : Lynx.Term.Canonical element) (other : element ≠ bad) :
          ¬ Lynx.Term.compareExact (Lynx.Term.fuel element bad) element bad = .eq :=
        fun same => other (Lynx.Term.eq_of_canonical canonical canonical_bad same)
      have canonical := Results.canonical_elements canonical_values
      rcases Results.first_split (elements := elements) (good := (· ≠ bad)) (bad := (· = bad))
        (fun element _ => (Classical.em _).symm) with all | ⟨before, first, rest, rfl, all, same⟩
      · have found := Results.find_none (depth := depth) (by rfl) (elements := elements)
          (reason := .function false "Elixir.Shoddy.ResultLawsTest" "-find_error_finds_element:ensures/2-fun-0-" 1 #[]) (by rfl)
          (fun element member => (test element).trans
            (by simp [Erlang.erlang.«=:=/2», good element (canonical element member) (all element member)]))
        have absent : ¬ ∃ element ∈ elements,
            Lynx.Term.compareExact (Lynx.Term.fuel element bad) element bad = .eq :=
          fun ⟨element, member, same⟩ => good element (canonical element member) (all element member) same
        simp [«find_error_finds_element:ensures/2», found, Elixir.Enum.«__in__/2», absent]
      · subst same
        have found := Results.find_first (depth := depth) (before := before) (rest := rest) (by rfl) (by rfl)
          (fun element member => (test element).trans (by
            simp [Erlang.erlang.«=:=/2», good element (canonical element (by simp [member])) (all element member)]))
          ((test _).trans (Erlang.erlang.«=:=/2_self» _)) (reason _)
        have present : Erlang.lists.«member/2» first (.list (before ++ first :: rest)) = .ok Lynx.Term.true := by
          rw [Erlang.lists.«member/2_list», ite_eq_left ⟨first, by simp, by simp⟩]
        simp [«find_error_finds_element:ensures/2», found, Elixir.Enum.«__in__/2», present]
      """
    )
  end

  def reduce_both(first, second, acc, fun) do
    case Result.reduce_ok(first, acc, fun) do
      {:ok, acc} -> Result.reduce_ok(second, acc, fun)
      error -> error
    end
  end

  def expected_entry({:ok, _values}, results, key) do
    Result.map_ok(Map.fetch(results, key), &Result.unwrap!/1)
  end

  def expected_entry({:error, _reasons}, results, key) do
    case results do
      %{^key => {:error, reason}} -> {:ok, reason}
      %{^key => :error} -> {:ok, nil}
      _no_error -> :error
    end
  end

  def collected_entry?({_tag, entries} = collected, results, key) do
    Map.fetch(entries, key) === expected_entry(collected, results, key)
  end

  laws "Result.collect_map/1" do
    postlude(["result/results", "result/maps"])
    cutoff_impls(Enumerable, except: [Map])
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&Enum.predicate_range/5)
    cutoff(&ArgumentError.exception/1)
    cutoff(&Kernel.inspect/2)

    law(collect_map_keeps_each_entry(results, key),
      requires: is_map(results) and not is_struct(results) and Enum.all?(Map.values(results), &result?/1),
      ensures: collected_entry?(Result.collect_map(results), results, key),
      proof: ~LEAN"""
      refine ⟨2, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ smaller, depth = smaller + 2 := ⟨depth - 2, by omega⟩
      obtain ⟨enough, requires⟩ := requires
      obtain ⟨entries, rfl, plain, known⟩ := Results.of_requires (requires enough (Nat.le_refl _))
      exact Results.collected_map plain known key
      """
    )
  end

  laws "Result.attempt/2" do
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&Enum.predicate_range/5)
    cutoff(&ArgumentError.exception/1)
    cutoff(&Kernel.inspect/2)
    cutoff(&Shoddy.Option.invalid!/3)
    cutoff(&KeyError.exception/1)
    cutoff(&Protocol.UndefinedError.exception/1)
    cutoff(&Code.ensure_loaded?/1)
    cutoff(&Exception.normalize/3)

    law(attempt_returns_exit(reason),
      ensures: Result.attempt(fn -> exit(reason) end, catch: [:exit]) === {:error, {:exit, reason}},
      proof: ~LEAN"""
      refine ⟨3, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ smaller, depth = smaller + 3 := ⟨depth - 3, by omega⟩
      simp [«attempt_returns_exit:ensures/1», «-attempt_returns_exit:ensures/1-fun-0-/1»,
        Elixir.Shoddy.Result.«attempt/2», Elixir.Shoddy.Result.«attempt_options!/1»,
        Elixir.Shoddy.Result.«exceptions!/1», Elixir.Shoddy.Result.«classes!/1»,
        Elixir.Shoddy.Result.«-classes!/1-fun-0-/1», Elixir.Keyword.«validate!/2», Elixir.Keyword.«validate/2»,
        Elixir.Keyword.«validate/5», Elixir.Keyword.«move_pairs!/2», Elixir.Keyword.«find_key!/3»,
        Elixir.Keyword.«fetch!/2», Erlang.lists.«keyfind/3», Elixir.Enum.«each/2», Elixir.Enum.«all?/2»,
        Elixir.Enum.«predicate_list/3», Elixir.Enum.«__in__/2», Lynx.Exception.classTerm, Lynx.Exception.reason,
        Erlang.erlang.«is_function/2», Erlang.erlang.«=:=/2», Erlang.erlang.«==/2»,
        Elixir.Enum.«-each/2-lists^foreach/1-/2», Erlang.lists.«member/2»]
      """
    )
  end
end
