defmodule Shoddy.ShoddyLawsTest do
  # The file laws_test.exs tells how a law operates, and why this module is not
  # async.
  use ExUnit.Case, async: false
  use Lynx.Case

  # The result of this function shows that the function under test called it,
  # and it shows the argument of that call.
  def called(value), do: {:called, value}

  def rejects_function_condition(value, condition, fun) do
    Shoddy.then_when(value, condition, fun)
    false
  rescue
    FunctionClauseError -> true
  end

  # Each value is in the list `reject`, and coalesce/2 does not call it.
  def rejected?([], _reject, _call?), do: true

  def rejected?([value | rest], reject, call?) do
    value in reject and not (call? and is_function(value, 0)) and rejected?(rest, reject, call?)
  end

  laws "then_if, then_when and id" do
    law(then_if_keeps_falsy_value(value, fun),
      requires: value in [nil, false] and is_function(fun, 1),
      ensures: Shoddy.then_if(value, fun) === value,
      proof: ~LEAN"""
      simp only [«then_if_keeps_falsy_value:requires/2», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      refine ⟨0, fun depth _ => ?_⟩
      have falsy : value = .atom "nil" ∨ value = .atom "false" := by
        simpa [Classical.or_iff_not_imp_left] using requires.1
      rcases falsy with rfl | rfl <;>
        simp [Lynx.apply, «then_if_keeps_falsy_value:ensures/2», Elixir.Shoddy.«then_if/2», requires.2]
      """
    )

    # then_if/2 is then_if/3 with the value as its own condition.
    law(then_if_tests_value(value),
      ensures: Shoddy.then_if(value, &called/1) === Shoddy.then_if(value, &Shoddy.id/1, &called/1),
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      by_cases no : value = .atom "false" <;> by_cases absent : value = .atom "nil" <;>
        simp [Lynx.apply, «then_if_tests_value:ensures/1», Elixir.Shoddy.«then_if/2»,
          Elixir.Shoddy.«then_if/3», «Elixir.Shoddy:id/1», Elixir.Shoddy.«id/1», «called/1»,
            Erlang.erlang.«is_function/2», no, absent]
      """
    )

    law(then_if_obeys_predicate(value, predicate),
      requires: is_function(predicate, 1) and is_boolean(!predicate.(value)),
      ensures:
        Shoddy.then_if(value, predicate, &called/1) ===
          Shoddy.then_when(value, !!predicate.(value), &called/1),
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound, fun depth deep => ?_⟩
      have returned := returned depth deep
      simp only [Lynx.apply, «then_if_obeys_predicate:requires/2», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at returned
      obtain ⟨unary, _, ⟨result, tested, -⟩, -⟩ := returned
      unfold Erlang.erlang.«is_function/2» at unary
      cases predicate <;> simp at unary
      rename_i arity _
      obtain rfl : arity = 1 := by omega
      by_cases no : result = .atom "false" <;> by_cases absent : result = .atom "nil" <;>
        simp [Lynx.apply, «then_if_obeys_predicate:ensures/2», Elixir.Shoddy.«then_if/3»,
          Elixir.Shoddy.«then_when/3», «called/1», Erlang.erlang.«is_function/2», Erlang.erlang.«not/1»,
            tested, no, absent]
      """
    )

    law(then_if_obeys_predicate_without_argument(value, condition),
      requires: not is_function(condition),
      ensures:
        Shoddy.then_if(value, fn -> condition end, &called/1) ===
          Shoddy.then_when(value, condition, &called/1),
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      have plain : Erlang.erlang.«is_function/1» condition = .ok (.atom "false") := by
        cases condition <;> first
          | rfl
          | simp [«then_if_obeys_predicate_without_argument:requires/2», Erlang.erlang.«not/1»] at requires
      by_cases no : condition = .atom "false" <;> by_cases absent : condition = .atom "nil" <;>
        simp [Lynx.apply, «then_if_obeys_predicate_without_argument:ensures/2», Elixir.Shoddy.«then_if/3»,
          Elixir.Shoddy.«then_when/3», «called/1», «-then_if_obeys_predicate_without_argument:ensures/2-fun-0-/1»,
            Erlang.erlang.«is_function/2», Erlang.erlang.«not/1», plain, no, absent]
      """
    )

    law(then_when_keeps_value_with_id(value, condition),
      requires: not is_function(condition),
      ensures: Shoddy.then_when(value, condition, &Shoddy.id/1) === value,
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      have plain : Erlang.erlang.«is_function/1» condition = .ok (.atom "false") := by
        cases condition <;> first
          | rfl
          | simp [«then_when_keeps_value_with_id:requires/2», Erlang.erlang.«not/1»] at requires
      by_cases no : condition = .atom "false" <;> by_cases absent : condition = .atom "nil" <;>
        simp [Lynx.apply, «then_when_keeps_value_with_id:ensures/2»,
          Elixir.Shoddy.«then_when/3», «Elixir.Shoddy:id/1», Elixir.Shoddy.«id/1»,
            Erlang.erlang.«is_function/2», Erlang.erlang.«not/1», plain, no, absent]
      """
    )

    law(then_when_rejects_function(value, condition, fun),
      requires: is_function(condition),
      ensures: rejects_function_condition(value, condition, fun),
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      simp only [«then_when_rejects_function:requires/3», Lynx.Term.true] at requires
      have raised (d : Lynx.Dispatcher) : Elixir.Shoddy.«then_when/3» d value condition «fun» =
          .error (.error (.atom "function_clause")) := by
        simp [Elixir.Shoddy.«then_when/3», Erlang.erlang.«not/1», Erlang.erlang.«=:=/2», requires]
      simp [Lynx.apply, «then_when_rejects_function:ensures/3», «rejects_function_condition/3», raised,
        Lynx.Exception.classTerm, Lynx.Exception.reason, Erlang.erlang.«map_get/2», Erlang.erlang.«or/2»]
      """
    )
  end

  # A call with valid options does not reach the functions after a cutoff.
  @tag timeout: 300_000
  laws "then_present" do
    cutoff(&Kernel.inspect/2)
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff_impls(String.Chars, except: [BitString])
    cutoff(&Protocol.UndefinedError.exception/1)
    cutoff(&ArgumentError.exception/1)

    law(then_present_returns_default_for_nil(fun, default),
      requires: is_function(fun, 1),
      ensures:
        Shoddy.then_present(nil, fun) === nil and
          Shoddy.then_present(nil, fun, default: default) === default and
          Shoddy.then_present(nil, fun, default_lazy: fn -> default end) === default,
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      simp only [«then_present_returns_default_for_nil:requires/2», Lynx.Term.true] at requires
      have zero : Erlang.erlang.«is_function/2» (.function false "Elixir.Shoddy.ShoddyLawsTest"
          "-then_present_returns_default_for_nil:ensures/2-fun-0-" 0 #[default]) (.integer 0) = .ok (.atom "true") := by
        simp [Erlang.erlang.«is_function/2»]
      simp [Lynx.apply, «then_present_returns_default_for_nil:ensures/2»,
        «-then_present_returns_default_for_nil:ensures/2-fun-0-/1», Elixir.Shoddy.«then_present/2»,
          Elixir.Shoddy.«then_present/3», Elixir.Shoddy.«default_fun!/1», Elixir.Shoddy.«-default_fun!/1-fun-0-/1»,
            Elixir.Shoddy.«-default_fun!/1-fun-1-/0», Elixir.Keyword.«validate!/2», Elixir.Keyword.«validate/2»,
              Elixir.Keyword.«validate/5», Elixir.Keyword.«find_key!/3», Elixir.Keyword.«move_pairs!/2»,
                Elixir.Keyword.«fetch/2», Erlang.lists.«keyfind/3», Erlang.erlang.«=:=/2», requires, zero]
      """
    )

    # The law is true for each function `lazy`, also for one that raises.
    law(then_present_ignores_default_for_value(value, default, lazy),
      requires: value !== nil and is_function(lazy, 0),
      ensures:
        Shoddy.then_present(value, &called/1, default: default) === called(value) and
          Shoddy.then_present(value, &called/1, default_lazy: lazy) === called(value),
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      simp only [«then_present_ignores_default_for_value:requires/3», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨present, zero⟩ := requires
      have some_value : value ≠ .atom "nil" := by
        rintro rfl
        simp [Erlang.erlang.«=/=/2»] at present
      have one : Erlang.erlang.«is_function/2» (.function false "Elixir.Shoddy.ShoddyLawsTest" "called" 1 #[])
          (.integer 1) = .ok (.atom "true") := by
        simp [Erlang.erlang.«is_function/2»]
      simp [Lynx.apply, «then_present_ignores_default_for_value:ensures/3», Elixir.Shoddy.«then_present/3»,
        Elixir.Shoddy.«default_fun!/1», Elixir.Keyword.«validate!/2», Elixir.Keyword.«validate/2»,
          Elixir.Keyword.«validate/5», Elixir.Keyword.«find_key!/3», Elixir.Keyword.«move_pairs!/2»,
            Elixir.Keyword.«fetch/2», Erlang.lists.«keyfind/3», «called/1», Erlang.erlang.«=:=/2»,
              Erlang.erlang.«==/2», some_value, zero, one]
      """
    )
  end

  @tag timeout: 300_000
  laws "coalesce" do
    postlude("shoddy/postlude")
    cutoff(&Kernel.inspect/2)
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff_impls(String.Chars, except: [BitString])
    cutoff(&Protocol.UndefinedError.exception/1)
    cutoff(&ArgumentError.exception/1)
    cutoff(&KeyError.exception/1)
    cutoff(&Shoddy.Option.invalid!/3)

    # The law is true for each list `rest`, also for one with a function that
    # raises.
    law(coalesce_returns_first_accepted(skipped, value, rest, reject, call?),
      requires:
        is_boolean(call?) and is_list(reject) and rejected?(skipped, reject, call?) and
          value not in reject and not (call? and is_function(value, 0)),
      ensures: Shoddy.coalesce(skipped ++ [value | rest], reject: reject, call_functions?: call?) === value,
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
      have returned := returned depth (by omega)
      simp only [Lynx.apply, «coalesce_returns_first_accepted:requires/5», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨⟨⟨⟨boolean, list⟩, skips⟩, kept⟩, test⟩ := returned
      rw [Coalesce.in_list list] at kept
      have plain : Coalesce.Plain «call?» value := by
        split at test
        · exact .inl rfl
        · exact .inr ⟨rfl, Coalesce.of_not test⟩
        · simp at test
      obtain ⟨whole, joined, listed, found⟩ :=
        Coalesce.accepts (depth := depth) (rest := rest) (default := .atom "nil") list skips plain (Coalesce.of_not kept)
      simp [Lynx.apply, «coalesce_returns_first_accepted:ensures/5», joined,
        (Coalesce.starts listed boolean list).1, found]
      """
    )

    law(coalesce_returns_default(values, reject, default, call?),
      requires: is_boolean(call?) and is_list(reject) and rejected?(values, reject, call?),
      ensures: Shoddy.coalesce(values, reject: reject, default: default, call_functions?: call?) === default,
      proof: ~LEAN"""
      obtain ⟨bound, returned⟩ := requires
      refine ⟨bound + 1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
      have returned := returned depth (by omega)
      simp only [Lynx.apply, «coalesce_returns_default:requires/4», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at returned
      obtain ⟨⟨boolean, list⟩, skips⟩ := returned
      obtain ⟨listed, found⟩ := Coalesce.exhausts (depth := depth) (default := default) list skips
      simp [Lynx.apply, «coalesce_returns_default:ensures/4», (Coalesce.starts listed boolean list).2, found]
      """
    )

    # The function does not call the result, even if it is a function.
    law(coalesce_calls_function_one_time(value, rest),
      requires: value !== nil,
      ensures: Shoddy.coalesce([nil, fn -> value end | rest]) === value,
      proof: ~LEAN"""
      refine ⟨1, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩
      have some_value : value ≠ .atom "nil" := by
        rintro rfl
        simp [«coalesce_calls_function_one_time:requires/2», Erlang.erlang.«=/=/2»] at requires
      have called : Elixir.Shoddy.«resolve/2» (Coalesce.dispatcher depth) (.function false "Elixir.Shoddy.ShoddyLawsTest"
          "-coalesce_calls_function_one_time:ensures/2-fun-0-" 0 #[value]) (.atom "true") = .ok value := by
        simp [Elixir.Shoddy.«resolve/2», Erlang.erlang.«is_function/2»,
          «-coalesce_calls_function_one_time:ensures/2-fun-0-/1»]
      have skipped : Erlang.lists.«member/2» (.atom "nil") (.list [.atom "nil"]) = .ok (.atom "true") := by
        show Erlang.lists.«member/2» (.atom "nil") (.cons (.atom "nil") .nil) = _
        simp [Erlang.lists.«member/2»]
      have kept : Erlang.lists.«member/2» value (.list [.atom "nil"]) = .ok (.atom "false") := by
        show Erlang.lists.«member/2» value (.cons (.atom "nil") .nil) = _
        simp [Erlang.lists.«member/2», some_value]
      simp only [Lynx.apply, «coalesce_calls_function_one_time:ensures/2», Lynx.Except.pure_eq_ok,
        Lynx.Except.ok_bind, Coalesce.starts_by_default]
      rw [Coalesce.folds (final := .tuple #[.atom "halted", value]) rfl]
      · exact Erlang.erlang.«=:=/2_self» value
      · rw [Elixir.Enumerable.List.«reduce/3».eq_def]
        simp only [Coalesce.continues (.inr ⟨rfl, rfl⟩) rfl skipped, Lynx.Except.ok_bind]
        rw [Elixir.Enumerable.List.«reduce/3».eq_def]
        simp only [Coalesce.stops called rfl kept, Lynx.Except.ok_bind]
        rw [Elixir.Enumerable.List.«reduce/3».eq_def]
        rfl
      """
    )
  end
end
