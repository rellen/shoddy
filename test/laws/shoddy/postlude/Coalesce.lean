module

public import Elixir.Shoddy.ShoddyLawsTest
public import Erlang.program

public section

namespace Coalesce

open Lynx Elixir.Shoddy Elixir.Shoddy.ShoddyLawsTest

/-- The function that coalesce/2 calls for each value. -/
@[expose, reducible] def step (call reject : Term) : Term :=
  .function false "Elixir.Shoddy" "-first_value/4-fun-0-" 2 #[call, reject]

@[expose, reducible] def dispatcher (depth : Nat) : Dispatcher :=
  Dispatcher.ofTable Erlang.program.fun_table depth

theorem in_list {d : Dispatcher} {value reject : Term} (list : Erlang.erlang.«is_list/1» reject = .ok (.atom "true")) :
    Elixir.Enum.«__in__/2» d value reject = Erlang.lists.«member/2» value reject := by
  simp [Elixir.Enum.«__in__/2», list]

theorem of_not {test : Except Exception Term}
    (negated : (test >>= Erlang.erlang.«not/1») = .ok (.atom "true")) : test = .ok (.atom "false") := by
  simp only [Lynx.Except.bind_eq_ok] at negated
  obtain ⟨answer, asked, negated⟩ := negated
  unfold Erlang.erlang.«not/1» at negated
  split at negated <;> simp_all

/-- coalesce/2 does not call this value. -/
@[expose] def Plain (call value : Term) : Prop :=
  call = .atom "false" ∨ call = .atom "true" ∧ Erlang.erlang.«is_function/2» value (.integer 0) = .ok (.atom "false")

theorem resolved {d : Dispatcher} {call value : Term} (plain : Plain call value) :
    «resolve/2» d value call = .ok value := by
  rcases plain with rfl | ⟨rfl, plain⟩ <;> simp [«resolve/2», *]

theorem stops {depth : Nat} {call reject value result acc : Term}
    (found : «resolve/2» (dispatcher depth) value call = .ok result)
    (list : Erlang.erlang.«is_list/1» reject = .ok (.atom "true"))
    (kept : Erlang.lists.«member/2» result reject = .ok (.atom "false")) :
    (dispatcher (depth + 1)).pure (step call reject) #[value, acc] = .ok (.tuple #[.atom "halt", result]) := by
  simp [«-first_value/4-fun-0-/4», found, in_list list, kept]

theorem continues {depth : Nat} {call reject value acc : Term} (plain : Plain call value)
    (list : Erlang.erlang.«is_list/1» reject = .ok (.atom "true"))
    (skipped : Erlang.lists.«member/2» value reject = .ok (.atom "true")) :
    (dispatcher (depth + 1)).pure (step call reject) #[value, acc] = .ok (.tuple #[.atom "cont", acc]) := by
  simp [«-first_value/4-fun-0-/4», resolved plain, in_list list, skipped]

/-- A list that `rejected?/3` accepts is a proper list, and the fold goes past
each of its values. -/
theorem skips {d : Dispatcher} {depth : Nat} {call reject values : Term}
    (list : Erlang.erlang.«is_list/1» reject = .ok (.atom "true"))
    (accepted : «rejected?/3» d values reject call = .ok (.atom "true")) :
    ∃ elements, values = Term.list elements ∧ ∀ tail acc,
      Elixir.Enumerable.List.«reduce/3» (dispatcher (depth + 1)) (elements.foldr .cons tail)
          (.tuple #[.atom "cont", acc]) (step call reject) =
        Elixir.Enumerable.List.«reduce/3» (dispatcher (depth + 1)) tail
          (.tuple #[.atom "cont", acc]) (step call reject) := by
  induction values using Lynx.Term.induct <;> rw [«rejected?/3».eq_def] at accepted
  case nil => exact ⟨[], rfl, fun _ _ => rfl⟩
  case cons head tail _ ih =>
    simp only [Lynx.Except.andAlso_eq_true, in_list list] at accepted
    obtain ⟨⟨skipped, test⟩, rest⟩ := accepted
    have plain : Plain call head := by
      split at test
      · exact .inl rfl
      · exact .inr ⟨rfl, of_not test⟩
      · simp at test
    obtain ⟨elements, rfl, passes⟩ := ih rest
    refine ⟨head :: elements, rfl, fun tail acc => ?_⟩
    simp only [List.foldr_cons]
    rw [Elixir.Enumerable.List.«reduce/3».eq_def]
    simp only [continues plain list skipped, Lynx.Except.ok_bind, passes]
  all_goals simp at accepted

/-- With valid options, coalesce/2 calls first_value/4. -/
theorem starts {d : Dispatcher} {values call reject : Term}
    (list : Erlang.erlang.«is_list/1» values = .ok (.atom "true"))
    (boolean : Erlang.erlang.«is_boolean/1» call = .ok (.atom "true"))
    (rejects : Erlang.erlang.«is_list/1» reject = .ok (.atom "true")) :
    «coalesce/2» d values (.list [.tuple #[.atom "reject", reject], .tuple #[.atom "call_functions?", call]]) =
        «first_value/4» d values call reject (.atom "nil") ∧
      ∀ default, «coalesce/2» d values (.list [.tuple #[.atom "reject", reject], .tuple #[.atom "default", default],
          .tuple #[.atom "call_functions?", call]]) = «first_value/4» d values call reject default := by
  constructor <;> intros <;> simp [«coalesce/2», «boolean_option!/2», «list_option!/2», Elixir.Keyword.«validate!/2»,
    Elixir.Keyword.«validate/2», Elixir.Keyword.«validate/5», Elixir.Keyword.«find_key!/3»,
      Elixir.Keyword.«move_pairs!/2», Elixir.Keyword.«fetch!/2», Erlang.lists.«keyfind/3»,
        Erlang.erlang.«=:=/2», list, boolean, rejects]

theorem starts_by_default {d : Dispatcher} {head tail : Term} :
    «coalesce/1» d (.cons head tail) =
      «first_value/4» d (.cons head tail) (.atom "true") (.list [.atom "nil"]) (.atom "nil") := by
  simp [«coalesce/1», «coalesce/2», «boolean_option!/2», «list_option!/2», Elixir.Keyword.«validate!/2»,
    Elixir.Keyword.«validate/2», Elixir.Keyword.«validate/5», Elixir.Keyword.«move_pairs!/2»,
      Elixir.Keyword.«fetch!/2», Erlang.lists.«keyfind/3», Erlang.erlang.«=:=/2»]

theorem folds {d : Dispatcher} {values call reject default final : Term}
    (list : Erlang.erlang.«is_list/1» values = .ok (.atom "true"))
    (folded : Elixir.Enumerable.List.«reduce/3» d values (.tuple #[.atom "cont", default]) (step call reject) =
      .ok final) :
    «first_value/4» d values call reject default = Erlang.erlang.«element/2» (.integer 2) final := by
  have found : Elixir.Enumerable.«impl_for!/1» values = .ok (.atom "Elixir.Enumerable.List") := by
    cases values <;> simp at list <;> rfl
  simp [«first_value/4», Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», found, folded]

theorem accepts {d : Dispatcher} {depth : Nat} {call reject skipped value rest default : Term}
    (list : Erlang.erlang.«is_list/1» reject = .ok (.atom "true"))
    (accepted : «rejected?/3» d skipped reject call = .ok (.atom "true")) (plain : Plain call value)
    (kept : Erlang.lists.«member/2» value reject = .ok (.atom "false")) :
    ∃ whole, Erlang.erlang.«++/2» skipped (.cons value rest) = .ok whole ∧
      Erlang.erlang.«is_list/1» whole = .ok (.atom "true") ∧
      «first_value/4» (dispatcher (depth + 1)) whole call reject default = .ok value := by
  obtain ⟨elements, rfl, passes⟩ := skips (depth := depth) list accepted
  have listed : Erlang.erlang.«is_list/1» (elements.foldr .cons (.cons value rest)) = .ok (.atom "true") := by
    cases elements <;> rfl
  refine ⟨_, Erlang.erlang.«++/2_list» _ _, listed, ?_⟩
  rw [folds (final := .tuple #[.atom "halted", value]) listed]
  · rfl
  · rw [passes, Elixir.Enumerable.List.«reduce/3».eq_def]
    simp only [stops (resolved plain) list kept, Lynx.Except.ok_bind]
    rw [Elixir.Enumerable.List.«reduce/3».eq_def]
    rfl

theorem as_foldr (elements : List Term) : Term.list elements = elements.foldr .cons .nil := by
  induction elements <;> simp_all

theorem exhausts {d : Dispatcher} {depth : Nat} {call reject values default : Term}
    (list : Erlang.erlang.«is_list/1» reject = .ok (.atom "true"))
    (accepted : «rejected?/3» d values reject call = .ok (.atom "true")) :
    Erlang.erlang.«is_list/1» values = .ok (.atom "true") ∧
      «first_value/4» (dispatcher (depth + 1)) values call reject default = .ok default := by
  obtain ⟨elements, rfl, passes⟩ := skips (depth := depth) list accepted
  refine ⟨by simp, ?_⟩
  rw [folds (final := .tuple #[.atom "done", default]) (by simp)]
  · rfl
  · rw [as_foldr, passes]
    rw [Elixir.Enumerable.List.«reduce/3».eq_def]
    rfl

end Coalesce
