module

public import Lynx
public import Elixir.Shoddy.Result

public section

namespace Results

open Lynx Elixir.Shoddy.Result Erlang.erlang

theorem ok_or_not (value : Term) :
    (value = .atom "ok" ∨ ∃ inner, value = .tuple #[.atom "ok", inner]) ∨
      «ok?/1» value = .ok (.atom "false") := by
  cases value with
  | tuple elements =>
    obtain ⟨list⟩ := elements
    rcases list with _ | ⟨tag, _ | ⟨inner, _ | ⟨more, rest⟩⟩⟩
    case cons.cons.cons =>
      have long : ¬ (rest.length : Int) + 1 + 1 + 1 = 2 := by omega
      simp [«ok?/1», «==/2», «tuple_size/1», long]
    case cons.cons.nil =>
      by_cases same : tag = .atom "ok" <;>
        simp [«ok?/1», «==/2», «tuple_size/1», «element/2», same]
    all_goals simp [«ok?/1», «==/2», «tuple_size/1»]
  | atom name => by_cases same : name = "ok" <;> simp [«ok?/1», «==/2», same]
  | _ => simp [«ok?/1», «==/2»]

theorem error_or_not (value : Term) :
    (value = .atom "error" ∨ ∃ reason, value = .tuple #[.atom "error", reason]) ∨
      «error?/1» value = .ok (.atom "false") := by
  cases value with
  | tuple elements =>
    obtain ⟨list⟩ := elements
    rcases list with _ | ⟨tag, _ | ⟨inner, _ | ⟨more, rest⟩⟩⟩
    case cons.cons.cons =>
      have long : ¬ (rest.length : Int) + 1 + 1 + 1 = 2 := by omega
      simp [«error?/1», «==/2», «tuple_size/1», long]
    case cons.cons.nil =>
      by_cases same : tag = .atom "error" <;>
        simp [«error?/1», «==/2», «tuple_size/1», «element/2», same]
    all_goals simp [«error?/1», «==/2», «tuple_size/1»]
  | atom name => by_cases same : name = "error" <;> simp [«error?/1», «==/2», same]
  | _ => simp [«error?/1», «==/2»]

theorem of_ok {result : Term} (test : «ok?/1» result = .ok (.atom "true")) :
    result = .atom "ok" ∨ ∃ value, result = .tuple #[.atom "ok", value] :=
  (ok_or_not result).resolve_right fun failed => by simp [failed] at test

theorem of_error {result : Term} (test : «error?/1» result = .ok (.atom "true")) :
    result = .atom "error" ∨ ∃ reason, result = .tuple #[.atom "error", reason] :=
  (error_or_not result).resolve_right fun failed => by simp [failed] at test

theorem of_result {result : Term}
    (test : Except.orElse («ok?/1» result) («error?/1» result) true = .ok (.atom "true")) :
    (result = .atom "ok" ∨ ∃ value, result = .tuple #[.atom "ok", value]) ∨
      (result = .atom "error" ∨ ∃ reason, result = .tuple #[.atom "error", reason]) := by
  rw [Except.orElse_eq_true] at test
  exact test.imp of_ok fun failed => of_error failed.2

theorem shapes (value : Term) :
    ((value = .atom "ok" ∨ ∃ inner, value = .tuple #[.atom "ok", inner]) ∨
      (value = .atom "error" ∨ ∃ reason, value = .tuple #[.atom "error", reason])) ∨
      (value ≠ .atom "ok" ∧ value ≠ .atom "error" ∧ (∀ inner, value ≠ .tuple ⟨[.atom "ok", inner]⟩) ∧
        ∀ reason, value ≠ .tuple ⟨[.atom "error", reason]⟩) := by
  by_cases result : (value = .atom "ok" ∨ ∃ inner, value = .tuple #[.atom "ok", inner]) ∨
      (value = .atom "error" ∨ ∃ reason, value = .tuple #[.atom "error", reason])
  · exact .inl result
  · simp only [not_or, not_exists] at result
    exact .inr ⟨result.1.1, result.2.1, result.1.2, result.2.2⟩

end Results
