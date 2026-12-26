module

public import Elixir.Enum
public import Elixir.ErlangError
public import Elixir.Exception
public import Elixir.Keyword
public import Elixir.Shoddy.Result
public import Elixir.Shoddy.ResultLawsTest
public import Erlang.program

@[expose] public section

namespace Results

open Lynx Erlang.erlang Elixir.Shoddy.Result Elixir.Shoddy.ResultLawsTest

abbrev dispatcher (depth : Nat) : Dispatcher := .ofTable Erlang.program.fun_table depth

theorem exports (depth : Nat) : (dispatcher depth).exports = Dispatcher.exported Erlang.program.fun_table := by
  cases depth <;> rfl

theorem checked_module {depth : Nat} {module : Term}
    (test : «exception_module?/1» (dispatcher depth) module = .ok (.atom "true")) (other : Nat) :
    «exception_module!/1» (dispatcher other) module = .ok (.atom "nil") := by
  cases module
  case atom name =>
    simp [«exception_module?/1», «function_exported/3», exports] at test
    split at test
    case h_2 => simp at test
    case h_1 exported known =>
      obtain rfl : exported = true := by
        cases exported <;> simp at test ⊢
      have loaded : ∃ exported, Dispatcher.exported Erlang.program.fun_table name "module_info" 0 = some exported := by
        simp only [Dispatcher.exported] at known ⊢
        split at known <;> simp_all
      obtain ⟨_, loaded⟩ := loaded
      simp [«exception_module!/1», Elixir.Code.«ensure_loaded?/1», Elixir.Code.«ensure_loaded/1»,
        Erlang.code.«ensure_loaded/1», «module_loaded/1», «function_exported/3», exports, known, loaded]
  all_goals simp [«exception_module?/1»] at test

theorem checked_modules {depth : Nat} {modules : Term}
    (test : Elixir.Enum.«predicate_list/3» (dispatcher (depth + 1)) modules (.atom "true")
      (.function false "Elixir.Shoddy.ResultLawsTest" "exception_module?" 1 #[]) = .ok (.atom "true")) :
    Elixir.Enum.«-each/2-lists^foreach/1-/2» (dispatcher (depth + 1)) modules
      (.function false "Elixir.Shoddy.Result" "exception_module!" 1 #[]) = .ok (.atom "ok") := by
  induction modules using Term.induct with
  | nil => simp [Elixir.Enum.«-each/2-lists^foreach/1-/2», «is_function/2»]
  | cons head tail _ ih =>
    rw [Elixir.Enum.«predicate_list/3»] at test
    rcases tested : «exception_module?/1» (dispatcher depth) head with error | passed
    · simp [tested] at test
    · by_cases yes : passed = .atom "true"
      · subst yes
        simp [tested, «==/2»] at test
        rw [Elixir.Enum.«-each/2-lists^foreach/1-/2»]
        simp [checked_module tested, ih test]
      · obtain rfl : passed = .atom "false" := by
          cases head <;> simp [«exception_module?/1», «function_exported/3», exports] at tested
          case atom =>
            split at tested <;> simp at tested
            rename_i exported _
            cases exported <;> simp_all
          all_goals exact tested.symm
        simp [tested, «==/2», «not/1»] at test
  | _ => simp [Elixir.Enum.«predicate_list/3»] at test

theorem checked_classes {depth : Nat} {classes : Term}
    (test : Elixir.Enum.«predicate_list/3» (dispatcher depth) classes (.atom "true")
      (.function false "Elixir.Shoddy.ResultLawsTest" "-valid_options?/2-fun-0-" 1 #[]) = .ok (.atom "true")) :
    Elixir.Enum.«predicate_list/3» (dispatcher depth) classes (.atom "true")
      (.function false "Elixir.Shoddy.Result" "-classes!/1-fun-0-" 1 #[]) = .ok (.atom "true") := by
  induction classes using Term.induct with
  | nil => simp [Elixir.Enum.«predicate_list/3»]
  | cons head tail _ ih =>
    rw [Elixir.Enum.«predicate_list/3»] at test ⊢
    by_cases same : head = .atom "exit"
    · subst same
      simp [«-valid_options?/2-fun-0-/1», «-classes!/1-fun-0-/1», «==/2»] at test ⊢
      exact ih test
    · have other : ¬ Term.compareExact (Term.fuel head (.atom "exit")) head (.atom "exit") = .eq := by
        cases head <;> simp_all
      simp [«-valid_options?/2-fun-0-/1», «=:=/2», other, «==/2», «not/1»] at test
  | _ => simp [Elixir.Enum.«predicate_list/3»] at test

theorem options {depth : Nat} {modules classes given : Term}
    (valid : «valid_options?/2» (dispatcher (depth + 1)) modules classes = .ok (.atom "true"))
    (known : given = .list [.tuple #[.atom "rescue", modules], .tuple #[.atom "catch", classes]] ∨
      given = .list [.tuple #[.atom "rescue", modules]] ∧ classes = .nil) :
    «attempt_options!/1» (dispatcher (depth + 1)) given = .ok (.tuple #[modules, classes]) := by
  simp only [«valid_options?/2», Except.andAlso_eq_true] at valid
  obtain ⟨⟨⟨⟨modules_list, classes_list⟩, some_option⟩, modules_test⟩, classes_test⟩ := valid
  simp [Elixir.Enum.«all?/2», modules_list, classes_list] at modules_test classes_test
  have checked : «exceptions!/1» (dispatcher (depth + 1)) modules = .ok modules := by
    simp [«exceptions!/1», Elixir.Enum.«each/2», modules_list, checked_modules modules_test]
  have allowed : «classes!/1» (dispatcher (depth + 1)) classes = .ok classes := by
    simp [«classes!/1», Elixir.Enum.«all?/2», classes_list, checked_classes classes_test]
  have some_given : Except.andAlso («==/2» modules .nil) («==/2» classes .nil) = .ok (.atom "false") := by
    cases modules <;> cases classes <;> simp [«==/2», «=/=/2»] at some_option ⊢
  rcases known with rfl | ⟨rfl, rfl⟩ <;> (try simp at some_given) <;>
    simp [«attempt_options!/1», Elixir.Keyword.«validate!/2», Elixir.Keyword.«validate/2»,
      Elixir.Keyword.«validate/5», Elixir.Keyword.«move_pairs!/2», Elixir.Keyword.«find_key!/3»,
      Elixir.Keyword.«fetch!/2», Erlang.lists.«keyfind/3», «=:=/2», checked, allowed, some_given]

theorem exception_entries {exception marker name : Term}
    (found : Term.getMapKeys [.atom "__exception__", .atom "__struct__"] exception = [marker, name]) :
    ∃ entries, exception = .map entries ∧ Term.mapLookup entries (.atom "__exception__") = some marker ∧
      Term.mapLookup entries (.atom "__struct__") = some name := by
  cases exception
  case map entries =>
    rw [Term.getMapKeys_map] at found
    refine ⟨entries, rfl, ?_⟩
    cases first : Term.mapLookup entries (.atom "__exception__") <;>
      cases second : Term.mapLookup entries (.atom "__struct__") <;> simp_all
  all_goals simp [Term.getMapKeys] at found

theorem rescue_exception {d : Dispatcher} {entries : List (Term × Term)} {marker modules trace : Term} {name : String}
    (marked : Term.mapLookup entries (.atom "__exception__") = some marker)
    (struct : Term.mapLookup entries (.atom "__struct__") = some (.atom name)) :
    (Elixir.Enum.«__in__/2» d (.atom name) modules = .ok (.atom "true") →
      «rescue_error/3» d (.map entries) trace modules = .ok (.tuple #[.atom "ok", .map entries])) ∧
    (Elixir.Enum.«__in__/2» d (.atom name) modules = .ok (.atom "false") →
      «rescue_error/3» d (.map entries) trace modules = .ok (.atom "error")) := by
  constructor <;> intro member <;>
    simp [«rescue_error/3», «is_map_key/2», «map_get/2», Term.getMapKeys_single, marked, struct, member]

theorem normalized (d : Dispatcher) {reason : Term} (plain : ∀ entries, reason ≠ .map entries)
    (no_text : ∀ payload, reason ≠ .tuple ⟨[.atom "badarg", payload]⟩)
    (no_key : ∀ key term, reason ≠ .tuple ⟨[.atom "badkey", key, term]⟩)
    (handler : ∀ value, d.pure (.function false "Elixir.ErlangError" "-error_info/3-fun-0-" 1 #[]) #[value] =
      .ok (.atom "error")) :
    ∃ name entries, Elixir.Exception.«normalize/3» d (.atom "error") reason .nil = .ok (.map entries) ∧
      Term.mapLookup entries (.atom "__struct__") = some (.atom name) ∧
      (name = "Elixir.ArgumentError" ↔ reason = .atom "badarg") := by
  have same : Elixir.Exception.«normalize/3» d (.atom "error") reason .nil =
      Elixir.ErlangError.«normalize/2» d reason .nil := by
    cases reason <;> simp [Elixir.Exception.«normalize/3», Term.getMapKeys]
    exact absurd rfl (plain _)
  rw [same]
  clear same
  unfold Elixir.ErlangError.«normalize/2»
  split
  all_goals simp [Elixir.ErlangError.«error_info/3», handler, Elixir.ErlangError.«from_stacktrace/1»]
  case h_12 => exact absurd rfl (no_key _ _)
  case h_18 => exact absurd rfl (no_text _)
  case h_19 other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨"Elixir.ErlangError", rfl, by simpa using other⟩
  all_goals first | exact ⟨_, _, rfl, rfl, by simp⟩ | exact ⟨_, rfl, by simp⟩ | rfl

theorem no_stacktrace (reason : Term) : «error_info_stacktrace/2» reason .nil = .ok .nil := by
  unfold «error_info_stacktrace/2»
  simp
  repeat' split
  all_goals rfl

theorem rescue_erlang {d : Dispatcher} {reason error : Term} (plain : ∀ entries, reason ≠ .map entries)
    (normal : Elixir.Exception.«normalize/3» d (.atom "error") reason .nil = .ok error) :
    «rescue_error/3» d reason .nil (.list [.atom "Elixir.ErlangError"]) = .ok (.tuple #[.atom "ok", error]) := by
  simp [«rescue_error/3», normal, no_stacktrace, Elixir.Enum.«__in__/2», Erlang.lists.«member/2»]

theorem forms {reason : Term} (plain : ∀ entries, reason ≠ .map entries) :
    (∃ name, reason = .atom name) ∨ (∃ list, reason = .tuple ⟨list⟩) ∨
      («tuple_size/1» reason = .error (.error (.atom "badarg")) ∧
        «map_get/2» (.atom "__struct__") reason = .error (.error (.tuple #[.atom "badmap", reason])) ∧
        ∀ name, «==/2» reason (.atom name) = .ok (.atom "false")) := by
  cases reason
  case atom name => exact .inl ⟨name, rfl⟩
  case tuple elements => exact .inr (.inl ⟨elements.toList, rfl⟩)
  case map entries => exact absurd rfl (plain entries)
  all_goals exact .inr (.inr ⟨rfl, rfl, fun name => by simp [«==/2»]⟩)

theorem known (term : Term) (name : String) :
    «==/2» term (.atom name) = .ok (.atom "true") ∨ «==/2» term (.atom name) = .ok (.atom "false") := by
  simp [«==/2»]
  exact Classical.em _

theorem clause_erlang {d : Dispatcher} {step reason error : Term} (plain : ∀ entries, reason ≠ .map entries)
    (raised : d.pure step #[] = .error (.error reason))
    (normal : Elixir.Exception.«normalize/3» d (.atom "error") reason .nil = .ok error) :
    «rescue_erlang_error/1» d step = .ok (.tuple #[.atom "error", error]) := by
  unfold «rescue_erlang_error/1»
  rcases forms plain with ⟨name, rfl⟩ | ⟨list, rfl⟩ | ⟨size, struct, other⟩
  case inl =>
    have size : «tuple_size/1» (.atom name) = .error (.error (.atom "badarg")) := rfl
    have struct : «map_get/2» (.atom "__struct__") (.atom name) =
        .error (.error (.tuple #[.atom "badmap", .atom name])) := rfl
    by_cases first : name = "badarg"
    · subst first
      simp [raised, normal, size, struct, Exception.classTerm, Exception.reason, Exception.stacktrace, «or/2», «==/2»]
    by_cases second : name = "system_limit"
    · subst second
      simp [raised, normal, size, struct, Exception.classTerm, Exception.reason, Exception.stacktrace, «or/2», «==/2»]
    by_cases third : name = "undef"
    · subst third
      simp [raised, normal, size, struct, Exception.classTerm, Exception.reason, Exception.stacktrace, «or/2», «==/2»]
    by_cases fourth : name = "function_clause"
    · subst fourth
      simp [raised, normal, size, struct, Exception.classTerm, Exception.reason, Exception.stacktrace, «or/2», «==/2»]
    · simp [raised, normal, size, struct, first, second, third, fourth, Exception.classTerm, Exception.reason,
        Exception.stacktrace, «or/2», «==/2»]
  case inr.inr =>
    simp [raised, normal, size, struct, other, Exception.classTerm, Exception.reason, Exception.stacktrace, «or/2»]
  case inr.inl =>
    have other (name : String) : «==/2» (.tuple ⟨list⟩) (.atom name) = .ok (.atom "false") := by simp [«==/2»]
    have struct : «map_get/2» (.atom "__struct__") (.tuple ⟨list⟩) =
        .error (.error (.tuple #[.atom "badmap", .tuple ⟨list⟩])) := rfl
    by_cases two : (list.length : Int) = 2
    · rcases list with _ | ⟨tag, tail⟩
      · simp at two
      have two : (tail.length : Int) + 1 = 2 := by simpa using two
      rcases known tag "badarg" with first | first <;> rcases known tag "badkey" with second | second <;>
        simp [raised, normal, two, first, second, other, struct, «=:=/2», Exception.classTerm, Exception.reason,
          Exception.stacktrace, «tuple_size/1», «element/2», «or/2»]
    · simp [raised, normal, two, other, struct, «=:=/2», Exception.classTerm, Exception.reason, Exception.stacktrace,
        «tuple_size/1», «or/2»]

theorem rescue_argument {d : Dispatcher} {reason : Term} {entries : List (Term × Term)} {name : String}
    (plain : ∀ entries, reason ≠ .map entries)
    (normal : Elixir.Exception.«normalize/3» d (.atom "error") reason .nil = .ok (.map entries))
    (struct : Term.mapLookup entries (.atom "__struct__") = some (.atom name)) :
    «rescue_error/3» d reason .nil (.list [.atom "Elixir.ArgumentError"]) =
      .ok (if name = "Elixir.ArgumentError" then .tuple #[.atom "ok", .map entries] else .atom "error") := by
  by_cases same : name = "Elixir.ArgumentError" <;>
    simp [«rescue_error/3», normal, struct, same, Term.getMapKeys_single, Elixir.Enum.«__in__/2»,
      Erlang.lists.«member/2»]

theorem clause_argument {d : Dispatcher} {step reason error : Term} (plain : ∀ entries, reason ≠ .map entries)
    (no_text : ∀ payload, reason ≠ .tuple ⟨[.atom "badarg", payload]⟩)
    (raised : d.pure step #[] = .error (.error reason))
    (normal : Elixir.Exception.«normalize/3» d (.atom "error") reason .nil = .ok error) :
    (reason = .atom "badarg" → «rescue_argument_error/1» d step = .ok (.tuple #[.atom "error", error])) ∧
    (reason ≠ .atom "badarg" → «rescue_argument_error/1» d step = .error (.error reason)) := by
  unfold «rescue_argument_error/1»
  constructor
  · rintro rfl
    simp [raised, normal, Exception.classTerm, Exception.reason, Exception.stacktrace, «map_get/2», «or/2», «==/2»]
  intro different
  rcases forms plain with ⟨name, rfl⟩ | ⟨list, rfl⟩ | ⟨size, struct, other⟩
  case inl =>
    have different : name ≠ "badarg" := fun same => different (by rw [same])
    simp [raised, different, Exception.classTerm, Exception.reason, Exception.withReason, «map_get/2», «tuple_size/1»,
      «or/2», «==/2»]
  case inr.inr =>
    simp [raised, size, struct, other, Exception.classTerm, Exception.reason, Exception.withReason, «or/2»]
  case inr.inl =>
    have other (name : String) : «==/2» (.tuple ⟨list⟩) (.atom name) = .ok (.atom "false") := by simp [«==/2»]
    have struct : «map_get/2» (.atom "__struct__") (.tuple ⟨list⟩) =
        .error (.error (.tuple #[.atom "badmap", .tuple ⟨list⟩])) := rfl
    by_cases two : (list.length : Int) = 2
    · rcases list with _ | ⟨tag, _ | ⟨detail, _ | ⟨more, rest⟩⟩⟩
      case cons.cons.nil =>
        have tagged : tag ≠ .atom "badarg" := fun same => no_text detail (by rw [same])
        have first : «==/2» tag (.atom "badarg") = .ok (.atom "false") := by simp [«==/2», tagged]
        simp [raised, first, other, struct, «=:=/2», Exception.classTerm, Exception.reason, Exception.withReason,
          «tuple_size/1», «element/2», «or/2»]
      all_goals simp at two
      omega
    · simp [raised, two, other, struct, «=:=/2», Exception.classTerm, Exception.reason, Exception.withReason,
        «tuple_size/1», «or/2»]

end Results
