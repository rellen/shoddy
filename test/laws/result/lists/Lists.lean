module

public import Results
public import Elixir.Enum
public import Elixir.Shoddy.ResultLawsTest
public import Erlang.program

@[expose] public section

namespace Results

open Lynx Elixir.Shoddy.Result Elixir.Shoddy.ResultLawsTest Erlang.erlang

theorem of_length {values : Term} {bound : Term}
    (test : (do let size ← «length/1» values; «>/2» size bound) = .ok (.atom "true")) :
    ∃ elements, values = .list elements := by
  obtain ⟨size, counted, -⟩ := (Except.bind_eq_ok _ _ _).mp test
  obtain ⟨elements, rfl, -⟩ := «length/1_eq_ok».mp counted
  exact ⟨elements, rfl⟩

/-- `Enum` reads a list with the implementation of `Enumerable` for lists. -/
theorem enumerable {d : Dispatcher} {values : Term} (state step : Term)
    (listed : «is_list/1» values = .ok (.atom "true")) :
    Elixir.Enumerable.«reduce/3» d values state step = Elixir.Enumerable.List.«reduce/3» d values state step := by
  cases values <;> simp at listed <;>
    simp [Elixir.Enumerable.«reduce/3», Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1»]

@[simp] theorem is_list (values : List Term) : «is_list/1» (.list values) = .ok (.atom "true") := by
  cases values <;> rfl

theorem reversed (d : Dispatcher) (values : List Term) :
    Elixir.Enum.«reverse/1» d (.list values) = .ok (.list values.reverse) := by
  rcases values with _ | ⟨first, _ | ⟨second, _ | ⟨third, rest⟩⟩⟩ <;> simp [Elixir.Enum.«reverse/1»]
  simpa using Erlang.lists.«reverse/2_lists» (third :: rest) [second, first]

theorem lists_reversed (values : List Term) :
    Erlang.lists.«reverse/1» (.list values) = .ok (.list values.reverse) := by
  rcases values with _ | ⟨first, _ | ⟨second, _ | ⟨third, rest⟩⟩⟩ <;> simp [Erlang.lists.«reverse/1»]
  simpa using Erlang.lists.«reverse/2_lists» (third :: rest) [second, first]

theorem mapped {d : Dispatcher} {step : Term} {next : Term → Term}
    (unary : «is_function/2» step (.integer 1) = .ok (.atom "true"))
    (steps : ∀ value, d.pure step #[value] = .ok (next value)) (values : List Term) :
    Elixir.Enum.«map/2» d (.list values) step = .ok (.list (values.map next)) := by
  have inner : Elixir.Enum.«-map/2-lists^map/1-/2» d (.list values) step = .ok (.list (values.map next)) := by
    induction values with
    | nil => simp [Elixir.Enum.«-map/2-lists^map/1-/2», unary]
    | cons head tail ih => simp [Elixir.Enum.«-map/2-lists^map/1-/2», steps, ih]
  cases values <;> simpa [Elixir.Enum.«map/2»] using inner

theorem as_list (values : List Term) : values.foldr .cons .nil = Term.list values := by
  induction values with
  | nil => rfl
  | cons head tail ih => rw [List.foldr_cons, ih]

theorem while_empty (d : Dispatcher) (state step : Term) : Elixir.Enum.«reduce_while/3» d .nil state step = .ok state := by
  simp [Elixir.Enum.«reduce_while/3», enumerable, Elixir.Enumerable.List.«reduce/3», «element/2»]

theorem while_cons (d : Dispatcher) (head tail state step : Term) (listed : «is_list/1» tail = .ok (.atom "true")) :
    Elixir.Enum.«reduce_while/3» d (.cons head tail) state step = (do
      let result ← d.pure step #[head, state]
      match result with
      | .tuple ⟨[.atom "cont", next]⟩ => Elixir.Enum.«reduce_while/3» d tail next step
      | result => do
        let reduced ← Elixir.Enumerable.List.«reduce/3» d tail result step
        «element/2» (.integer 2) reduced) := by
  rw [Elixir.Enum.«reduce_while/3», enumerable _ _ rfl, Elixir.Enumerable.List.«reduce/3»]
  cases called : d.pure step #[head, state] with
  | error => simp
  | ok result =>
    simp
    split <;> simp [Elixir.Enum.«reduce_while/3», enumerable _ _ listed]

theorem while_stops {d : Dispatcher} {last state step out : Term} (tail : Term)
    (halts : d.pure step #[last, state] = .ok (.tuple #[.atom "halt", out])) :
    Elixir.Enum.«reduce_while/3» d (.cons last tail) state step = .ok out := by
  rw [Elixir.Enum.«reduce_while/3», enumerable _ _ rfl, Elixir.Enumerable.List.«reduce/3»]
  simp [halts, Elixir.Enumerable.List.«reduce/3», «element/2»]

theorem while_waits {d : Dispatcher} {state step : Term} {elements : List Term} (tail : Term)
    (waits : ∀ element ∈ elements, d.pure step #[element, state] = .ok (.tuple #[.atom "cont", state]))
    (listed : «is_list/1» tail = .ok (.atom "true")) :
    Elixir.Enum.«reduce_while/3» d (elements.foldr .cons tail) state step =
      Elixir.Enum.«reduce_while/3» d tail state step := by
  induction elements with
  | nil => rfl
  | cons head rest ih =>
    rw [List.foldr_cons, while_cons _ _ _ _ _ (by cases rest <;> simp [listed])]
    simpa [waits head List.mem_cons_self] using ih fun element member => waits element (List.mem_cons_of_mem _ member)

/-- `Enum.reduce_while/3` reads each element while the step continues. -/
theorem while_done {d : Dispatcher} {step : Term} {next : Term → Term → Term} {elements : List Term}
    (steps : ∀ element ∈ elements, ∀ state,
      d.pure step #[element, state] = .ok (.tuple #[.atom "cont", next state element])) (state : Term) :
    Elixir.Enum.«reduce_while/3» d (.list elements) state step = .ok (elements.foldl next state) := by
  rw [Elixir.Enum.«reduce_while/3», enumerable _ _ (is_list _)]
  induction elements generalizing state with
  | nil => simp [Elixir.Enumerable.List.«reduce/3», «element/2»]
  | cons head rest ih =>
    rw [Elixir.Enumerable.List.«reduce/3»]
    simpa [steps head List.mem_cons_self] using
      ih (fun element member => steps element (List.mem_cons_of_mem _ member)) (next state head)

/-- `Enum.reduce_while/3` does not read the tail after an element that halts it. -/
theorem while_halted {d : Dispatcher} {step last : Term} {next : Term → Term → Term} {out : Term} {before : List Term}
    (tail : Term) (steps : ∀ element ∈ before, ∀ state,
      d.pure step #[element, state] = .ok (.tuple #[.atom "cont", next state element]))
    (halts : ∀ state, d.pure step #[last, state] = .ok (.tuple #[.atom "halt", out])) (state : Term) :
    Elixir.Enum.«reduce_while/3» d (before.foldr .cons (.cons last tail)) state step = .ok out := by
  rw [Elixir.Enum.«reduce_while/3», enumerable _ _ (by cases before <;> rfl)]
  induction before generalizing state with
  | nil =>
    rw [List.foldr_nil, Elixir.Enumerable.List.«reduce/3»]
    simp [halts, Elixir.Enumerable.List.«reduce/3», «element/2»]
  | cons head rest ih =>
    rw [List.foldr_cons, Elixir.Enumerable.List.«reduce/3»]
    simpa [steps head List.mem_cons_self] using
      ih (fun element member => steps element (List.mem_cons_of_mem _ member)) (next state head)

/-- The value or the reason of a result. A result without one has `nil`. -/
def value : Term → Term
  | .tuple ⟨[_, inner]⟩ => inner
  | _ => .atom "nil"

def IsOk (result : Term) : Prop := result = .atom "ok" ∨ ∃ value, result = .tuple #[.atom "ok", value]

def IsError (result : Term) : Prop := result = .atom "error" ∨ ∃ reason, result = .tuple #[.atom "error", reason]

theorem first_split {good bad : Term → Prop} {elements : List Term} (each : ∀ element ∈ elements, good element ∨ bad element) :
    (∀ element ∈ elements, good element) ∨
      ∃ before first rest, elements = before ++ first :: rest ∧ (∀ element ∈ before, good element) ∧ bad first := by
  induction elements with
  | nil => simp
  | cons head tail ih =>
    rcases each head List.mem_cons_self with accepted | rejected
    · rcases ih fun element member => each element (List.mem_cons_of_mem _ member) with
        all | ⟨before, first, rest, rfl, all, rejected⟩
      · exact .inl (List.forall_mem_cons.mpr ⟨accepted, all⟩)
      · exact .inr ⟨head :: before, first, rest, rfl, List.forall_mem_cons.mpr ⟨accepted, all⟩, rejected⟩
    · exact .inr ⟨[], head, tail, rfl, by simp, rejected⟩

theorem joined (before after : List Term) : Term.list (before ++ after) = before.foldr .cons (.list after) := by
  induction before with
  | nil => rfl
  | cons head tail ih => rw [List.cons_append, Term.list_cons, ih, List.foldr_cons]

theorem canonical_elements {elements : List Term} (canonical : Term.Canonical (.list elements)) :
    ∀ element ∈ elements, Term.Canonical element := by
  induction elements with
  | nil => simp
  | cons head tail ih =>
    cases canonical with
    | cons _ _ first rest => exact List.forall_mem_cons.mpr ⟨first, ih rest⟩

theorem options (d : Dispatcher) (given : Term) (mode : String) (known : given = .nil ∧ mode = "halt" ∨ given = .list [.tuple #[.atom "on_error", .atom mode]]) :
    Elixir.Keyword.«validate!/2» d given (.list [.tuple #[.atom "on_error", .atom "halt"]]) =
      .ok (.list [.tuple #[.atom "on_error", .atom mode]]) := by
  rcases known with ⟨rfl, rfl⟩ | rfl <;>
    simp [Elixir.Keyword.«validate!/2», Elixir.Keyword.«validate/2», Elixir.Keyword.«validate/5»,
          Elixir.Keyword.«move_pairs!/2», Elixir.Keyword.«find_key!/3», «=:=/2»]

variable {depth : Nat}

/-- The dispatcher of the laws. -/
abbrev dispatcher (depth : Nat) : Dispatcher := .ofTable Erlang.program.fun_table depth

theorem mode (given : Term) (name : String) (known : given = .nil ∧ name = "halt" ∨ given = .list [.tuple #[.atom "on_error", .atom name]])
    (accepted : name = "halt" ∨ name = "skip" ∨ name = "accumulate")
    {results : Term} (listed : «is_list/1» results = .ok (.atom "true")) :
    «collect/2» (dispatcher depth) results given = «collect_with/2» (dispatcher depth) results (.atom name) := by
  have valid := options (dispatcher depth) given name known
  have opts : «is_list/1» given = .ok (.atom "true") := by rcases known with ⟨rfl, -⟩ | rfl <;> rfl
  rcases accepted with rfl | rfl | rfl <;>
    simp [«collect/2», listed, opts, valid, «on_error!/1», Elixir.Keyword.«fetch!/2», «=:=/2», Erlang.lists.«keyfind/3»]

theorem collect_step {handler : Term} {result state : Term} (ok : IsOk result) :
    (dispatcher (depth + 1)).pure (.function false "Elixir.Shoddy.Result" "-collect_with/2-fun-0-" 2 #[handler]) #[result, state] =
      .ok (.tuple #[.atom "cont", .cons (value result) state]) := by
  rcases ok with rfl | ⟨inner, rfl⟩ <;>
    simp [«-collect_with/2-fun-0-/3», «collect_value/3», value]

theorem collect_stop {result state : Term} (failed : IsError result) :
    (dispatcher (depth + 1)).pure (.function false "Elixir.Shoddy.Result" "-collect_with/2-fun-0-" 2 #[
        .function false "Elixir.Shoddy.Result" "-error_handler/1-fun-0-" 1 #[]]) #[result, state] =
      .ok (.tuple #[.atom "halt", .tuple #[.atom "halted", result]]) := by
  rcases failed with rfl | ⟨inner, rfl⟩ <;>
    simp [«-collect_with/2-fun-0-/3», «collect_value/3», «-error_handler/1-fun-0-/1», «==/2», «tuple_size/1», «element/2»]

theorem gathered (elements : List Term) (state : List Term) :
    elements.foldl (fun state element => Term.cons (value element) state) (.list state) = .list ((elements.map value).reverse ++ state) := by
  induction elements generalizing state with
  | nil => rfl
  | cons head tail ih => simpa using ih (value head :: state)

theorem collect_values {results : List Term} (all : ∀ result ∈ results, IsOk result) :
    «collect/1» (dispatcher (depth + 1)) (.list results) = .ok (.tuple #[.atom "ok", .list (results.map value)]) := by
  have read := while_done (fun result member state => collect_step (depth := depth) (state := state)
    (handler := .function false "Elixir.Shoddy.Result" "-error_handler/1-fun-0-" 1 #[]) (all result member)) (.list [])
  rw [gathered] at read
  rw [«collect/1», mode .nil "halt" (by simp) (by simp) (is_list _)]
  simp [«collect_with/2», «error_handler/1», read, reversed]

theorem collect_error {before : List Term} {error : Term} (tail : Term) (all : ∀ result ∈ before, IsOk result)
    (failed : IsError error) :
    «collect/1» (dispatcher (depth + 1)) (before.foldr .cons (.cons error tail)) = .ok error := by
  have read := while_halted tail (fun result member state => collect_step (depth := depth) (state := state)
    (handler := .function false "Elixir.Shoddy.Result" "-error_handler/1-fun-0-" 1 #[]) (all result member))
      (fun state => collect_stop (depth := depth) (state := state) failed) .nil
  rw [«collect/1», mode .nil "halt" (by simp) (by simp) (by cases before <;> rfl)]
  simp [«collect_with/2», «error_handler/1», read]

/-- Each element that passes `result?/1` is a result. -/
theorem of_all {results : Term}
    (test : «collect_skips_errors:requires/1» (dispatcher depth) results = .ok (.atom "true")) :
    ∃ elements, results = .list elements ∧ ∀ result ∈ elements, IsOk result ∨ IsError result := by
  simp only [«collect_skips_errors:requires/1», Except.andAlso_eq_true] at test
  obtain ⟨listed, test⟩ := test
  simp [Elixir.Enum.«all?/2», listed] at test
  clear listed
  induction results using Term.induct with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons head tail _ ih =>
    rw [Elixir.Enum.«predicate_list/3»] at test
    rcases ok_or_not head with ok | other
    · have known : «ok?/1» head = .ok (.atom "true") := by
        rcases ok with rfl | ⟨inner, rfl⟩ <;> simp [«ok?/1», «==/2», «tuple_size/1», «element/2»]
      simp [«result?/1», known, «==/2»] at test
      obtain ⟨elements, rfl, each⟩ := ih test
      exact ⟨head :: elements, rfl, List.forall_mem_cons.mpr ⟨.inl ok, each⟩⟩
    · rcases error_or_not head with failed | neither
      · have known : «error?/1» head = .ok (.atom "true") := by
          rcases failed with rfl | ⟨inner, rfl⟩ <;> simp [«error?/1», «==/2», «tuple_size/1», «element/2»]
        simp [«result?/1», other, known, «==/2»] at test
        obtain ⟨elements, rfl, each⟩ := ih test
        exact ⟨head :: elements, rfl, List.forall_mem_cons.mpr ⟨.inr failed, each⟩⟩
      · simp [«result?/1», other, neither, «==/2», «not/1»] at test
  | _ => simp [Elixir.Enum.«predicate_list/3»] at test

section
variable {same : Term} (unary : «is_function/2» same (.integer 1) = .ok (.atom "true"))
  (returns : ∀ result, (dispatcher depth).pure same #[result] = .ok result)
include unary returns

theorem traverse_values {results : List Term} (all : ∀ result ∈ results, IsOk result) :
    «traverse/2» (dispatcher (depth + 1)) (.list results) same = .ok (.tuple #[.atom "ok", .list (results.map value)]) := by
  have read := while_done (d := dispatcher (depth + 1)) (elements := results)
    (step := .function false "Elixir.Shoddy.Result" "-traverse/2-fun-0-" 2 #[same])
    (next := fun state result => .cons (value result) state) (fun result member state => by
      rcases all result member with rfl | ⟨inner, rfl⟩ <;>
        simp [«-traverse/2-fun-0-/3», «traverse_element/3», returns, value]) (.list [])
  rw [gathered] at read
  simp [«traverse/2», unary, read, reversed]

theorem traverse_error {before : List Term} {error : Term} (tail : Term) (all : ∀ result ∈ before, IsOk result)
    (failed : IsError error) :
    «traverse/2» (dispatcher (depth + 1)) (before.foldr .cons (.cons error tail)) same = .ok error := by
  have read := while_halted (d := dispatcher (depth + 1)) (before := before) (last := error)
    (step := .function false "Elixir.Shoddy.Result" "-traverse/2-fun-0-" 2 #[same])
    (next := fun state result => .cons (value result) state) (out := .tuple #[.atom "halted", error]) tail
    (fun result member state => by
      rcases all result member with rfl | ⟨inner, rfl⟩ <;>
        simp [«-traverse/2-fun-0-/3», «traverse_element/3», returns, value])
    (fun state => by
      rcases failed with rfl | ⟨inner, rfl⟩ <;>
        simp [«-traverse/2-fun-0-/3», «traverse_element/3», returns, «==/2», «tuple_size/1», «element/2»]) .nil
  simp [«traverse/2», unary, read]

theorem each_values {results : List Term} (all : ∀ result ∈ results, IsOk result) :
    «each_ok/2» (dispatcher (depth + 1)) (.list results) same = .ok (.atom "ok") := by
  have read := while_waits (d := dispatcher (depth + 1)) (elements := results) (state := .atom "ok") .nil
    (step := .function false "Elixir.Shoddy.Result" "-each_ok/2-fun-0-" 2 #[same]) (fun result member => by
      rcases all result member with rfl | ⟨inner, rfl⟩ <;>
        simp [«-each_ok/2-fun-0-/3», «traverse_element/3», returns]) rfl
  rw [as_list] at read
  simp [«each_ok/2», unary, read, while_empty]

theorem each_error {before : List Term} {error : Term} (tail : Term) (all : ∀ result ∈ before, IsOk result)
    (failed : IsError error) :
    «each_ok/2» (dispatcher (depth + 1)) (before.foldr .cons (.cons error tail)) same = .ok error := by
  have read := while_waits (d := dispatcher (depth + 1)) (elements := before) (state := .atom "ok") (.cons error tail)
    (step := .function false "Elixir.Shoddy.Result" "-each_ok/2-fun-0-" 2 #[same]) (fun result member => by
      rcases all result member with rfl | ⟨inner, rfl⟩ <;>
        simp [«-each_ok/2-fun-0-/3», «traverse_element/3», returns]) rfl
  have stop := while_stops (d := dispatcher (depth + 1)) (last := error) (state := .atom "ok") tail
    (step := .function false "Elixir.Shoddy.Result" "-each_ok/2-fun-0-" 2 #[same]) (out := error) (by
      rcases failed with rfl | ⟨inner, rfl⟩ <;>
        simp [«-each_ok/2-fun-0-/3», «traverse_element/3», returns, «==/2», «tuple_size/1», «element/2»])
  simp [«each_ok/2», unary, read, stop]
end

@[simp] theorem inspected (term : Term) : Elixir.Kernel.«inspect/1» term = .error .exhausted := rfl

/-- The step of `reduce_ok/3` raises, continues with an ok result, or halts with an error. -/
theorem reduce_step (d : Dispatcher) (step element state : Term) :
    (∃ raised, «-reduce_ok/3-fun-0-/3» d step element (.tuple #[.atom "ok", state]) = .error raised) ∨
      (∃ next, «-reduce_ok/3-fun-0-/3» d step element (.tuple #[.atom "ok", state]) =
        .ok (.tuple #[.atom "cont", .tuple #[.atom "ok", next]])) ∨
      ∃ error, IsError error ∧ «-reduce_ok/3-fun-0-/3» d step element (.tuple #[.atom "ok", state]) =
        .ok (.tuple #[.atom "halt", error]) := by
  cases called : d.pure step #[element, state] with
  | error raised => exact .inl ⟨raised, by simp [«-reduce_ok/3-fun-0-/3», called]⟩
  | ok result =>
    rcases ok_or_not result with (rfl | ⟨next, rfl⟩) | other
    · exact .inr (.inl ⟨.atom "nil", by simp [«-reduce_ok/3-fun-0-/3», called]⟩)
    · exact .inr (.inl ⟨next, by simp [«-reduce_ok/3-fun-0-/3», called]⟩)
    · rcases error_or_not result with failed | neither
      · refine .inr (.inr ⟨result, failed, ?_⟩)
        rcases failed with rfl | ⟨reason, rfl⟩ <;>
          simp [«-reduce_ok/3-fun-0-/3», called, «==/2», «tuple_size/1», «element/2»]
      · left
        cases result with
        | tuple elements =>
          obtain ⟨list⟩ := elements
          rcases list with _ | ⟨tag, _ | ⟨inner, _ | ⟨more, rest⟩⟩⟩
          case cons.cons.cons =>
            have long : ¬ (rest.length : Int) + 1 + 1 + 1 = 2 := by omega
            simp [«-reduce_ok/3-fun-0-/3», called, «==/2», «tuple_size/1», long]
          case cons.cons.nil =>
            by_cases good : tag = .atom "ok"
            · subst good
              simp [«ok?/1», «==/2», «tuple_size/1», «element/2»] at other
            by_cases bad : tag = .atom "error"
            · subst bad
              simp [«error?/1», «==/2», «tuple_size/1», «element/2»] at neither
            simp [«-reduce_ok/3-fun-0-/3», called, «==/2», «tuple_size/1», «element/2», good, bad]
          all_goals simp [«-reduce_ok/3-fun-0-/3», called, «==/2», «tuple_size/1»]
        | atom name =>
          by_cases good : name = "ok"
          · subst good
            simp [«ok?/1», «==/2»] at other
          by_cases bad : name = "error"
          · subst bad
            simp [«error?/1», «==/2»] at neither
          simp [«-reduce_ok/3-fun-0-/3», called, «==/2», good, bad]
        | _ => simp [«-reduce_ok/3-fun-0-/3», called, «==/2»]

theorem reduce_joined (step : Term) (first : List Term) (second state : Term)
    (listed : «is_list/1» second = .ok (.atom "true")) :
    Elixir.Enum.«reduce_while/3» (dispatcher (depth + 1)) (first.foldr .cons second) (.tuple #[.atom "ok", state])
        (.function false "Elixir.Shoddy.Result" "-reduce_ok/3-fun-0-" 2 #[step]) =
      (do
        let joined ← Elixir.Enum.«reduce_while/3» (dispatcher (depth + 1)) (.list first) (.tuple #[.atom "ok", state])
          (.function false "Elixir.Shoddy.Result" "-reduce_ok/3-fun-0-" 2 #[step])
        match joined with
        | .tuple ⟨[.atom "ok", next]⟩ =>
          Elixir.Enum.«reduce_while/3» (dispatcher (depth + 1)) second (.tuple #[.atom "ok", next])
            (.function false "Elixir.Shoddy.Result" "-reduce_ok/3-fun-0-" 2 #[step])
        | error => .ok error) := by
  induction first generalizing state with
  | nil => simp [while_empty]
  | cons head rest ih =>
    have more : «is_list/1» (rest.foldr .cons second) = .ok (.atom "true") := by cases rest <;> simp [listed]
    rw [List.foldr_cons, Term.list_cons, while_cons _ _ _ _ _ more, while_cons _ _ _ _ _ (is_list _)]
    simp only [Erlang.program.«Elixir.Shoddy.Result:-reduce_ok/3-fun-0-/2».pure]
    rcases reduce_step (dispatcher depth) step head state with ⟨raised, called⟩ | ⟨next, called⟩ | ⟨error, failed, called⟩
    · simp [called]
    · simpa [called] using ih next
    · rcases failed with rfl | ⟨reason, rfl⟩ <;>
        simp [called, Elixir.Enumerable.List.«reduce/3», «element/2»]

/-- Tests if a term is an ok result. -/
def passed : Term → Bool
  | .atom "ok" => true
  | .tuple ⟨[.atom "ok", _]⟩ => true
  | _ => false

theorem skipped (results : List Term) (each : ∀ result ∈ results, IsOk result ∨ IsError result) :
    «collect/2» (dispatcher (depth + 1)) (.list results) (.list [.tuple #[.atom "on_error", .atom "skip"]]) =
      .ok (.tuple #[.atom "ok", .list ((results.filter passed).map value)]) := by
  have read := while_done (d := dispatcher (depth + 1)) (elements := results)
    (step := .function false "Elixir.Shoddy.Result" "-collect_with/2-fun-0-" 2
      #[.function false "Elixir.Shoddy.Result" "-error_handler/1-fun-1-" 1 #[]])
    (next := fun state result => if passed result then .cons (value result) state else state) (fun result member state => by
      rcases each result member with (rfl | ⟨inner, rfl⟩) | (rfl | ⟨inner, rfl⟩) <;>
        simp [«-collect_with/2-fun-0-/3», «collect_value/3», «-error_handler/1-fun-1-/1», value, passed, «==/2»,
          «tuple_size/1», «element/2»]) (.list [])
  rw [← List.foldl_filter, gathered] at read
  rw [mode _ "skip" (by simp) (by simp) (is_list _)]
  simp [«collect_with/2», «error_handler/1», read, reversed]

theorem filtered (results : List Term) (each : ∀ result ∈ results, IsOk result ∨ IsError result) :
    Elixir.Enum.«filter/2» (dispatcher (depth + 1)) (.list results) (.function true "Elixir.Shoddy.Result" "ok?" 1 #[]) =
      .ok (.list (results.filter passed)) := by
  simp only [Elixir.Enum.«filter/2», is_list, Except.guard_ok]
  induction results with
  | nil => simp [Elixir.Enum.«filter_list/2»]
  | cons head tail ih =>
    have rest := ih fun result member => each result (List.mem_cons_of_mem _ member)
    rw [Term.list_cons, Elixir.Enum.«filter_list/2»]
    rcases each head List.mem_cons_self with (rfl | ⟨inner, rfl⟩) | (rfl | ⟨inner, rfl⟩) <;>
      simp [«Elixir.Shoddy.Result:ok?/1», «ok?/1», «==/2», «tuple_size/1», «element/2», passed, rest]

theorem of_passed {result : Term} (test : passed result = true) : IsOk result := by
  unfold passed at test
  split at test
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩
  · contradiction

/-- `Enum.reduce/3` reads each element of a list. -/
theorem reduced {d : Dispatcher} {step : Term} {next : Term → Term → Term} {elements : List Term} (kept : Term → Prop)
    (binary : «is_function/2» step (.integer 2) = .ok (.atom "true"))
    (steps : ∀ element ∈ elements, ∀ state, kept state →
      d.pure step #[element, state] = .ok (next state element) ∧ kept (next state element)) (state : Term) (start : kept state) :
    Elixir.Enum.«reduce/3» d (.list elements) state step = .ok (elements.foldl next state) := by
  simp only [Elixir.Enum.«reduce/3», is_list, Except.guard_ok]
  induction elements generalizing state with
  | nil => simp [Elixir.Enum.«-reduce/3-lists^foldl/2-/3», binary]
  | cons head tail ih =>
    obtain ⟨called, keeps⟩ := steps head List.mem_cons_self state start
    rw [Term.list_cons, Elixir.Enum.«-reduce/3-lists^foldl/2-/3»]
    simpa [called] using ih (fun element member => steps element (List.mem_cons_of_mem _ member)) _ keeps

theorem accumulated (results : List Term) (each : ∀ result ∈ results, IsOk result ∨ IsError result) (oks errors : List Term) :
    Elixir.Enum.«reduce/3» (dispatcher (depth + 1)) (.list results) (.tuple #[.list oks, .list errors])
        (.function false "Elixir.Shoddy.Result" "accumulate" 2 #[]) =
      .ok (.tuple #[.list (((results.filter passed).map value).reverse ++ oks),
        .list (((results.filter (!passed ·)).map value).reverse ++ errors)]) := by
  simp only [Elixir.Enum.«reduce/3», is_list, Except.guard_ok]
  induction results generalizing oks errors with
  | nil => simp [Elixir.Enum.«-reduce/3-lists^foldl/2-/3», «is_function/2»]
  | cons head tail ih =>
    have rest := ih fun result member => each result (List.mem_cons_of_mem _ member)
    rw [Term.list_cons, Elixir.Enum.«-reduce/3-lists^foldl/2-/3»]
    rcases each head List.mem_cons_self with (rfl | ⟨inner, rfl⟩) | (rfl | ⟨inner, rfl⟩)
    · simpa [«accumulate/2», passed, value] using rest (.atom "nil" :: oks) errors
    · simpa [«accumulate/2», passed, value] using rest (inner :: oks) errors
    · simpa [«accumulate/2», passed, value] using rest oks (.atom "nil" :: errors)
    · simpa [«accumulate/2», passed, value] using rest oks (inner :: errors)

theorem filled (elements : List Term) (last : Term) :
    ∃ head tail, Term.list (elements ++ [last]) = .cons head tail := by
  cases elements <;> simp

theorem accumulate (results : List Term) (each : ∀ result ∈ results, IsOk result ∨ IsError result) :
    «collect/2» (dispatcher (depth + 1)) (.list results) (.list [.tuple #[.atom "on_error", .atom "accumulate"]]) =
      .ok (if results.filter (!passed ·) = [] then .tuple #[.atom "ok", .list ((results.filter passed).map value)]
        else .tuple #[.atom "error", .list ((results.filter (!passed ·)).map value)]) := by
  have read := accumulated (depth := depth) results each [] []
  rw [List.append_nil, List.append_nil] at read
  rw [mode _ "accumulate" (by simp) (by simp) (is_list _)]
  simp only [«collect_with/2», Except.pure_eq_ok, Except.ok_bind, ← Term.list_nil, read]
  cases errors : results.filter (!passed ·) with
  | nil => simp [reversed]
  | cons head tail =>
    have reverse := reversed (dispatcher (depth + 1)) ((head :: tail).map value).reverse
    obtain ⟨first, rest, shape⟩ := filled (tail.map value).reverse (value head)
    rw [List.map_cons, List.reverse_cons, shape] at reverse ⊢
    simp [reverse]

theorem all_reasons (results : List Term) (each : ∀ result ∈ results, IsOk result ∨ IsError result) :
    «collect_all/1» (dispatcher (depth + 1)) (.list results) =
      .ok (if results.filter (!passed ·) = [] then .tuple #[.atom "ok", .list ((results.filter passed).map value)]
        else .tuple #[.atom "error", .list ((results.filter (!passed ·)).map value)]) := by
  have read := reduced (d := dispatcher (depth + 1)) (elements := results)
    (step := .function false "Elixir.Shoddy.ResultLawsTest" "-collect_all/1-fun-0-" 2 #[])
    (next := fun state result => if !passed result then .cons (value result) state else state) (fun _ => True)
    (by simp [«is_function/2»]) (fun result member state _ => by
      rcases each result member with (rfl | ⟨inner, rfl⟩) | (rfl | ⟨inner, rfl⟩) <;>
        simp [«-collect_all/1-fun-0-/2», «error?/1», «==/2», «tuple_size/1», «element/2», «reason/1», value, passed])
    (.list []) trivial
  rw [← List.foldl_filter, gathered, List.append_nil] at read
  simp only [«collect_all/1», Except.pure_eq_ok, Except.ok_bind, ← Term.list_nil, read, lists_reversed,
    List.reverse_reverse]
  cases errors : results.filter (!passed ·) with
  | nil =>
    have all : ∀ result ∈ results, passed result = true := by simpa using errors
    simp [«==/2», collect_values (depth := depth) fun result member => of_passed (all result member),
      List.filter_eq_self.mpr all]
  | cons head tail => simp [«==/2»]

theorem find_none {check reason : Term} (checks : «is_function/2» check (.integer 1) = .ok (.atom "true"))
    (reasons : «is_function/2» reason (.integer 1) = .ok (.atom "true")) {elements : List Term}
    (good : ∀ element ∈ elements, (dispatcher depth).pure check #[element] = .ok (.atom "false")) :
    «find_error/3» (dispatcher (depth + 1)) (.list elements) check reason = .ok (.atom "ok") := by
  have read := while_waits (d := dispatcher (depth + 1)) (elements := elements) (state := .atom "ok") .nil
    (step := .function false "Elixir.Shoddy.Result" "-find_error/3-fun-0-" 2 #[check, reason])
    (fun element member => by simp [«-find_error/3-fun-0-/4», good element member]) rfl
  rw [as_list] at read
  simp [«find_error/3», checks, reasons, read, while_empty]

theorem find_first {check reason : Term} (checks : «is_function/2» check (.integer 1) = .ok (.atom "true"))
    (reasons : «is_function/2» reason (.integer 1) = .ok (.atom "true")) {before rest : List Term} {first message : Term}
    (good : ∀ element ∈ before, (dispatcher depth).pure check #[element] = .ok (.atom "false"))
    (bad : (dispatcher depth).pure check #[first] = .ok (.atom "true"))
    (gives : (dispatcher depth).pure reason #[first] = .ok message) :
    «find_error/3» (dispatcher (depth + 1)) (.list (before ++ first :: rest)) check reason =
      .ok (.tuple #[.atom "error", message]) := by
  have read := while_waits (d := dispatcher (depth + 1)) (elements := before) (state := .atom "ok") (.list (first :: rest))
    (step := .function false "Elixir.Shoddy.Result" "-find_error/3-fun-0-" 2 #[check, reason])
    (fun element member => by simp [«-find_error/3-fun-0-/4», good element member]) rfl
  have stop := while_stops (d := dispatcher (depth + 1)) (last := first) (state := .atom "ok") (.list rest)
    (step := .function false "Elixir.Shoddy.Result" "-find_error/3-fun-0-" 2 #[check, reason])
    (out := .tuple #[.atom "error", message]) (by simp [«-find_error/3-fun-0-/4», bad, gives])
  rw [Term.list_cons, stop] at read
  rw [joined, Term.list_cons]
  simp [«find_error/3», checks, reasons, read]

theorem reduce_ok_joined {first : List Term} {second state step result : Term}
    (listed : «is_list/1» second = .ok (.atom "true"))
    (made : «reduce_ok/3» (dispatcher (depth + 1)) (first.foldr .cons second) state step = .ok result) :
    «reduce_both/4» (dispatcher (depth + 1)) (.list first) second state step = .ok result := by
  have binary : «is_function/2» step (.integer 2) = .ok (.atom "true") := by
    cases step <;> simp [«reduce_ok/3», «is_function/2»] at made ⊢
    split at made <;> simp_all
  have reduces (values state : Term) : «reduce_ok/3» (dispatcher (depth + 1)) values state step =
      Elixir.Enum.«reduce_while/3» (dispatcher (depth + 1)) values (.tuple #[.atom "ok", state])
        (.function false "Elixir.Shoddy.Result" "-reduce_ok/3-fun-0-" 2 #[step]) := by
    simp [«reduce_ok/3», binary]
  rw [reduces, reduce_joined _ _ _ _ listed] at made
  simp only [«reduce_both/4», reduces]
  exact made

end Results
