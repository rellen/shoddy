module

public import Steps

@[expose] public section

namespace Points

open Lynx Lynx.Term

/-- The values of a stream from `e`, one unit apart, before the point `b`. -/
inductive Slots (span : Span) (b : Int) : List (Term × Term) → List Term → Prop
  | stop {e n p} : Naive e n p → ¬ n < b → Slots span b e []
  | step {e e' n p xs} : Naive e n p → n < b →
      (∀ depth, Erlang.erlang.«apply/3» (m := Except Exception) (Dispatcher.ofTable Erlang.program.fun_table (depth + 1))
        (.atom "Elixir.NaiveDateTime") (.atom "add") (Term.list [.map e, .integer 1, .atom span.name]) =
          .ok (.map e')) →
      Naive e' (n + span.length) p → Slots span b e' xs → Slots span b e (.map e :: xs)

theorem slots (span : Span) (b : Int) {p} (count : Nat) : ∀ {e n}, Naive e n p → b - n ≤ count →
    ∃ xs, Slots span b e xs := by
  induction count with
  | zero => exact fun naive close => ⟨[], .stop naive (by omega)⟩
  | succ count more =>
    intro e n naive close
    by_cases before : n < b
    · obtain ⟨e', added, next⟩ := add_unit naive span
      obtain ⟨xs, rest⟩ := more next (by cases span <;> simp only [Span.length] <;> omega)
      exact ⟨_, .step naive before added next rest⟩
    · exact ⟨[], .stop naive before⟩

/-- The function that makes the next value of the stream. -/
abbrev advance (span : Span) : Term :=
  .function false "Elixir.Stream" "-iterate/2-fun-0-" 1
    #[.function false "Elixir.Shoddy.DateTimes" "-stream/3-fun-1-" 1 #[.atom "Elixir.NaiveDateTime", .atom span.name]]

/-- The function that adds a value to the list until a value is not before the last value. -/
abbrev collect (last : List (Term × Term)) : Term :=
  .function false "Elixir.Stream" "-take_while/2-fun-0-" 2
    #[.function false "Elixir.Enumerable.Stream" "-reduce/3-fun-0-" 2
        #[.function false "Elixir.Enum" "-reverse/1-anonymous-1-" 2
          #[.function false "Elixir.Enum" "-reverse/1-fun-0-" 2 #[]]],
      .function false "Elixir.Shoddy.DateTimes" "-stream/3-fun-0-" 1 #[.map last, .atom "Elixir.NaiveDateTime"]]

theorem collect_returns {depth e last n b} (at_ : At e .naive n) (atLast : At last .naive b) (acc : Term) :
    (Dispatcher.ofTable Erlang.program.fun_table (depth + 4)).pure (collect last) #[.map e, Term.list [acc]] =
      if n < b then .ok (.tuple #[.atom "cont", Term.list [.cons (.map e) acc]])
      else .ok (.tuple #[.atom "halt", Term.list [acc]]) := by
  refine (Erlang.program.«Elixir.Stream:-take_while/2-fun-0-/2».pure ..).trans ?_
  have before : (Dispatcher.ofTable Erlang.program.fun_table (depth + 3)).pure
      (.function false "Elixir.Shoddy.DateTimes" "-stream/3-fun-0-" 1 #[.map last, .atom "Elixir.NaiveDateTime"])
      #[.map e] = .ok (truth (n < b)) :=
    (Erlang.program.«Elixir.Shoddy.DateTimes:-stream/3-fun-0-/1».pure ..).trans
      (library_before (depth := depth + 1) at_ atLast)
  unfold Elixir.Stream.«-take_while/2-fun-0-/4»
  rw [before]
  by_cases early : n < b
  · simp [early, Elixir.Enumerable.Stream.«-reduce/3-fun-0-/3», Elixir.Enum.«-reverse/1-anonymous-1-/3»,
      Elixir.Enum.«-reverse/1-fun-0-/2»]
  · simp [early]

/-- The list that has the given values before it, in the reverse order. -/
def prepend (xs : List Term) (acc : Term) : Term := xs.foldl (fun acc x => .cons x acc) acc

theorem unfold_returns {span last b e xs} (atLast : At last .naive b) (values : Slots span b e xs) :
    ∀ state acc, (∀ depth, (Dispatcher.ofTable Erlang.program.fun_table (depth + 4)).pure (advance span) #[state] =
        .ok (.tuple #[.map e, .tuple #[.atom "next", .map e]])) →
      ∀ depth, Elixir.Stream.«do_unfold/4» (Dispatcher.ofTable Erlang.program.fun_table (depth + 4)) state
        (advance span) (.tuple #[.atom "cont", Term.list [acc]]) (collect last) =
          .ok (.tuple #[.atom "halted", Term.list [prepend xs acc]]) := by
  induction values with
  | stop naive late =>
    intro state acc arrives depth
    rw [Elixir.Stream.«do_unfold/4»]
    simp [arrives, collect_returns naive.at atLast, late, prepend]
    rw [Elixir.Stream.«do_unfold/4»]
    simp
  | step naive early added _ _ more =>
    intro state acc arrives depth
    rw [Elixir.Stream.«do_unfold/4»]
    simp [arrives, collect_returns naive.at atLast, early]
    refine more _ _ (fun depth => ?_) depth
    have := added (depth + 1)
    simp [Elixir.Stream.«-iterate/2-fun-0-/2», Elixir.Shoddy.DateTimes.«-stream/3-fun-1-/3», this]

theorem prepend_eq (xs : List Term) (acc : List Term) : prepend xs (Term.list acc) = Term.list (xs.reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs more => simpa [prepend] using more (x :: acc)

theorem reversed (xs : List Term) : Erlang.lists.«reverse/1» (Term.list xs) = .ok (Term.list xs.reverse) := by
  match xs with
  | [] | [_] | [_, _] => rfl
  | a :: b :: c :: rest => exact (Erlang.lists.«reverse/2_lists» (c :: rest) [b, a]).trans (by simp)

theorem iterated (value : Term) (next : List Term) :
    Elixir.Stream.«iterate/2» value (.function false "Elixir.Shoddy.DateTimes" "-stream/3-fun-1-" 1 ⟨next⟩) =
      .ok (.function false "Elixir.Stream" "-unfold/2-fun-0-" 2 #[.tuple #[.atom "ok", value],
        .function false "Elixir.Stream" "-iterate/2-fun-0-" 1
          #[.function false "Elixir.Shoddy.DateTimes" "-stream/3-fun-1-" 1 ⟨next⟩]]) := by
  simp [Elixir.Stream.«iterate/2», Elixir.Stream.«unfold/2», Erlang.erlang.«is_function/2»]

theorem lazy (captured captured' : List Term) :
    Elixir.Stream.«take_while/2» (.function false "Elixir.Stream" "-unfold/2-fun-0-" 2 ⟨captured⟩)
        (.function false "Elixir.Shoddy.DateTimes" "-stream/3-fun-0-" 1 ⟨captured'⟩) =
      .ok (.map [(.atom "__struct__", .atom "Elixir.Stream"), (.atom "accs", .nil), (.atom "done", .atom "nil"),
        (.atom "enum", .function false "Elixir.Stream" "-unfold/2-fun-0-" 2 ⟨captured⟩),
        (.atom "funs", Term.list [.function false "Elixir.Stream" "-take_while/2-fun-1-" 1
          #[.function false "Elixir.Shoddy.DateTimes" "-stream/3-fun-0-" 1 ⟨captured'⟩]])]) := by
  simp [Elixir.Stream.«take_while/2», Erlang.erlang.«is_function/2», getMapKeys]

theorem values_returns {span last b e n p xs} (naive : Naive e n p) (atLast : At last .naive b)
    (values : Slots span b e xs) (depth : Nat) :
    Elixir.Shoddy.DateTimesLawsTest.«values/3» (Dispatcher.ofTable Erlang.program.fun_table (depth + 6)) (.map e)
      (.map last) (.atom span.name) = .ok (Term.list xs) := by
  have struct := naive.at.struct
  have struct' := atLast.struct
  have unfolded := unfold_returns atLast values (.tuple #[.atom "ok", .map e]) .nil
    (fun depth => by simp [Elixir.Stream.«-iterate/2-fun-0-/2»]) depth
  have stream : Elixir.Shoddy.DateTimes.«stream/3» (.map e) (.map last) (.atom span.name) =
      .ok (.map [(.atom "__struct__", .atom "Elixir.Stream"), (.atom "accs", .nil), (.atom "done", .atom "nil"),
        (.atom "enum", .function false "Elixir.Stream" "-unfold/2-fun-0-" 2
          #[.tuple #[.atom "ok", .map e], advance span]),
        (.atom "funs", Term.list [.function false "Elixir.Stream" "-take_while/2-fun-1-" 1
          #[.function false "Elixir.Shoddy.DateTimes" "-stream/3-fun-0-" 1
            #[.map last, .atom "Elixir.NaiveDateTime"]]])]) := by
    simp only [Kind.name] at struct struct'
    cases span <;>
      simp [Elixir.Shoddy.DateTimes.«stream/3», Span.name, getMapKeys_map, struct, struct', Erlang.erlang.«is_map_key/2»,
        Erlang.erlang.«map_get/2», Erlang.erlang.«==/2», Erlang.erlang.«=:=/2», Erlang.erlang.«and/2»,
        Erlang.erlang.«is_atom/1», iterated, lazy]
  have reduce : Elixir.Enumerable.Stream.«-do_reduce/3-fun-1-/3»
      (Dispatcher.ofTable Erlang.program.fun_table (depth + 5)) (collect last)
      (.function false "Elixir.Stream" "-unfold/2-fun-0-" 2 #[.tuple #[.atom "ok", .map e], advance span])
      (.tuple #[.atom "cont", .cons .nil .nil]) =
        .ok (.tuple #[.atom "halted", .cons (Term.list xs.reverse) .nil]) := by
    simp [Elixir.Enumerable.Stream.«-do_reduce/3-fun-1-/3», Elixir.Enumerable.Stream.«Enumerable.reduce/3»,
      Elixir.Enumerable.Stream.«Enumerable.impl_for!/1», Elixir.Enumerable.Stream.«Enumerable.impl_for/1»,
      Elixir.Enumerable.Function.«reduce/3», Erlang.erlang.«is_function/2», Elixir.Stream.«-unfold/2-fun-0-/4»]
    refine unfolded.trans ?_
    have := prepend_eq xs []
    simp at this
    simp [this]
  have empty : Erlang.lists.«reverse/1» .nil = .ok .nil := rfl
  simp only [Elixir.Shoddy.DateTimesLawsTest.«values/3», stream, Except.ok_bind]
  simp [Elixir.Enum.«to_list/1», Elixir.Enum.«reverse/1», getMapKeys_map, mapLookup, Elixir.Enumerable.«reduce/3»,
    Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», Elixir.Enumerable.Stream.«reduce/3»,
    Elixir.Enumerable.Stream.«do_reduce/3», Elixir.Enumerable.Stream.«-do_reduce/3-lists^foldl/2-/3»,
    Elixir.Enumerable.Stream.«-do_reduce/3-fun-0-/2», Elixir.Stream.«-take_while/2-fun-1-/2»,
    Elixir.Enumerable.Stream.«do_each/4», Elixir.Enumerable.Stream.«do_done/2», Erlang.erlang.«is_function/2»,
    Erlang.erlang.«element/2», empty, reduce, reversed]

/-- Each NaiveDateTime has the values of its stream. -/
theorem slots_from {e n p} (naive : Naive e n p) (span : Span) (b : Int) : ∃ xs, Slots span b e xs :=
  slots span b (b - n).toNat naive (by omega)

theorem next_value {e e' span} (struct : field e "__struct__" = some (.atom "Elixir.NaiveDateTime"))
    (added : ∀ depth, Erlang.erlang.«apply/3» (m := Except Exception)
      (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.atom "Elixir.NaiveDateTime") (.atom "add")
      (Term.list [.map e, .integer 1, .atom (Span.name span)]) = .ok (.map e')) (depth : Nat) :
    Elixir.Shoddy.DateTimesLawsTest.«next_value/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map e)
      (.atom span.name) = .ok (.map e') := by
  have called := (call_by_name (depth + 1) "Elixir.NaiveDateTime" "add" [.map e, .integer 1, .atom span.name]
    (by rfl)).symm.trans (added depth)
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at called
  simpa [Elixir.Shoddy.DateTimesLawsTest.«next_value/2», Elixir.Shoddy.DateTimesLawsTest.«arithmetic/1», getMapKeys_map,
    struct] using called

theorem same_point {e n k p q} (left : Naive e n p) (right : Naive e k q) : n = k := by
  cases left with | mk _ date time =>
  cases right with | mk _ date' time' =>
  have year := date.year.symm.trans date'.year
  have month := date.month.symm.trans date'.month
  have day := date.day.symm.trans date'.day
  have hour := time.hour.symm.trans time'.hour
  have minute := time.minute.symm.trans time'.minute
  have second := time.second.symm.trans time'.second
  have microsecond := time.microsecond.symm.trans time'.microsecond
  simp at year month day hour minute second microsecond
  simp only [year, month, day, hour, minute, second, microsecond.1]

theorem slots_between {depth span first last a b e xs} (atFirst : At first .naive a) (atLast : At last .naive b)
    (values : Slots span b e xs) : ∀ {n p}, Naive e n p → a ≤ n →
      Elixir.Shoddy.DateTimesLawsTest.«each_between?/3» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1))
        (Term.list xs) (.map first) (.map last) = .ok (.atom "true") := by
  induction values with
  | stop => intros; simp [Elixir.Shoddy.DateTimesLawsTest.«each_between?/3»]
  | @step e e' n p xs naive early _ next _ more =>
    intro n' p' naive' late
    obtain rfl := same_point naive naive'
    have rest := more next (by cases span <;> simp only [Span.length] <;> omega)
    simp [Elixir.Shoddy.DateTimesLawsTest.«each_between?/3», between naive.at atFirst atLast, early, late, rest]
