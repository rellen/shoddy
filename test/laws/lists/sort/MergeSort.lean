module

public import ListMap
public import StableOrder
public import Erlang.lists
public import Erlang.program

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang Erlang.lists

variable {α : Type} {le : α → α → Bool} {encode : α → Term} {fn : Term}

/-- The function returns the boolean `le` of each two elements. -/
def Compares (d : Dispatcher) (fn : Term) (encode : α → Term) (le : α → α → Bool) : Prop :=
  ∀ a b, d.pure fn #[encode a, encode b] = .ok (bool (le a b))

abbrev encoded (encode : α → Term) (xs : List α) : Term := .list (xs.map encode)

mutual

theorem merge_first {d : Dispatcher} (compares : Compares d fn encode le) (xs : List α) (y : α) (ys done : List α) :
    «fmerge2_1/5» d (encoded encode xs) (encode y) fn (encoded encode ys) (encoded encode done) =
      .ok (encoded encode ((List.merge xs (y :: ys) le).reverse ++ done)) := by
  cases xs with
  | nil =>
    have turned := «reverse/2_lists» (ys.map encode) (encode y :: done.map encode)
    simp [encoded, «fmerge2_1/5»] at turned ⊢
    exact turned
  | cons x xs =>
    cases before : le x y
    · have next := merge_second compares x xs ys (y :: done)
      simp [encoded, «fmerge2_1/5», compares x y, before] at next ⊢
      exact next
    · have next := merge_first compares xs y ys (x :: done)
      simp [encoded, «fmerge2_1/5», compares x y, before] at next ⊢
      exact next
termination_by xs.length + ys.length

theorem merge_second {d : Dispatcher} (compares : Compares d fn encode le) (x : α) (xs ys done : List α) :
    «fmerge2_2/5» d (encode x) (encoded encode xs) fn (encoded encode ys) (encoded encode done) =
      .ok (encoded encode ((List.merge (x :: xs) ys le).reverse ++ done)) := by
  cases ys with
  | nil =>
    have turned := «reverse/2_lists» (xs.map encode) (encode x :: done.map encode)
    simp [encoded, «fmerge2_2/5»] at turned ⊢
    exact turned
  | cons y ys =>
    cases before : le x y
    · have next := merge_second compares x xs ys (y :: done)
      simp [encoded, «fmerge2_2/5», compares x y, before] at next ⊢
      exact next
    · have next := merge_first compares xs y ys (x :: done)
      simp [encoded, «fmerge2_2/5», compares x y, before] at next ⊢
      exact next
termination_by xs.length + ys.length

end

mutual

theorem merge_first_reversed {d : Dispatcher} (compares : Compares d fn encode le) (xs : List α) (y : α)
    (ys done : List α) :
    «rfmerge2_1/5» d (encoded encode xs) (encode y) fn (encoded encode ys) (encoded encode done) =
      .ok (encoded encode ((List.merge (y :: ys) xs fun a b => le b a).reverse ++ done)) := by
  cases xs with
  | nil =>
    have turned := «reverse/2_lists» (ys.map encode) (encode y :: done.map encode)
    simp [encoded, «rfmerge2_1/5»] at turned ⊢
    exact turned
  | cons x xs =>
    cases before : le x y
    · have next := merge_first_reversed compares xs y ys (x :: done)
      simp [encoded, «rfmerge2_1/5», compares x y, before] at next ⊢
      exact next
    · have next := merge_second_reversed compares x xs ys (y :: done)
      simp [encoded, «rfmerge2_1/5», compares x y, before] at next ⊢
      exact next
termination_by xs.length + ys.length

theorem merge_second_reversed {d : Dispatcher} (compares : Compares d fn encode le) (x : α) (xs ys done : List α) :
    «rfmerge2_2/5» d (encode x) (encoded encode xs) fn (encoded encode ys) (encoded encode done) =
      .ok (encoded encode ((List.merge ys (x :: xs) fun a b => le b a).reverse ++ done)) := by
  cases ys with
  | nil =>
    have turned := «reverse/2_lists» (xs.map encode) (encode x :: done.map encode)
    simp [encoded, «rfmerge2_2/5»] at turned ⊢
    exact turned
  | cons y ys =>
    cases before : le x y
    · have next := merge_first_reversed compares xs y ys (x :: done)
      simp [encoded, «rfmerge2_2/5», compares x y, before] at next ⊢
      exact next
    · have next := merge_second_reversed compares x xs ys (y :: done)
      simp [encoded, «rfmerge2_2/5», compares x y, before] at next ⊢
      exact next
termination_by xs.length + ys.length

end

/-- Each run has an element and is in order. -/
def Runs (le : α → α → Bool) (runs : List (List α)) : Prop := ∀ run ∈ runs, run ≠ [] ∧ Ordered le run

/-- The run has the elements of the two runs, and it is in order. -/
def Merged (le : α → α → Bool) (first second run : List α) : Prop :=
  run ≠ [] ∧ Ordered le run ∧ Stable le run (first ++ second)

theorem merge_some {xs ys : List α} (some : xs ≠ [] ∨ ys ≠ []) : List.merge xs ys le ≠ [] := by
  intro none
  have count := (List.merge_perm_append (le := le) (xs := xs) (ys := ys)).length_eq
  rw [none, List.length_append] at count
  rcases some with some | some <;> have := List.length_pos_iff.mpr some <;> simp at count <;> omega

theorem merged (order : Preorder le) {first second : List α} (some : second ≠ [])
    (left : Ordered le first) (right : Ordered le second) : Merged le first second (List.merge first second le) :=
  ⟨merge_some (.inr some),
    merge_ordered order left right, fun z => by rw [merge_filter order z _ _ left, List.filter_append]⟩

theorem merged_reversed (order : Preorder le) {first second : List α} (some : second ≠ [])
    (left : Ordered le first.reverse) (right : Ordered le second.reverse) :
    Merged le first.reverse second.reverse (List.merge second first fun a b => le b a).reverse := by
  have left := List.pairwise_reverse.mp left
  have right := List.pairwise_reverse.mp right
  refine ⟨fun none => merge_some (.inl some) (List.reverse_eq_nil_iff.mp none), List.pairwise_reverse.mpr (merge_ordered order.flip right left), fun z => ?_⟩
  have kept := merge_filter order.flip z second first right
  simp only [show tied (fun a b => le b a) z = tied le z from funext fun _ => tied_flip _ _] at kept
  simp [kept]

theorem Runs.merge {before after : List (List α)} {first second run : List α} (merged : Merged le first second run)
    (runs : Runs le (before ++ first :: second :: after)) :
    Runs le (before ++ run :: after) ∧
      Stable le (before ++ run :: after).flatten (before ++ first :: second :: after).flatten := by
  constructor
  · intro other member
    rcases List.mem_append.mp member with member | member
    · exact runs other (by simp [member])
    · rcases List.mem_cons.mp member with rfl | member
      · exact ⟨merged.1, merged.2.1⟩
      · exact runs other (by simp [member])
  · have middle := (Stable.refl (le := le) before.flatten).append (merged.2.2.append (Stable.refl after.flatten))
    simpa using middle

/-- The runs that `fmergel/4` merges, in the order of the input. -/
def waiting (up : Bool) (runs done : List (List α)) : List (List α) :=
  if up then done.reverse.map List.reverse ++ runs else runs.reverse ++ done.map List.reverse

/-- The runs that `rfmergel/4` merges, in the order of the input. -/
def waitingReversed (up : Bool) (runs done : List (List α)) : List (List α) :=
  if up then runs.reverse.map List.reverse ++ done else done.reverse ++ runs.map List.reverse

def mode (up : Bool) : Term := .atom (if up then "asc" else "desc")

abbrev encodedRuns (encode : α → Term) (runs : List (List α)) : Term := .list (runs.map (encoded encode))

theorem merge_runs (order : Preorder le) (base : Nat)
    (compares : ∀ depth, base ≤ depth → Compares (table depth) fn encode le) (up : Bool) (size : Nat) :
    ∀ runs done : List (List α), 0 < runs.length + done.length →
      (3 * runs.length + 5 * done.length ≤ size → Runs le (waiting up runs done) →
        ∃ ys, «fmergel/4» (table (base + size)) (encodedRuns encode runs) (encodedRuns encode done) fn (mode up) =
          .ok (encoded encode ys) ∧ Ordered le ys ∧ Stable le ys (waiting up runs done).flatten) ∧
      (3 * runs.length + 5 * done.length + 1 ≤ size → Runs le (waitingReversed up runs done) →
        ∃ ys, «rfmergel/4» (table (base + size)) (encodedRuns encode runs) (encodedRuns encode done) fn (mode up) =
          .ok (encoded encode ys) ∧ Ordered le ys ∧ Stable le ys (waitingReversed up runs done).flatten) := by
  induction size with
  | zero => intro runs done some; constructor <;> omega
  | succ size ih =>
    have compares := compares (base + size) (by omega)
    intro runs done some
    constructor
    · intro enough good
      rcases runs with _ | ⟨first, _ | ⟨second, runs⟩⟩
      · simp only [List.length_nil] at some enough
        obtain ⟨ys, returned, ordered, stable⟩ := (ih done [] (by simp; omega)).2 (by simp; omega)
          (by cases up <;> simpa [waiting, waitingReversed] using good)
        refine ⟨ys, ?_, ordered, by cases up <;> simpa [waiting, waitingReversed] using stable⟩
        cases up <;> simp [table, Dispatcher.ofTable, Dispatcher.step, mode, encodedRuns, encoded, «fmergel/4»] at returned ⊢ <;> exact returned
      · cases done with
        | nil =>
          have kept := good first (by cases up <;> simp [waiting])
          refine ⟨first, ?_, kept.2, by cases up <;> simp [waiting, Stable.refl]⟩
          cases up <;> simp [table, Dispatcher.ofTable, Dispatcher.step, mode, encodedRuns, encoded, «fmergel/4»]
        | cons last done =>
          simp only [List.length_nil, List.length_cons] at some enough
          obtain ⟨ys, returned, ordered, stable⟩ := (ih (first.reverse :: last :: done) [] (by simp)).2 (by simp; omega)
            (by cases up <;> simpa [waiting, waitingReversed] using good)
          refine ⟨ys, ?_, ordered, by cases up <;> simpa [waiting, waitingReversed] using stable⟩
          cases up <;> simp [table, Dispatcher.ofTable, Dispatcher.step, mode, encodedRuns, encoded, «fmergel/4»] at returned ⊢ <;>
            simp [returned]
      · simp only [List.length_cons] at enough
        cases up with
        | true =>
          simp only [waiting, ite_true] at good
          have some := (good second (by simp)).1
          have made := merged order some (good first (by simp)).2 (good second (by simp)).2
          obtain ⟨good, kept⟩ := good.merge made
          obtain ⟨y, second, rfl⟩ := List.exists_cons_of_ne_nil some
          have called := merge_first compares first y second []
          obtain ⟨ys, returned, ordered, stable⟩ := (ih runs ((List.merge first (y :: second) le).reverse :: done) (by simp; omega)).1
            (by simp; omega) (by simpa [waiting] using good)
          refine ⟨ys, ?_, ordered, stable.trans (by simpa [waiting] using kept)⟩
          simp [table, Dispatcher.ofTable, Dispatcher.step, mode, encodedRuns, encoded, «fmergel/4»] at called returned ⊢
          simp [called, returned]
        | false =>
          simp only [waiting, Bool.false_eq_true, ite_false, List.reverse_cons, List.append_assoc, List.singleton_append] at good
          have some := (good first (by simp)).1
          have made := merged order some (good second (by simp)).2 (good first (by simp)).2
          obtain ⟨good, kept⟩ := good.merge made
          obtain ⟨y, first, rfl⟩ := List.exists_cons_of_ne_nil some
          have called := merge_first compares second y first []
          obtain ⟨ys, returned, ordered, stable⟩ := (ih runs ((List.merge second (y :: first) le).reverse :: done) (by simp; omega)).1
            (by simp; omega) (by simpa [waiting] using good)
          refine ⟨ys, ?_, ordered, stable.trans (by simpa [waiting] using kept)⟩
          simp [table, Dispatcher.ofTable, Dispatcher.step, mode, encodedRuns, encoded, «fmergel/4»] at called returned ⊢
          simp [called, returned]
    · intro enough good
      rcases runs with _ | ⟨first, _ | ⟨second, runs⟩⟩
      · simp only [List.length_nil] at some enough
        obtain ⟨ys, returned, ordered, stable⟩ := (ih done [] (by simp; omega)).1 (by simp; omega)
          (by cases up <;> simpa [waiting, waitingReversed] using good)
        refine ⟨ys, ?_, ordered, by cases up <;> simpa [waiting, waitingReversed] using stable⟩
        cases up <;> simp [table, Dispatcher.ofTable, Dispatcher.step, mode, encodedRuns, encoded, «rfmergel/4»] at returned ⊢ <;> exact returned
      · simp only [List.length_nil, List.length_cons] at some enough
        obtain ⟨ys, returned, ordered, stable⟩ := (ih (first.reverse :: done) [] (by simp)).1 (by simp; omega)
          (by cases up <;> simpa [waiting, waitingReversed] using good)
        refine ⟨ys, ?_, ordered, by cases up <;> simpa [waiting, waitingReversed] using stable⟩
        cases up <;> simp [table, Dispatcher.ofTable, Dispatcher.step, mode, encodedRuns, encoded, «rfmergel/4»] at returned ⊢ <;>
          simp [returned]
      · simp only [List.length_cons] at enough
        cases up with
        | true =>
          simp only [waitingReversed, ite_true, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            List.append_assoc, List.singleton_append] at good
          have some := (good first.reverse (by simp)).1
          have made := merged_reversed order (by simpa using some) (good second.reverse (by simp)).2 (good first.reverse (by simp)).2
          obtain ⟨good, kept⟩ := good.merge made
          obtain ⟨y, first, rfl⟩ := List.exists_cons_of_ne_nil (by simpa using some)
          have called := merge_first_reversed compares second y first []
          obtain ⟨ys, returned, ordered, stable⟩ :=
            (ih runs ((List.merge (y :: first) second fun a b => le b a).reverse :: done) (by simp; omega)).2
              (by simp; omega) (by simpa [waitingReversed] using good)
          refine ⟨ys, ?_, ordered, stable.trans (by simpa [waitingReversed] using kept)⟩
          simp [table, Dispatcher.ofTable, Dispatcher.step, mode, encodedRuns, encoded, «rfmergel/4»] at called returned ⊢
          simp [called, returned]
        | false =>
          simp only [waitingReversed, Bool.false_eq_true, ite_false, List.map_cons] at good
          have some := (good second.reverse (by simp)).1
          have made := merged_reversed order (by simpa using some) (good first.reverse (by simp)).2 (good second.reverse (by simp)).2
          obtain ⟨good, kept⟩ := good.merge made
          obtain ⟨y, second, rfl⟩ := List.exists_cons_of_ne_nil (by simpa using some)
          have called := merge_first_reversed compares first y second []
          obtain ⟨ys, returned, ordered, stable⟩ :=
            (ih runs ((List.merge (y :: second) first fun a b => le b a).reverse :: done) (by simp; omega)).2
              (by simp; omega) (by simpa [waitingReversed] using good)
          refine ⟨ys, ?_, ordered, stable.trans (by simpa [waitingReversed] using kept)⟩
          simp [table, Dispatcher.ofTable, Dispatcher.step, mode, encodedRuns, encoded, «rfmergel/4»] at called returned ⊢
          simp [called, returned]

end ListTerms
