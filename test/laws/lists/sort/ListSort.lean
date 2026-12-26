module

public import MergeSort

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang Erlang.lists

variable {α : Type} {le : α → α → Bool} {encode : α → Term} {fn : Term}

theorem Ordered.before {y z : α} {run : List α} (order : Preorder le) (first : le z y = true)
    (ordered : Ordered le (y :: run)) : Ordered le (z :: y :: run) := by
  refine List.pairwise_cons.mpr ⟨fun w member => ?_, ordered⟩
  rcases List.mem_cons.mp member with rfl | member
  · exact first
  · exact order.trans first ((List.pairwise_cons.mp ordered).1 w member)

theorem Ordered.apart {y z : α} {run : List α} (order : Preorder le) (last : le y z = false)
    (ordered : Ordered le (y :: run)) : ∀ w ∈ y :: run, tied le w z = false := by
  intro w member
  have first : le y w = true := by
    rcases List.mem_cons.mp member with rfl | member
    · exact order.refl _
    · exact (List.pairwise_cons.mp ordered).1 w member
  cases next : le w z
  · simp [tied, next]
  · simp [order.trans first next] at last

theorem apart_of_not {y z : α} (first : le y z = false) : tied le y z = false := by simp [tied, first]

theorem Stable.shift (order : Preorder le) (before after : List α) {xs : List α} {x : α}
    (apart : ∀ y ∈ xs, tied le y x = false) :
    Stable le (before ++ (x :: xs) ++ after) (before ++ (xs ++ [x]) ++ after) :=
  ((Stable.refl before).append (Stable.move order apart).symm).append (Stable.refl after)

/-- A step of the sort returns a list that is in order and that keeps the order of tied elements. -/
def Sorts (le : α → α → Bool) (encode : α → Term) (returned : Except Lynx.Exception Term) (xs : List α) : Prop :=
  ∃ ys, returned = .ok (encoded encode ys) ∧ Ordered le ys ∧ Stable le ys xs

theorem Sorts.of {returned : Except Lynx.Exception Term} {xs ys : List α} (sorts : Sorts le encode returned xs)
    (stable : Stable le xs ys) : Sorts le encode returned ys :=
  let ⟨result, value, ordered, kept⟩ := sorts
  ⟨result, value, ordered, kept.trans stable⟩

theorem Runs.cons {run : List α} {runs : List (List α)} (good : Runs le runs) (some : run ≠ [])
    (ordered : Ordered le run) : Runs le (run :: runs) := by
  intro other member
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨some, ordered⟩
  · exact good other member

theorem Runs.reversed_cons {run : List α} {runs : List (List α)} (good : Runs le (runs.map List.reverse)) (some : run ≠ [])
    (ordered : Ordered (fun a b => le b a) run) : Runs le ((run :: runs).map List.reverse) := by
  intro other member
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨by simpa using some, List.pairwise_reverse.mpr ordered⟩
  · exact good other member

theorem filled_run (x xs : Term) : «==/2» (.cons x xs) .nil = .ok (.atom "false") := by
  simp [«==/2»]

theorem ascending_runs (order : Preorder le) (base size : Nat)
    (compares : ∀ depth, base ≤ depth → Compares (table depth) fn encode le) (rest : List α) :
    ∀ (y x : α) (run : List α) (runs : List (List α)), Runs le (runs.map List.reverse) →
      Ordered (fun a b => le b a) (y :: x :: run) →
      (3 * (runs.length + rest.length) + 4 ≤ size →
        Sorts le encode («fsplit_1/6» (table (base + size)) (encode y) (encode x) fn (encoded encode rest)
          (encoded encode run) (encodedRuns encode runs))
          ((runs.reverse.map List.reverse).flatten ++ (y :: x :: run).reverse ++ rest)) ∧
      (∀ s, le x s = false → 3 * (runs.length + rest.length) + 7 ≤ size →
        Sorts le encode («fsplit_1_1/7» (table (base + size)) (encode y) (encode x) fn (encoded encode rest)
          (encoded encode run) (encodedRuns encode runs) (encode s))
          ((runs.reverse.map List.reverse).flatten ++ (y :: x :: run).reverse ++ s :: rest)) := by
  have calls := compares (base + size) (by omega)
  induction rest with
  | nil =>
    intro y x run runs good ordered
    have closed := good.reversed_cons (run := y :: x :: run) (by simp) ordered
    constructor
    · intro enough
      obtain ⟨ys, returned, kept⟩ := (merge_runs order base compares true size ((y :: x :: run) :: runs) [] (by simp)).2
        (by simp at enough ⊢; omega) (fun other member => closed other (by simpa [waitingReversed, or_comm] using member))
      refine ⟨ys, ?_, kept.1, by simpa [waitingReversed] using kept.2⟩
      simp [encoded, encodedRuns, mode, «fsplit_1/6»] at returned ⊢
      exact returned
    · intro s _ enough
      obtain ⟨ys, returned, kept⟩ := (merge_runs order base compares true size ([s] :: (y :: x :: run) :: runs) [] (by simp)).2
        (by simp at enough ⊢; omega) (fun other member =>
          (closed.reversed_cons (run := [s]) (by simp) (List.pairwise_singleton _ _)) other
            (by simpa [waitingReversed, or_comm, or_left_comm, or_assoc] using member))
      refine ⟨ys, ?_, kept.1, by simpa [waitingReversed] using kept.2⟩
      simp [encoded, encodedRuns, mode, «fsplit_1_1/7»] at returned ⊢
      exact returned
  | cons z rest ih =>
    intro y x run runs good ordered
    have closed := good.reversed_cons (run := y :: x :: run) (by simp) ordered
    have older := (List.pairwise_cons.mp ordered).2
    have low : le x y = true := (List.pairwise_cons.mp ordered).1 x (.head _)
    constructor
    · intro enough
      simp only [List.length_cons] at enough
      cases last : le y z
      · have high := order.total last
        cases middle : le x z
        · have first := order.total middle
          cases run with
          | nil =>
            have next := (ih y x [z] runs good (.before order.flip low (.before order.flip first (List.pairwise_singleton _ _)))).1 (by omega)
            have shift := Stable.shift order (runs.reverse.map List.reverse).flatten rest (xs := [x, y]) (x := z)
              (by simp [apart_of_not, middle, last])
            have next := next.of (by simpa using shift)
            simpa [encoded, encodedRuns, «fsplit_1/6», calls y z, calls x z, last, middle] using next
          | cons w run =>
            have next := (ih y x (w :: run) runs good ordered).2 z middle (by omega)
            simpa [encoded, encodedRuns, «fsplit_1/6», calls y z, calls x z, last, middle, filled_run] using next
        · have next := (ih y z (x :: run) runs good (.before order.flip high (.before order.flip middle older))).1 (by omega)
          have shift := Stable.shift order ((runs.reverse.map List.reverse).flatten ++ (x :: run).reverse) rest (xs := [y]) (x := z)
            (by simp [apart_of_not, last])
          have next := next.of (by simpa using shift)
          simpa [encoded, encodedRuns, «fsplit_1/6», calls y z, calls x z, last, middle] using next
      · have next := (ih z y (x :: run) runs good (.before order.flip last ordered)).1 (by omega)
        simpa [encoded, encodedRuns, «fsplit_1/6», calls y z, last] using next
    · intro s least enough
      simp only [List.length_cons] at enough
      have above {w : α} (upper : le x w = true) : tied le s w = false := by
        cases other : le w s
        · simp [tied, other]
        · simp [order.trans upper other] at least
      cases last : le y z
      · have high := order.total last
        cases middle : le x z
        · cases final : le s z
          · have next := (ih s z [] ((y :: x :: run) :: runs) closed
              (.before order.flip (order.total final) (List.pairwise_singleton _ _))).1 (by simp; omega)
            have shift := Stable.shift order ((runs.reverse.map List.reverse).flatten ++ (y :: x :: run).reverse) rest
              (xs := [s]) (x := z) (by simp [apart_of_not, final])
            have next := next.of (by simpa using shift)
            simpa [encoded, encodedRuns, «fsplit_1_1/7», calls y z, calls x z, calls s z, last, middle, final] using next
          · have next := (ih z s [] ((y :: x :: run) :: runs) closed
              (.before order.flip final (List.pairwise_singleton _ _))).1 (by simp; omega)
            simpa [encoded, encodedRuns, «fsplit_1_1/7», calls y z, calls x z, calls s z, last, middle, final] using next
        · have next := (ih y z (x :: run) runs good (.before order.flip high (.before order.flip middle older))).2 s
            (by
              cases other : le z s
              · rfl
              · simp [order.trans middle other] at least) (by omega)
          have shift := Stable.shift order ((runs.reverse.map List.reverse).flatten ++ (x :: run).reverse) rest
            (xs := [y, s]) (x := z) (by simp [apart_of_not, last, above middle])
          have next := next.of (by simpa using shift)
          simpa [encoded, encodedRuns, «fsplit_1_1/7», calls y z, calls x z, last, middle] using next
      · have next := (ih z y (x :: run) runs good (.before order.flip last ordered)).2 s
          (by
            cases other : le y s
            · rfl
            · simp [order.trans low other] at least) (by omega)
        have shift := Stable.shift order ((runs.reverse.map List.reverse).flatten ++ (y :: x :: run).reverse) rest
          (xs := [s]) (x := z) (by simp [above (order.trans low last)])
        have next := next.of (by simpa using shift)
        simpa [encoded, encodedRuns, «fsplit_1_1/7», calls y z, last] using next

theorem descending_runs (order : Preorder le) (base size : Nat)
    (compares : ∀ depth, base ≤ depth → Compares (table depth) fn encode le) (rest : List α) :
    ∀ (y x : α) (run : List α) (runs : List (List α)), Runs le runs → Ordered le (y :: x :: run) →
      (3 * (runs.length + rest.length) + 3 ≤ size →
        Sorts le encode («fsplit_2/6» (table (base + size)) (encode y) (encode x) fn (encoded encode rest)
          (encoded encode run) (encodedRuns encode runs))
          (runs.reverse.flatten ++ (y :: x :: run) ++ rest)) ∧
      (∀ s, le x s = true → 3 * (runs.length + rest.length) + 6 ≤ size →
        Sorts le encode («fsplit_2_1/7» (table (base + size)) (encode y) (encode x) fn (encoded encode rest)
          (encoded encode run) (encodedRuns encode runs) (encode s))
          (runs.reverse.flatten ++ (y :: x :: run) ++ s :: rest)) := by
  have calls := compares (base + size) (by omega)
  induction rest with
  | nil =>
    intro y x run runs good ordered
    have closed := good.cons (run := y :: x :: run) (by simp) ordered
    constructor
    · intro enough
      obtain ⟨ys, returned, kept⟩ := (merge_runs order base compares false size ((y :: x :: run) :: runs) [] (by simp)).1
        (by simp at enough ⊢; omega) (fun other member => closed other (by simpa [waiting, or_comm] using member))
      refine ⟨ys, ?_, kept.1, by simpa [waiting] using kept.2⟩
      simp [encoded, encodedRuns, mode, «fsplit_2/6»] at returned ⊢
      exact returned
    · intro s _ enough
      obtain ⟨ys, returned, kept⟩ := (merge_runs order base compares false size ([s] :: (y :: x :: run) :: runs) [] (by simp)).1
        (by simp at enough ⊢; omega) (fun other member =>
          (closed.cons (run := [s]) (by simp) (List.pairwise_singleton _ _)) other
            (by simpa [waiting, or_comm, or_left_comm, or_assoc] using member))
      refine ⟨ys, ?_, kept.1, by simpa [waiting] using kept.2⟩
      simp [encoded, encodedRuns, mode, «fsplit_2_1/7»] at returned ⊢
      exact returned
  | cons z rest ih =>
    intro y x run runs good ordered
    have closed := good.cons (run := y :: x :: run) (by simp) ordered
    have older := (List.pairwise_cons.mp ordered).2
    have low : le y x = true := (List.pairwise_cons.mp ordered).1 x (.head _)
    constructor
    · intro enough
      simp only [List.length_cons] at enough
      cases last : le y z
      · have next := (ih z y (x :: run) runs good (.before order (order.total last) ordered)).1 (by omega)
        have shift := Stable.shift order runs.reverse.flatten rest (Ordered.apart order last ordered)
        have next := next.of (by simpa using shift)
        simpa [encoded, encodedRuns, «fsplit_2/6», calls y z, last] using next
      · cases middle : le x z
        · have next := (ih y z (x :: run) runs good (.before order last (.before order (order.total middle) older))).1 (by omega)
          have shift := Stable.shift order (runs.reverse.flatten ++ [y]) rest (Ordered.apart order middle older)
          have next := next.of (by simpa using shift)
          simpa [encoded, encodedRuns, «fsplit_2/6», calls y z, calls x z, last, middle] using next
        · cases run with
          | nil =>
            have next := (ih y x [z] runs good (.before order low (.before order middle (List.pairwise_singleton _ _)))).1 (by omega)
            simpa [encoded, encodedRuns, «fsplit_2/6», calls y z, calls x z, last, middle] using next
          | cons w run =>
            have next := (ih y x (w :: run) runs good ordered).2 z middle (by omega)
            simpa [encoded, encodedRuns, «fsplit_2/6», calls y z, calls x z, last, middle, filled_run] using next
    · intro s least enough
      simp only [List.length_cons] at enough
      have above {w : α} (upper : le w s = true) (lower : le w z = false) : tied le s z = false := by
        cases other : le s z
        · simp [tied, other]
        · simp [order.trans upper other] at lower
      cases last : le y z
      · have next := (ih z y (x :: run) runs good (.before order (order.total last) ordered)).2 s (order.trans low least) (by omega)
        have shift := Stable.shift order runs.reverse.flatten rest (xs := y :: x :: run ++ [s]) (x := z) (by
          intro w member
          rcases List.mem_append.mp member with member | member
          · exact Ordered.apart order last ordered w member
          · rw [List.mem_singleton.mp member]
            exact above (order.trans low least) last)
        have next := next.of (by simpa using shift)
        simpa [encoded, encodedRuns, «fsplit_2_1/7», calls y z, last] using next
      · cases middle : le x z
        · have next := (ih y z (x :: run) runs good (.before order last (.before order (order.total middle) older))).2 s
            (order.trans (order.total middle) least) (by omega)
          have shift := Stable.shift order (runs.reverse.flatten ++ [y]) rest (xs := x :: run ++ [s]) (x := z) (by
            intro w member
            rcases List.mem_append.mp member with member | member
            · exact Ordered.apart order middle older w member
            · rw [List.mem_singleton.mp member]
              exact above least middle)
          have next := next.of (by simpa using shift)
          simpa [encoded, encodedRuns, «fsplit_2_1/7», calls y z, calls x z, last, middle] using next
        · cases final : le s z
          · have next := (ih z s [] ((y :: x :: run) :: runs) closed
              (.before order (order.total final) (List.pairwise_singleton _ _))).1 (by simp; omega)
            have shift := Stable.shift order (runs.reverse.flatten ++ (y :: x :: run)) rest (xs := [s]) (x := z)
              (by simp [apart_of_not, final])
            have next := next.of (by simpa using shift)
            simpa [encoded, encodedRuns, «fsplit_2_1/7», calls y z, calls x z, calls s z, last, middle, final] using next
          · have next := (ih s z [] ((y :: x :: run) :: runs) closed
              (.before order final (List.pairwise_singleton _ _))).1 (by simp; omega)
            simpa [encoded, encodedRuns, «fsplit_2_1/7», calls y z, calls x z, calls s z, last, middle, final] using next

/-- `lists:sort/2` returns the elements in order, and keeps the order of tied elements. -/
theorem sort_list (order : Preorder le) (base : Nat)
    (compares : ∀ depth, base ≤ depth → Compares (table depth) fn encode le)
    (arity : «is_function/2» fn (.integer 2) = .ok (.atom "true")) (xs : List α) (depth : Nat)
    (deep : base + 3 * xs.length ≤ depth) :
    Sorts le encode («sort/2» (table depth) fn (encoded encode xs)) xs := by
  obtain ⟨size, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_right_le deep)
  rcases xs with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · exact ⟨[], by simp [encoded, «sort/2», arity], .nil, .refl _⟩
  · exact ⟨[x], by simp [encoded, «sort/2», arity], List.pairwise_singleton _ _, .refl _⟩
  · have calls := compares (base + size) (by omega)
    simp only [List.length_cons] at deep
    cases first : le x y
    · have next := (descending_runs order base size compares rest y x [] [] (by simp [Runs])
        (.before order (order.total first) (List.pairwise_singleton _ _))).1 (by simp; omega)
      have shift := Stable.shift order [] rest (xs := [x]) (x := y) (by simp [apart_of_not, first])
      have next := next.of (by simpa using shift)
      simpa [encoded, encodedRuns, «sort/2», calls x y, first] using next
    · have next := (ascending_runs order base size compares rest y x [] [] (by simp [Runs])
        (.before order.flip first (List.pairwise_singleton _ _))).1 (by simp; omega)
      simpa [encoded, encodedRuns, «sort/2», calls x y, first] using next

end ListTerms
