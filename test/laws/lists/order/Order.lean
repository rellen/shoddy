module

public import ListMap
public import Elixir.Shoddy.ListsLawsTest

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang

/-- The result of a comparison as an atom. -/
def orderTerm : Ordering → Term
  | .lt => .atom "lt"
  | .eq => .atom "eq"
  | .gt => .atom "gt"

/-- A key without a module that compares the values. -/
def Plain (spec : Term) : Prop :=
  ∃ fn, spec = .tuple #[.atom "asc", fn, .atom "nil"] ∨ spec = .tuple #[.atom "desc", fn, .atom "nil"]

theorem compare_plain (d : Dispatcher) (a b : Term) :
    Elixir.Shoddy.Lists.«compare/3» d a b (.atom "nil") = .ok (orderTerm (Term.compare (Term.fuel a b) a b)) := by
  cases order : Term.compare (Term.fuel a b) a b <;>
    simp [Elixir.Shoddy.Lists.«compare/3», «</2», «>/2», order, orderTerm]

theorem compare_values_reverse (d : Dispatcher) (f g : Term → Term) (specs : List Term)
    (plain : ∀ spec ∈ specs, Plain spec) :
    ∃ order, Elixir.Shoddy.Lists.«compare_values/3» d (.list (specs.map f)) (.list (specs.map g)) (.list specs) =
        .ok (orderTerm order) ∧
      Elixir.Shoddy.Lists.«compare_values/3» d (.list (specs.map g)) (.list (specs.map f)) (.list specs) =
        .ok (orderTerm order.swap) := by
  induction specs with
  | nil => exact ⟨.eq, rfl, rfl⟩
  | cons spec specs ih =>
    obtain ⟨rest, first, second⟩ := ih fun spec member => plain spec (.tail _ member)
    have swapped := Term.compare_swap (g spec) (f spec)
    obtain ⟨fn, rfl | rfl⟩ := plain spec (.head _) <;>
      cases order : Term.compare (Term.fuel (f _) (g _)) (f _) (g _) <;>
      rw [order] at swapped <;> simp only [Ordering.swap] at swapped <;>
      simp only [List.map_cons, Elixir.Shoddy.Lists.«compare_values/3», compare_plain, order, swapped, orderTerm] <;>
      first
        | exact ⟨rest, first, second⟩
        | exact ⟨.lt, rfl, rfl⟩
        | exact ⟨.gt, rfl, rfl⟩

theorem guarded {condition : Except Lynx.Exception Term} {body next : Unit → Except Lynx.Exception Term} {value : Term}
    (returned : Lynx.Except.guard condition body next = .ok value) :
    condition = .ok (.atom "true") ∧ body () = .ok value ∨ next () = .ok value := by
  simp only [Lynx.Except.guard_eq, Lynx.Except.tryWith] at returned
  split at returned
  · split at returned
    · exact .inl ⟨rfl, returned⟩
    · exact .inr returned
  · cases returned
  · exact .inr returned

theorem direction {value : Term} {rest : Except Lynx.Exception Term}
    (accepted : Lynx.Except.tryWith
      (do
        let known ← Lynx.Except.andAlso (.ok (Term.isMember value [.atom "asc", .atom "desc"])) rest
        «=:=/2» known (.atom "true"))
      (fun result => .ok result) (fun _ => .ok (.atom "false")) = .ok (.atom "true")) :
    value = .atom "asc" ∨ value = .atom "desc" := by
  by_cases first : value = .atom "asc"
  · exact .inl first
  · by_cases second : value = .atom "desc"
    · exact .inr second
    · simp [first, second, «=:=/2»] at accepted

theorem plain_spec (d : Dispatcher) (key spec : Term)
    (returned : Elixir.Shoddy.Lists.«key_spec!/1» d key = .ok spec) : Plain spec := by
  have unloaded (name loaded : Term) : Elixir.Shoddy.Lists.«compare_module!/1» d name ≠ .ok loaded := by
    simp [Elixir.Shoddy.Lists.«compare_module!/1», Elixir.Code.«ensure_loaded?/1», Lynx.Except.cutoff]
  have silent (value : Term) : Elixir.Kernel.«inspect/1» value = Lynx.Except.cutoff "Kernel.inspect/2" := by
    simp [Elixir.Kernel.«inspect/1», Elixir.Kernel.«inspect/2»]
  unfold Elixir.Shoddy.Lists.«key_spec!/1» at returned
  rcases guarded returned with ⟨-, built⟩ | returned
  · cases built
    exact ⟨_, .inl rfl⟩
  · dsimp only at returned
    split at returned
    · rcases guarded returned with ⟨accepted, built⟩ | returned
      · cases built
        rcases direction accepted with rfl | rfl
        · exact ⟨_, .inl rfl⟩
        · exact ⟨_, .inr rfl⟩
      · simp [silent, Lynx.Except.cutoff] at returned
    · split at returned
      · rcases guarded returned with ⟨-, built⟩ | returned
        · simp only [Lynx.Except.bind_eq_ok] at built
          obtain ⟨loaded, called, -⟩ := built
          exact absurd called (unloaded _ _)
        · simp [silent, Lynx.Except.cutoff] at returned
      · simp [silent, Lynx.Except.cutoff] at returned

/-- Each element is in order with the next element. -/
def chain (le : Term → Term → Bool) : List Term → Bool
  | x :: y :: rest => le x y && chain le (y :: rest)
  | _ => true

theorem chain_iff {le : Term → Term → Bool} (trans : ∀ a b c, le a b → le b c → le a c) (xs : List Term) :
    chain le xs = true ↔ xs.Pairwise fun a b => le a b = true := by
  induction xs with
  | nil => simp [chain]
  | cons x xs ih =>
    cases xs with
    | nil => simp [chain]
    | cons y ys =>
      rw [chain, Bool.and_eq_true, ih, List.pairwise_cons (a := x)]
      constructor
      · rintro ⟨first, rest⟩
        refine ⟨fun z member => ?_, rest⟩
        rcases List.mem_cons.mp member with rfl | member
        · exact first
        · exact trans _ _ _ first ((List.pairwise_cons.mp rest).1 z member)
      · exact fun ⟨first, rest⟩ => ⟨first y (.head _), rest⟩

/-- The terms are equal with the operator `==/2`. -/
def Equal (a b : Term) : Prop := Term.compare (Term.fuel a b) a b = .eq

instance (a b : Term) : Decidable (Equal a b) := inferInstanceAs (Decidable (_ = _))

theorem equal_iff (a b : Term) : Equal a b ↔ Term.sortLE a b = true ∧ Term.sortLE b a = true := by
  simp only [Equal, Term.sortLE]
  rw [Term.compare_swap b a]
  cases Term.compare (Term.fuel a b) a b <;> simp

/-- The two lists have the same length, and the elements at each position are equal with `==/2`. -/
def Alike : List Term → List Term → Prop
  | [], [] => True
  | x :: xs, y :: ys => Equal x y ∧ Alike xs ys
  | _, _ => False

instance : (xs ys : List Term) → Decidable (Alike xs ys)
  | [], [] => .isTrue trivial
  | x :: xs, y :: ys =>
    let : Decidable (Alike xs ys) := instDecidableAlike xs ys
    inferInstanceAs (Decidable (Equal x y ∧ Alike xs ys))
  | [], _ :: _ => .isFalse id
  | _ :: _, [] => .isFalse id

theorem equal_lists (xs ys : List Term) : Equal (.list xs) (.list ys) ↔ Alike xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [Equal, Alike]
    | cons y ys =>
      simp only [Alike, iff_false, Equal]
      intro equal
      have := (Term.compare_eq_nil _).mp (Term.compare_eq_symm equal)
      simp at this
  | cons x xs ih =>
    cases ys with
    | nil => simp [Equal, Alike]
    | cons y ys =>
      have rest := ih ys
      simp only [Equal] at rest
      simp [Equal, Alike, Term.compare_cons, Ordering.then_eq_eq, rest]

theorem alike_of_counts {xs ys : List Term} (first : Term.Ascending xs) (second : Term.Ascending ys)
    (counts : ∀ z, xs.countP (fun x => decide (Equal x z)) = ys.countP fun y => decide (Equal y z)) : Alike xs ys := by
  have least {x y : Term} {xs : List Term} (ascending : Term.Ascending (x :: xs))
      (some : 0 < (x :: xs).countP fun z => decide (Equal z y)) : Term.sortLE x y = true := by
    obtain ⟨z, member, equal⟩ := List.countP_pos_iff.mp some
    have below := ((equal_iff z y).mp (by simpa using equal)).1
    rcases List.mem_cons.mp member with rfl | member
    · exact below
    · exact Term.sortLE_trans _ _ _ ((List.pairwise_cons.mp ascending).1 z member) below
  have self (x : Term) (xs : List Term) : 0 < (x :: xs).countP fun z => decide (Equal z x) :=
    List.countP_pos_iff.mpr ⟨x, .head _, by simp [Equal]⟩
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => trivial
    | cons y ys => exact absurd (self y ys) (by simp [← counts y])
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd (self x xs) (by simp [counts x])
    | cons y ys =>
      have equal : Equal x y := (equal_iff x y).mpr
        ⟨least first (by rw [counts]; exact self y ys), least second (by rw [← counts]; exact self x xs)⟩
      refine ⟨equal, ih (List.pairwise_cons.mp first).2 (List.pairwise_cons.mp second).2 fun z => ?_⟩
      have tests : Equal x z ↔ Equal y z :=
        ⟨Term.compare_eq_trans (Term.compare_eq_symm equal), Term.compare_eq_trans equal⟩
      have both := counts z
      simp only [List.countP_cons, tests] at both
      omega

theorem ascending_of_alike {xs ys : List Term} (ascending : Term.Ascending xs) (alike : Alike xs ys) :
    Term.Ascending ys := by
  rw [Term.Ascending, ← chain_iff Term.sortLE_trans] at ascending ⊢
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Alike, chain]
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      cases xs with
      | nil => cases ys <;> simp_all [Alike, chain]
      | cons x' xs =>
        cases ys with
        | nil => rfl
        | cons y' ys =>
          simp only [chain, Bool.and_eq_true] at ascending ⊢
          have low := ((equal_iff x y).mp alike.1).2
          have high := ((equal_iff x' y').mp alike.2.1).1
          exact ⟨Term.sortLE_trans _ _ _ (Term.sortLE_trans _ _ _ low ascending.1) high, ih ascending.2 alike.2⟩

/-- The sorted list is equal to a permutation of the list only if the permutation is in order. -/
theorem sort_alike {xs ys : List Term} (same : ys.Perm xs) : Alike (Term.sort xs) ys ↔ Term.Ascending ys :=
  ⟨ascending_of_alike (Term.ascending_sort xs), fun ascending =>
    alike_of_counts (Term.ascending_sort xs) ascending fun _ => ((Term.sort_perm xs).trans same.symm).countP_eq _⟩

theorem Alike.append {as bs xs ys : List Term} (first : Alike as xs) (second : Alike bs ys) :
    Alike (as ++ bs) (xs ++ ys) := by
  induction as generalizing xs with
  | nil => cases xs <;> simp_all [Alike]
  | cons a as ih =>
    cases xs with
    | nil => simp [Alike] at first
    | cons x xs => exact ⟨first.1, ih first.2⟩

theorem Alike.reverse {xs ys : List Term} (alike : Alike xs ys) : Alike xs.reverse ys.reverse := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Alike]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Alike] at alike
    | cons y ys => simpa using (ih alike.2).append (bs := [x]) (ys := [y]) ⟨alike.1, trivial⟩

theorem equal_result (xs ys : List Term) :
    «==/2» (.list xs) (.list ys) = .ok (bool (decide (Equal (.list xs) (.list ys)))) := by
  have test : Term.equal (Term.fuel (.list xs) (.list ys)) (.list xs) (.list ys) = decide (Equal (.list xs) (.list ys)) :=
    Term.equal_eq_decide _ _ _
  rw [«==/2», test]
  cases decide (Equal (.list xs) (.list ys)) <;> rfl

theorem in_order_list (d : Dispatcher) (fn : Term) (le : Term → Term → Bool)
    (xs : List Term)
    (tests : ∀ a ∈ xs, ∀ b ∈ xs, d.pure fn #[a, b] = .ok (bool (le a b))) :
    Elixir.Shoddy.Lists.«pairs_in_order?/2» d (.list xs) fn = .ok (bool (chain le xs)) := by
  induction xs with
  | nil => simp [Elixir.Shoddy.Lists.«pairs_in_order?/2», chain]
  | cons x xs ih =>
    cases xs with
    | nil => simp [Elixir.Shoddy.Lists.«pairs_in_order?/2», chain]
    | cons y ys =>
      have first := tests x (.head _) y (.tail _ (.head _))
      have rest := ih fun a one b two => tests a (.tail _ one) b (.tail _ two)
      cases ordered : le x y <;> simp [Elixir.Shoddy.Lists.«pairs_in_order?/2», first, ordered, rest, chain]

theorem sorted_ascending (depth : Nat) (xs : List Term) :
    Elixir.Shoddy.Lists.«sorted?/2» (table (depth + 1)) (.list xs) (.atom "asc") =
      .ok (bool (decide (Alike (Term.sort xs) xs))) := by
  have tested := in_order_list (table (depth + 1)) (.function true "erlang" "=<" 2 #[]) Term.sortLE xs
    (fun a _ b _ => by cases order : Term.sortLE a b <;> simp only [Term.sortLE] at order <;> simp [Elixir.Shoddy.Lists.«erlang:=</2», «=</2», order])
  have ordered := (chain_iff Term.sortLE_trans xs).trans (sort_alike (.refl xs)).symm
  have equal : chain Term.sortLE xs = decide (Alike (Term.sort xs) xs) := by simp [← ordered]
  rw [equal] at tested
  have chosen : Elixir.Shoddy.Lists.«in_order_fun!/1» (table (depth + 1)) (.atom "asc") =
      .ok (.function true "erlang" "=<" 2 #[]) := by
    rw [Elixir.Shoddy.Lists.«in_order_fun!/1».eq_def]
    rfl
  simp [Elixir.Shoddy.Lists.«sorted?/2», chosen, tested]

theorem sorted_descending (depth : Nat) (xs : List Term) :
    Elixir.Shoddy.Lists.«sorted?/2» (table (depth + 1)) (.list xs) (.atom "desc") =
      .ok (bool (decide (Alike (Term.sort xs).reverse xs))) := by
  have tested := in_order_list (table (depth + 1)) (.function true "erlang" ">=" 2 #[]) (fun a b => Term.sortLE b a) xs
    (fun a _ b _ => by
      cases order : Term.sortLE b a <;> simp only [Term.sortLE] at order <;> simp [Elixir.Shoddy.Lists.«erlang:>=/2», «>=/2_eq», «=</2», order])
  have ordered := chain_iff (le := fun a b => Term.sortLE b a) (fun a b c first second =>
    Term.sortLE_trans c b a second first) xs
  have reversed : xs.Pairwise (fun a b => Term.sortLE b a = true) ↔ Term.Ascending xs.reverse := List.pairwise_reverse.symm
  rw [reversed, ← sort_alike (List.reverse_perm xs)] at ordered
  have turned : Alike (Term.sort xs) xs.reverse ↔ Alike (Term.sort xs).reverse xs :=
    ⟨fun alike => by simpa using alike.reverse, fun alike => by simpa using alike.reverse⟩
  have equal : chain (fun a b => Term.sortLE b a) xs = decide (Alike (Term.sort xs).reverse xs) := by
    simp [← turned, ← ordered]
  rw [equal] at tested
  have chosen : Elixir.Shoddy.Lists.«in_order_fun!/1» (table (depth + 1)) (.atom "desc") =
      .ok (.function true "erlang" ">=" 2 #[]) := by
    rw [Elixir.Shoddy.Lists.«in_order_fun!/1».eq_def]
    rfl
  simp [Elixir.Shoddy.Lists.«sorted?/2», chosen, tested]

end ListTerms
