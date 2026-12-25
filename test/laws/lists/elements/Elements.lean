module

public import ListIndex
public import Elixir.Shoddy.ListsLawsTest

@[expose] public section

namespace ListTerms

open Lynx Erlang.erlang

/-- The result of `toggle/2` as a Lean list. -/
def toggled (xs : List Term) (x : Term) : List Term :=
  if xs.any (fun y => decide (Same y x)) then xs.filter (fun y => !decide (Same y x)) else xs ++ [x]

theorem toggle_list (depth : Nat) (xs : List Term) (x : Term) :
    Elixir.Shoddy.Lists.«toggle/2» (table (depth + 1)) (.list xs) x = .ok (.list (toggled xs x)) := by
  have found := any_list (table (depth + 1))
    (.function false "Elixir.Shoddy.Lists" "-toggle/2-fun-0-" 1 #[x]) (fun y => decide (Same y x)) xs
    (fun y _ => by simp [Elixir.Shoddy.Lists.«-toggle/2-fun-0-/2», exact])
  have rejected := reject_list (table (depth + 1))
    (.function false "Elixir.Shoddy.Lists" "-toggle/2-fun-1-" 1 #[x]) (fun y => decide (Same y x)) xs
    (fun y _ => by simp [Elixir.Shoddy.Lists.«-toggle/2-fun-1-/2», exact])
  have added := «++/2_lists» xs [x]
  unfold toggled
  cases there : xs.any (fun y => decide (Same y x)) <;> rw [there] at found <;>
    simp [Elixir.Shoddy.Lists.«toggle/2», found, rejected] at added ⊢
  exact added

theorem move_list (depth : Nat) (xs : List Term) (source target : Nat) (first : source < xs.length)
    (second : target < xs.length) :
    Elixir.Shoddy.Lists.«move/3» (table (depth + 1)) (.list xs) (.integer source) (.integer target) =
      .ok (.list ((xs.eraseIdx source).insertIdx target xs[source])) := by
  have inside : ∀ index ∈ [Term.integer source, .integer target],
      «>=/2» index (.integer xs.length) = .ok (bool false) := by
    have low : ¬ (xs.length : Int) ≤ source := by omega
    have high : ¬ (xs.length : Int) ≤ target := by omega
    simp [low, high]
  have none := find_list (table (depth + 1))
    (.function false "Elixir.Shoddy.Lists" "-move/3-fun-0-" 1 #[.integer xs.length]) (fun _ => false)
    [.integer source, .integer target]
    (fun index member => by simp [Elixir.Shoddy.Lists.«-move/3-fun-0-/2», inside index member])
  have popped := pop_at_list xs source first
  have placed := insert_at_list (xs.eraseIdx source) target xs[source]
    (by rw [List.length_eraseIdx_of_lt first]; omega)
  simp at none
  simp [Elixir.Shoddy.Lists.«move/3», none, popped, placed]

theorem index_of {xs : List Term} {value : Term}
    (requires : Elixir.Shoddy.ListsLawsTest.«index?/2» (.list xs) value = .ok (.atom "true")) :
    ∃ index : Nat, value = .integer index ∧ index < xs.length := by
  simp only [Elixir.Shoddy.ListsLawsTest.«index?/2», Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨number, positive⟩, inside⟩ := requires
  cases value <;> simp at number
  rename_i index
  simp at positive inside
  exact ⟨index.toNat, by simp [Int.toNat_of_nonneg positive], by omega⟩

theorem list_of_index {list value : Term}
    (requires : Elixir.Shoddy.ListsLawsTest.«index?/2» list value = .ok (.atom "true")) :
    ∃ xs, list = .list xs := by
  simp only [Elixir.Shoddy.ListsLawsTest.«index?/2», Lynx.Except.andAlso_eq_true, Lynx.Except.bind_eq_ok] at requires
  obtain ⟨-, count, counted, -⟩ := requires
  exact of_list counted

theorem insertIdx_eraseIdx_self (xs : List Term) (index : Nat) (inside : index < xs.length) :
    (xs.eraseIdx index).insertIdx index xs[index] = xs := by
  induction xs generalizing index with
  | nil => simp at inside
  | cons x xs ih =>
    cases index with
    | zero => simp
    | succ index => simpa using ih index (by simpa using inside)

/-- The value of the first pair with the key, or the default. -/
def lookup (key default : Term) : List Term → Term
  | [] => default
  | .tuple ⟨[found, value]⟩ :: rest => if Same found key then value else lookup key default rest
  | _ :: rest => lookup key default rest

theorem key_get_list (xs : List Term) (key default : Term) :
    Elixir.Shoddy.Lists.«key_get/3» (.list xs) key default = .ok (lookup key default xs) := by
  have loop : Elixir.Shoddy.Lists.«find_pair/3» (.list xs) key default = .ok (lookup key default xs) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold lookup
      split
      · contradiction
      · rename_i found value rest equal
        cases equal
        by_cases same : Same found key <;> simp [Elixir.Shoddy.Lists.«find_pair/3», exact, same, ih]
      · rename_i other equal
        cases equal
        simp only [Elixir.Shoddy.Lists.«find_pair/3»]
        split
        · rename_i shape
          cases shape
          exact (other _ _ rfl).elim
        · simpa using ih
  simp [Elixir.Shoddy.Lists.«key_get/3», loop]

theorem lookup_append (xs ys : List Term) (key default : Term) :
    lookup key default (xs ++ ys) = lookup key (lookup key default ys) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append]
    unfold lookup
    split <;> simp_all

theorem lookup_pairs (pairs : List (Term × Term)) (key default : Term) :
    lookup key default (pairs.map fun entry => .tuple #[entry.1, entry.2]) =
      (Term.mapLookup pairs key).getD default := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    by_cases same : Same pair.1 key
    · have found : Term.compareExact (Term.fuel key pair.1) key pair.1 = .eq := same.symm
      simp [lookup, same, Term.mapLookup, found]
    · have missing : ¬ Term.compareExact (Term.fuel key pair.1) key pair.1 = .eq := fun equal => same (Same.symm equal)
      simp only [Term.mapLookup] at ih
      simp [lookup, same, Term.mapLookup, missing, ih]

/-- Each element of the list in a tuple with its index. -/
def numbered : List Term → Int → List Term
  | [], _ => []
  | x :: xs, offset => .tuple #[x, .integer offset] :: numbered xs (offset + 1)

theorem cycle_next_list (depth : Nat) (xs : List Term) (current : Term) (index : Nat)
    (found : xs.findIdx? (fun x => decide (Same x current)) = some index) :
    Elixir.Shoddy.Lists.«cycle_next/2» (table (depth + 1)) (.list xs) current =
      .ok (xs[(index + 1) % xs.length]?.getD (.atom "nil")) := by
  have searched := find_index_list (table (depth + 1))
    (.function false "Elixir.Shoddy.Lists" "-cycle_next/2-fun-0-" 1 #[current])
    (fun x => decide (Same x current)) xs
    (fun x _ => by simp [Elixir.Shoddy.Lists.«-cycle_next/2-fun-0-/2», exact])
  have counted := «length/1_list» xs
  have next := at_list (table (depth + 1)) xs ((index + 1) % xs.length)
  cases xs with
  | nil => simp at found
  | cons x xs =>
    rw [found] at searched
    have some_length : ((x :: xs).length : Int) ≠ 0 := by simp; omega
    have positive : (0 : Int) ≤ index + 1 := by omega
    simp only [Elixir.Shoddy.Lists.«cycle_next/2», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, searched,
      indexTerm, counted, «+/2_integers», «rem/2_nonneg» _ _ positive some_length]
    exact_mod_cast next

end ListTerms
