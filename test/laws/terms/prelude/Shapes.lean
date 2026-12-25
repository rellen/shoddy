module

public import Lynx
public import Lynx.Modules.Erlang.erlang

@[expose] public section

namespace Shapes

open Lynx Lynx.Conversions

/-- The kinds of term that a shape shows as one word. -/
inductive Kind where
  | binary | bitstring | integer | float | pid | reference | function | empty_list | list

/-- The form of a term with no atom and no name of a module. -/
inductive Form where
  | word : Kind → Form
  | map : Nat → Form
  | tuple : Nat → Form
  | parts : List Form → Form

def Kind.name : Kind → String
  | .binary => "binary"
  | .bitstring => "bitstring"
  | .integer => "integer"
  | .float => "float"
  | .pid => "pid"
  | .reference => "reference"
  | .function => "function"
  | .empty_list => "empty_list"
  | .list => "list"

def Kind.text : Kind → List UInt8
  | .binary => [98, 105, 110, 97, 114, 121]
  | .bitstring => [98, 105, 116, 115, 116, 114, 105, 110, 103]
  | .integer => [105, 110, 116, 101, 103, 101, 114]
  | .float => [102, 108, 111, 97, 116]
  | .pid => [112, 105, 100]
  | .reference => [114, 101, 102, 101, 114, 101, 110, 99, 101]
  | .function => [102, 117, 110, 99, 116, 105, 111, 110]
  | .empty_list => [91, 93]
  | .list => [108, 105, 115, 116]

/-- The digits of a number. -/
def digits (n : Nat) : List UInt8 := signedRadix 10 n

mutual
/-- The bytes that `shape/2` returns for the form. -/
def Form.text : Form → List UInt8
  | .word kind => kind.text
  | .map n => [109, 97, 112, 40] ++ (digits n ++ [41])
  | .tuple n => [116, 117, 112, 108, 101, 40] ++ (digits n ++ [41])
  | .parts forms => 123 :: (joined forms ++ [125])

/-- The texts of the forms, with a comma and a space between them. -/
def joined : List Form → List UInt8
  | [] => []
  | form :: rest => form.text ++ after rest

def after : List Form → List UInt8
  | [] => []
  | form :: rest => 44 :: 32 :: (form.text ++ after rest)
end

mutual
/-- The term that `form/2` returns for the form. -/
def Form.term : Form → Term
  | .word kind => .atom kind.name
  | .map n => .tuple #[.atom "map", .integer n]
  | .tuple n => .tuple #[.atom "tuple", .integer n]
  | .parts forms => terms forms

def terms : List Form → Term
  | [] => .nil
  | form :: rest => .cons form.term (terms rest)
end

theorem Kind.name_inj {a b : Kind} (same : a.name = b.name) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Kind.name] at same)

mutual
theorem Form.term_inj : ∀ {a b : Form}, a.term = b.term → a = b
  | .word a, .word b, same => by
    simp only [Form.term, Term.atom.injEq] at same
    rw [Kind.name_inj same]
  | .map a, .map b, same => by
    simp only [Form.term, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq] at same
    rw [Int.ofNat_inj.mp same.2.1]
  | .tuple a, .tuple b, same => by
    simp only [Form.term, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq] at same
    rw [Int.ofNat_inj.mp same.2.1]
  | .parts a, .parts b, same => by rw [terms_inj same]
  | .word _, .map _, same | .word _, .tuple _, same | .map _, .word _, same | .map _, .tuple _, same
  | .tuple _, .word _, same | .tuple _, .map _, same => by simp [Form.term] at same
  | .parts a, .word _, same | .parts a, .map _, same | .parts a, .tuple _, same
  | .word _, .parts a, same | .map _, .parts a, same | .tuple _, .parts a, same => by
    cases a <;> simp [Form.term, terms] at same

theorem terms_inj : ∀ {a b : List Form}, terms a = terms b → a = b
  | [], [], _ => rfl
  | [], _ :: _, same | _ :: _, [], same => by simp [terms] at same
  | a :: as, b :: bs, same => by
    simp only [terms, Term.cons.injEq] at same
    rw [Form.term_inj same.1, terms_inj same.2]
end

mutual
theorem Form.canonical : ∀ form : Form, Term.Canonical form.term
  | .word _ => .atom _
  | .map _ | .tuple _ => .tuple _ (by simp; exact ⟨.atom _, .integer _⟩)
  | .parts forms => canonical_terms forms

theorem canonical_terms : ∀ forms : List Form, Term.Canonical (terms forms)
  | [] => .nil
  | form :: rest => .cons _ _ form.canonical (canonical_terms rest)
end

theorem digits_range (n : Nat) : ∀ d ∈ digits n, 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
  obtain ⟨first, rest, text, range, -⟩ := Erlang.erlang.integer_to_binary_decimal n
  have positive : ¬ (n : Int) < 0 := by omega
  simp [Erlang.erlang.«integer_to_binary/1», positive] at text
  rw [digits, text]
  exact range

theorem digits_inj {n m : Nat} (same : digits n = digits m) : n = m := by
  have first := Erlang.erlang.binary_to_integer_integer_to_binary n
  have second := Erlang.erlang.binary_to_integer_integer_to_binary m
  unfold digits at same
  simp only [Erlang.erlang.«integer_to_binary/1», same] at first second
  rw [first] at second
  simpa [Int.ofNat_inj] using second

/-- A byte that is not in two texts shows the end of each text. -/
theorem end_inj {c : UInt8} : ∀ {a b x y : List UInt8}, c ∉ a → c ∉ b →
    a ++ c :: x = b ++ c :: y → a = b ∧ x = y
  | [], [], _, _, _, _, same => by simpa using same
  | [], _ :: _, _, _, _, out, same => by simp at same out; exact absurd same.1 out.1
  | _ :: _, [], _, _, out, _, same => by simp at same out; exact absurd same.1.symm out.1
  | _ :: a, _ :: b, _, _, left, right, same => by
    simp only [List.cons_append, List.cons.injEq] at same
    have tails := end_inj (fun h => left (List.mem_cons_of_mem _ h))
      (fun h => right (List.mem_cons_of_mem _ h)) same.2
    exact ⟨by rw [same.1, tails.1], tails.2⟩

theorem size_inj {n m : Nat} {x y : List UInt8}
    (same : digits n ++ 41 :: x = digits m ++ 41 :: y) : n = m ∧ x = y := by
  have out (n : Nat) : (41 : UInt8) ∉ digits n := fun h => absurd (digits_range n _ h).1 (by decide)
  have := end_inj (out n) (out m) same
  exact ⟨digits_inj this.1, this.2⟩

theorem Kind.text_inj {a b : Kind} {x y : List UInt8} (same : a.text ++ x = b.text ++ y) :
    a = b ∧ x = y := by
  cases a <;> cases b <;> simp [Kind.text] at same ⊢ <;> exact same

/-- No text of a form starts with a closed brace. -/
theorem Form.text_open (form : Form) (x y : List UInt8) : form.text ++ x ≠ 125 :: y := by
  cases form with
  | word kind => cases kind <;> simp [Form.text, Kind.text]
  | _ => simp [Form.text]

mutual
/-- No text of a form is the start of the text of a different form. -/
theorem Form.text_inj : ∀ {a b : Form} {x y : List UInt8}, a.text ++ x = b.text ++ y → a = b ∧ x = y
  | .word a, .word b, _, _, same => by
    obtain ⟨rfl, rest⟩ := Kind.text_inj same
    exact ⟨rfl, rest⟩
  | .map a, .map b, _, _, same | .tuple a, .tuple b, _, _, same => by
    simp only [Form.text, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq, true_and] at same
    obtain ⟨rfl, rest⟩ := size_inj same
    exact ⟨rfl, rest⟩
  | .parts [], .parts [], _, _, same => by simpa [Form.text, joined] using same
  | .parts [], .parts (b :: _), _, _, same => by
    simp only [Form.text, joined, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq,
      true_and] at same
    exact absurd same.symm (b.text_open _ _)
  | .parts (a :: _), .parts [], _, _, same => by
    simp only [Form.text, joined, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq,
      true_and] at same
    exact absurd same (a.text_open _ _)
  | .parts (a :: as), .parts (b :: bs), _, _, same => by
    simp only [Form.text, joined, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq,
      true_and] at same
    have heads := Form.text_inj same
    have tails := after_inj heads.2
    exact ⟨by rw [heads.1, tails.1], tails.2⟩
  | .word a, .map _, _, _, same | .word a, .tuple _, _, _, same | .word a, .parts _, _, _, same => by
    cases a <;> simp [Form.text, Kind.text] at same
  | .map _, .word b, _, _, same | .tuple _, .word b, _, _, same | .parts _, .word b, _, _, same => by
    cases b <;> simp [Form.text, Kind.text] at same
  | .map _, .tuple _, _, _, same | .map _, .parts _, _, _, same | .tuple _, .map _, _, _, same
  | .tuple _, .parts _, _, _, same | .parts _, .map _, _, _, same | .parts _, .tuple _, _, _, same => by
    simp [Form.text] at same

theorem after_inj : ∀ {a b : List Form} {x y : List UInt8},
    after a ++ 125 :: x = after b ++ 125 :: y → a = b ∧ x = y
  | [], [], _, _, same => by simpa [after] using same
  | [], _ :: _, _, _, same | _ :: _, [], _, _, same => by simp [after] at same
  | a :: as, b :: bs, _, _, same => by
    simp only [after, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at same
    have heads := Form.text_inj same
    have tails := after_inj heads.2
    exact ⟨by rw [heads.1, tails.1], tails.2⟩
end

end Shapes
