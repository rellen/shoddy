module

public import Graphemes.Table

@[expose] public section

set_option maxRecDepth 100000

namespace Graphemes

open Lynx Lynx.Term.Bitstring Erlang.unicode_util

theorem Step.local {k : Lynx.Term → Lynx.Term → Result} (s : ∀ n, Step n k) : ∀ n, Local n (reads k)
  | 0 => Local.zero (s 0).nil
  | n + 1 => (s n).run

theorem syllable_act (n : Nat) (acc : Lynx.Term) (c : Int) (low : 0 ≤ c) (high : c ≤ 1114111)
    (first : List UInt8 → Lynx.Term → Lynx.Term) (same : acc = .nil ∨ ∀ r y, first r y = y) :
    Act n fun r y => «gc_h_lv_lvt/3» (.cons (.integer c) (B r)) (first r y) acc := by
  unfold «gc_h_lv_lvt/3»
  refine Act.valid low high ?_
  act_table fun v r _ => «gc_h_V/2» (B r) (.cons (.integer v) acc)
  · exact fun v _ => .go (hangul_V n _)
  act_ranges fun r _ => «gc_h_T/2» (B r) (.cons (.integer c) acc)
  · exact .go (hangul_T n _)
  rcases same with rfl | same
  · exact .go (Step.local (fun n => extend_step n (.integer c)) n)
  simp only [same]
  cases acc with
  | nil => exact .go (Step.local (fun n => extend_step n (.integer c)) n)
  | cons g rest =>
    cases rest with
    | nil => exact (extend_step n g).acts c low high
    | _ => exact (extend2_step n _).acts c low high
  | _ => exact (extend2_step n _).acts c low high

theorem syllable_step (n : Nat) (acc : Lynx.Term) : Step n fun p y => «gc_h_lv_lvt/3» p y acc := by
  refine ⟨fun c low high => syllable_act n acc c low high (fun _ y => y) (.inr fun _ _ => rfl), fun y => ?_,
    fun y some_y no => ?_⟩
  · cases acc with
    | cons first rest =>
      cases rest with
      | nil => exact (extend_step n _).nil y
      | _ => exact (extend2_step n _).nil y
    | _ => exact (extend2_step n _).nil y
  · cases acc with
    | cons first rest =>
      cases rest with
      | nil => exact (extend_step n _).bad y some_y no
      | _ => exact (extend2_step n _).bad y some_y no
    | _ => exact (extend2_step n _).bad y some_y no

theorem hangul_L (n : Nat) : ∀ acc, Local n fun y => «gc_h_L/2» y acc := by
  induction n with
  | zero =>
    refine fun acc => ⟨?_, fun h => absurd h (Nat.lt_irrefl _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    show Stops («gc_h_L/2» (B []) acc) []
    rw [«gc_h_L/2».eq_def, cp_nil]
    exact (syllable_step 0 acc).nil []
  | succ n ih =>
    intro acc
    rw [show (fun y => «gc_h_L/2» y acc) = _ from funext fun y => «gc_h_L/2».eq_def y acc]
    change Local (n + 1) (reads fun p y => _)
    refine Step.run ⟨fun c low high => ?_, fun y => (syllable_step n acc).nil y,
      fun y some_y no => (syllable_step n acc).bad y some_y no⟩
    refine Act.guard (.go (ih _)) (Act.guard (.go (ih _)) ?_)
    act_table fun v r _ => «gc_h_V/2» (B r) (.cons (.integer v) acc)
    · exact fun v _ => .go (hangul_V n _)
    refine Act.guard (.go (hangul_V n _)) (Act.guard (.go (hangul_V n _)) (Act.guard (.go (hangul_V n _)) ?_))
    exact (syllable_step n acc).acts c low high

theorem Local.stop (n : Nat) (g : Lynx.Term) : Local n fun y => .ok (.cons g y) := by
  refine ⟨.inr ⟨_, _, rfl, .bytes _⟩, fun _ => .inl (.inr ⟨_, _, rfl, .bytes _⟩), fun y _ =>
    .inr ⟨[], y, rfl, .inl rfl, .inr ⟨_, _, rfl, .bytes _⟩, fun t' _ => .inr ⟨_, _, rfl, .bytes _⟩,
      .inl (.inr ⟨_, _, rfl, .bytes _⟩)⟩⟩

theorem Act.stop (n : Nat) (g : Lynx.Term) : Act n fun r _ => .ok (.cons g (B r)) :=
  .go (k := fun y => .ok (.cons g y)) (Local.stop n g)

theorem extend_all (n : Nat) (first : Lynx.Term) : Local n (reads fun p y => «gc_extend/3» p y first) :=
  Step.local (fun n => extend_step n first) n

/-- The function that reads the code point after a carriage return. -/
def afterReturn (p y : Lynx.Term) : Result :=
  match p with
  | .cons (.integer 10) r => .ok (.cons (.list [.integer 13, .integer 10]) r)
  | _ => .ok (.cons (.integer 13) y)

theorem return_local (n : Nat) : Local n (reads afterReturn) := by
  refine Step.local (fun n => ⟨fun c _ _ => ?_, fun y => ?_, fun y _ _ => ?_⟩) n
  · unfold afterReturn
    by_cases h : c = 10
    · subst h; exact .stop n _
    · simp only [Lynx.Term.cons.injEq, Lynx.Term.integer.injEq, h, false_and, imp_self, implies_true]
      exact .inr (.inl ⟨_, fun _ _ => rfl⟩)
  · exact .inr ⟨_, _, rfl, .bytes _⟩
  · exact .inr ⟨_, _, rfl, .bytes _⟩

def Prepend (n : Nat) := ∀ c : Int, Local n fun y => «gc_prepend/2» y (.integer c)

theorem first_act {n : Nat} (prepend : Prepend n) (c : Int) (low : 0 ≤ c) (high : c ≤ 1114111) :
    Act n fun r _ => «gc_1/2» (B r) (.integer c) := by
  rw [show (fun r (_ : Lynx.Term) => «gc_1/2» (B r) (.integer c)) = _ from
    funext fun r => funext fun _ => «gc_1/2».eq_def (B r) (.integer c)]
  act_table fun v r _ =>
    if v = 13 then reads afterReturn (B r) else
    if v = 169 ∨ v = 174 then «gc_ext_pict/2» (B r) (.list [.integer v]) else .ok (.cons (.integer v) (B r))
  · intro v _
    by_cases h : v = 13
    · simp only [h, ↓reduceIte]; exact .go (return_local n)
    by_cases h' : v = 169 ∨ v = 174
    · simp only [h, h', ↓reduceIte]; exact .go (ext_pict_local n _)
    · simp only [h, h', ↓reduceIte]; exact .stop n _
  refine Act.guard (.go (extend_all n (.integer c))) ?_
  refine Act.valid low high ?_
  act_table fun v r _ => .ok (.cons (.integer v) (B r))
  · exact fun v _ => .stop n _
  iterate 9 refine Act.guard (.stop n (.integer c)) ?_
  act_table fun v r _ => «gc_prepend/2» (B r) (.integer v)
  · exact fun v _ => .go (prepend v)
  iterate 2 refine Act.guard (.go (prepend c)) ?_
  iterate 2 refine Act.guard (.go (hangul_L n (.list [.integer c]))) ?_
  act_table fun v r _ => «gc_h_V/2» (B r) (.list [.integer v])
  · exact fun v _ => .go (hangul_V n _)
  iterate 3 refine Act.guard (.go (hangul_V n (.list [.integer c]))) ?_
  iterate 2 refine Act.guard (.go (hangul_T n (.list [.integer c]))) ?_
  refine Act.guard (syllable_act n .nil c low high (fun r _ => .cons (.integer c) (B r)) (.inl rfl)) ?_
  refine Act.guard (.go (regional_local n (.integer c))) ?_
  dsimp only
  cases pict : «is_ext_pict/1» (.integer c) with
  | error e => exact .raise n e
  | ok v =>
    simp only [Lynx.Except.ok_bind]
    split
    · exact .go (ext_pict_local n _)
    · cases consonant : «is_indic_consonant/1» (.integer c) with
      | error e => exact .raise n e
      | ok v =>
        simp only [Lynx.Except.ok_bind]
        split
        · exact .go (indic_local n _ _)
        · exact .go (extend_all n _)
        · exact .raise n _
    · exact .raise n _

/-- The end of the grapheme does not move if `k` changes only the grapheme. -/
theorem Stops.map {x : Result} {t : List UInt8} (f : Lynx.Term → Lynx.Term) (h : Stops x t)
    {k : Lynx.Term → Result}
    (same : ∀ g r, k (.cons g r) = .ok (.cons (f g) r)) : Stops (x >>= k) t := by
  rcases h with ⟨e, rfl⟩ | ⟨g, r, rfl, rest⟩
  · exact .inl ⟨e, rfl⟩
  · exact .inr ⟨f g, r, same g r, rest⟩

theorem Local.map {n : Nat} {a : Lynx.Term → Result} (h : Local n a) (f : Lynx.Term → Lynx.Term)
    {k : Lynx.Term → Result} (same : ∀ g r, k (.cons g r) = .ok (.cons (f g) r)) :
      Local n fun y => a y >>= k := by
  refine ⟨h.1.map f same, fun some => (h.2.1 some).imp (·.map f same) (·.map f same), fun y short => ?_⟩
  rcases h.2.2 y short with ⟨e, h⟩ | ⟨h', t, eq, whole, stops, cut, near⟩
  · exact .inl ⟨e, congrArg (· >>= k) h⟩
  · exact .inr ⟨h', t, eq, whole, stops.map f same, fun t' next => (cut t' next).map f same,
      near.imp (·.map f same) (·.map f same)⟩

theorem Act.local {n : Nat} {a : Lynx.Term → Result} (h : Act n fun r _ => a (B r)) : Local n a := by
  rcases h with ⟨k, h, eq⟩ | ⟨g, h⟩ | h
  · have eq r : a (B r) = k (B r) := eq r .nil
    simpa only [Local, eq] using h
  · have := (h [] (.cons .nil .nil)).symm.trans (h [] .nil)
    simp at this
  · have h r := h r .nil
    exact ⟨.inl (h _), fun _ => .inl (.inl (h _)), fun y _ => .inl (h y)⟩

theorem prepend_local (n : Nat) : Prepend n := by
  have nil (c : Int) : Stops («gc_prepend/2» (B []) (.integer c)) [] := by
    rw [«gc_prepend/2».eq_def, cp_nil]; exact .inr ⟨_, _, rfl, .nil⟩
  induction n with
  | zero => exact fun c => ⟨nil c, fun h => absurd h (Nat.lt_irrefl _),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro c
    refine Local.read (fun v r y =>
      «is_control/1» (.integer v) >>= fun control =>
        match control with
        | .atom "true" => .ok (.cons (.integer c) y)
        | .atom "false" => «gc_1/2» (B r) (.integer v) >>= fun next =>
          match next with
          | .cons (.integer g) r => .ok (.cons (.list [.integer c, .integer g]) r)
          | .cons g r => .ok (.cons (.cons (.integer c) g) r)
          | other => .error (.error (.tuple #[.atom "case_clause", other]))
        | other => .error (.error (.tuple #[.atom "case_clause", other])))
          (fun v low high => ?_) ?_ (nil c) ?_
    · cases «is_control/1» (.integer v) with
      | error e => exact .raise n e
      | ok control =>
        simp only [Lynx.Except.ok_bind]
        split
        · exact .inr (.inl ⟨_, fun _ _ => rfl⟩)
        · refine .go ((Act.local (a := fun y => «gc_1/2» y (.integer v))
            (first_act ih v low high)).map (fun g => match g with
            | .integer g => .list [.integer c, .integer g]
            | g => .cons (.integer c) g) ?_)
          intro g r; cases g <;> rfl
        · exact .raise n _
    · intro y v r found
      rw [«gc_prepend/2».eq_def, cp_some found]
      simp only [Lynx.Except.ok_bind]
      cases «is_control/1» (.integer v) with
      | error e => rfl
      | ok control =>
        simp only [Lynx.Except.ok_bind]
        split
        · rfl
        · cases «gc_1/2» (B r) (.integer v) with
          | error e => rfl
          | ok next =>
            cases next <;> try rfl
            case cons g r => cases g <;> rfl
        · split <;> simp_all
    · intro y some_y no
      rw [«gc_prepend/2».eq_def, cp_none some_y no]; exact .inr ⟨_, _, rfl, .bytes _⟩

end Graphemes
