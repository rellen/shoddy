module

public import Graphemes.Local
public meta import Lean.Elab.Tactic

@[expose] public section

namespace Graphemes

open Lynx Lynx.Term.Bitstring Erlang.unicode_util

theorem Act.dite {n : Nat} {p : Prop} [Decidable p] {a : p → List UInt8 → Term → Result}
    {b : ¬p → List UInt8 → Term → Result} (one : ∀ h, Act n (a h)) (two : ∀ h, Act n (b h)) :
    Act n fun r y => dite p (fun h => a h r y) (fun h => b h r y) := by
  by_cases h : p
  · simp only [h, ↓reduceDIte]; exact one h
  · simp only [h, ↓reduceDIte]; exact two h

theorem Act.guard {n : Nat} {c lo hi : Int} {a b : List UInt8 → Term → Result} (one : Act n a)
    (two : Act n b) :
    Act n fun r y => Lynx.Except.guard (Erlang.erlang.«is_integer/3» (.integer c) (.integer lo) (.integer hi))
      (fun _ => a r y) (fun _ => b r y) := by
  simp only [guard_range]
  by_cases h : lo ≤ c ∧ c ≤ hi
  · simp only [h, and_self, ↓reduceIte]; exact one
  · simp only [h, ↓reduceIte]; exact two

theorem guard_valid {c : Int} (low : 0 ≤ c) (high : c ≤ 1114111) (a b : Unit → Result) :
    Lynx.Except.guard
      (Lynx.Except.tryWith
        (do
          let _3 ← Erlang.erlang.«is_integer/3» (.integer c) (.integer 0) (.integer 1114111)
          Erlang.erlang.«=:=/2» _3 (.atom "false"))
        (fun vTry => pure vTry)
        (fun lynxException =>
          have _ := Lynx.Exception.classTerm lynxException
          have _ := Lynx.Exception.reason lynxException
          pure (.atom "false"))) a b = b () := by
  have : Erlang.erlang.«is_integer/3» (.integer c) (.integer 0) (.integer 1114111) = .ok Term.true := by
    simp [Erlang.erlang.«is_integer/3», low, high]
  rw [this]; rfl

theorem Act.valid {n : Nat} {c : Int} {a b : List UInt8 → Term → Result} (low : 0 ≤ c) (high : c ≤ 1114111)
    (h : Act n b) : Act n fun r y => Lynx.Except.guard
      (Lynx.Except.tryWith
        (do
          let _3 ← Erlang.erlang.«is_integer/3» (.integer c) (.integer 0) (.integer 1114111)
          Erlang.erlang.«=:=/2» _3 (.atom "false"))
        (fun vTry => pure vTry)
        (fun lynxException =>
          have _ := Lynx.Exception.classTerm lynxException
          have _ := Lynx.Exception.reason lynxException
          pure (.atom "false"))) (fun _ => a r y) (fun _ => b r y) := by
  simp only [guard_valid low high]; exact h

/-- A match on a list of code points, in the form that Lean compiles it to. -/
noncomputable def table (c : Int) (f : Int → Result) (other : Result) (values : List Int) : Result :=
  List.rec other (fun v _ rest => _root_.dite (c = v) (@Eq.ndrec_symm Int v (fun _ => Result) (f v) c)
    fun _ => rest) values

theorem Act.table {n : Nat} {c : Int} (f : Int → List UInt8 → Lynx.Term → Result)
    {b : List UInt8 → Lynx.Term → Result}
    (values : List Int) (one : ∀ v ∈ values, Act n (f v)) (two : Act n b) :
    Act n fun r y => Graphemes.table c (fun v => f v r y) (b r y) values := by
  induction values with
  | nil => exact two
  | cons v rest ih =>
    by_cases h : c = v
    · subst h; simpa [Graphemes.table] using one c (.head _)
    · simpa [Graphemes.table, h] using ih fun v m => one v (.tail _ m)

/-- A chain of guards on ranges of code points, in the form that Lynx translates it to. -/
noncomputable def ranges (c : Int) (yes other : Result) (values : List (Int × Int)) : Result :=
  List.rec other (fun v _ rest => Lynx.Except.guard
    (Erlang.erlang.«is_integer/3» (.integer c) (.integer v.1) (.integer v.2))
      (fun _ => yes) fun _ => rest) values

theorem Act.ranges {n : Nat} {c : Int} (f : List UInt8 → Lynx.Term → Result)
    {b : List UInt8 → Lynx.Term → Result}
    (values : List (Int × Int)) (one : Act n f) (two : Act n b) :
    Act n fun r y => Graphemes.ranges c (f r y) (b r y) values := by
  induction values with
  | nil => exact two
  | cons v rest ih => exact Act.guard one ih

open Lean Meta Elab Tactic

/-- Reads the parts of the goal, which is an `Act`, and applies `theorem_ f values`. -/
meta def applyTable (theorem_ : Name) (f : Lean.Term) (type : Expr → MetaM Expr) (element : Expr)
    (read : Expr → MetaM (Expr × Array Expr × Expr)) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let .app (.app _ n) body := (← instantiateMVars (← goal.getType)).consumeMData | throwError "The goal is not an `Act`."
  let f ← Tactic.elabTermEnsuringType f (← type (← inferType body))
  let (c, values, other) ← lambdaBoundedTelescope body 2 fun xs e => do
    let (c, values, other) ← read e
    if values.isEmpty then throwError "The goal is not a table."
    return (c, ← mkListLit element values.toList, ← mkLambdaFVars xs other)
  let proof := mkAppN (mkConst theorem_) #[n, c, f, other, values]
  let goals ← goal.withContext do
    let (goals, _, _) ← forallMetaTelescope (← inferType proof)
    goal.assign (mkAppN proof goals)
    return goals.toList.map (·.mvarId!)
  replaceMainGoal goals

/-- Reads the code points of a match, and applies `Act.table` to them. -/
elab "act_table " f:term : tactic =>
  applyTable ``Act.table f (fun type => mkArrow (mkConst ``Int) type) (mkConst ``Int) fun e => do
    let mut e := e
    for _ in [0:4] do
      unless e.isAppOf ``dite do e ← whnfCore ((← delta? e).getD e)
    let mut c := e
    let mut values := #[]
    while e.isAppOf ``dite do
      let test := e.getArg! 1
      c := test.getArg! 1
      values := values.push (test.getArg! 2)
      e := (e.getArg! 4).bindingBody!
    return (c, values, e)

/-- Reads the ranges of a chain of guards, and applies `Act.ranges` to them. -/
elab "act_ranges " f:term : tactic => do
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Int) (mkConst ``Int)
  applyTable ``Act.ranges f pure pair fun e => do
    let mut e ← whnfCore e
    let mut c := e
    let mut values := #[]
    while e.isAppOf ``Lynx.Except.guard do
      let test := e.getArg! 1
      let some at_ := test.getAppArgs[0]? | break
      c := at_.appArg!
      values := values.push (← mkAppM ``Prod.mk #[(test.getArg! 1).appArg!, (test.getArg! 2).appArg!])
      e ← whnfCore ((e.getArg! 3).bindingBody!)
    return (c, values, e)

end Graphemes
