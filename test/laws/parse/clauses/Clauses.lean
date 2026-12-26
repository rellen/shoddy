module
public import Lynx
public meta import Lean.Elab.Tactic
public section
namespace Clauses
open Lean.Order Lynx

abbrev R := Except Lynx.Exception Lynx.Term

theorem step {body body' : (Unit → R) → R} {next next' : R}
    (first : ∀ m m' : Unit → R, PartialOrder.rel (m ()) (m' ()) → PartialOrder.rel (body m) (body' m'))
    (rest : PartialOrder.rel next next') :
    PartialOrder.rel
      ((fun {lynxValue : Type} (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) => lynxBody lynxNext) body (fun _ => next))
      ((fun {lynxValue : Type} (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) => lynxBody lynxNext) body' (fun _ => next')) :=
  first _ _ rest

theorem skip {body : (Unit → R) → R} {next value : R}
    (first : ∀ m : Unit → R, body m = m ()) (rest : next = value) :
    (fun {lynxValue : Type} (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) => lynxBody lynxNext) body (fun _ => next) = value :=
  (first _).trans rest

theorem guard_rel {test : R} {body body' next next' : Unit → R}
    (first : PartialOrder.rel (body ()) (body' ())) (rest : PartialOrder.rel (next ()) (next' ())) :
    PartialOrder.rel (Lynx.Except.guard test body next) (Lynx.Except.guard test body' next') := by
  simp only [Lynx.Except.guard_wf]
  split
  · exact PartialOrder.rel_refl
  · split <;> assumption

theorem bind_rel {value : R} {body body' : Lynx.Term → R}
    (rest : ∀ term, PartialOrder.rel (body term) (body' term)) :
    PartialOrder.rel (value >>= body) (value >>= body') := by
  cases value
  · exact PartialOrder.rel_refl
  · exact rest _

theorem of_fix {order : CCPO (Lynx.Term → Lynx.Term → Lynx.Term → R)} {body} {mono} {first second third : Lynx.Term} {value : R}
    (rest : ∀ self, body self first second third = value) : @fix _ order body mono first second third = value := by
  rw [fix_eq]
  exact rest _

open Lean Meta Elab Tactic in
/-- Splits a goal about a list of clauses into the first clause and the others. -/
elab "clause" : tactic => liftMetaTactic fun goal => do
  let type ← instantiateMVars (← goal.getType).consumeMData
  let parts (side : Expr) : MetaM (Expr × Expr) := do
    let side := if side.getAppFn.isLambda && !side.getAppFn.bindingDomain!.isSort then side.getAppFn.beta side.getAppArgs else side
    let args := side.getAppArgs
    unless side.getAppFn.isLambda && args.size == 3 do throwError "no clause list"
    let .lam _ _ next _ := args[2]! | throwError "no next clause"
    return (args[1]!, next)
  let proof ← do
    if type.isAppOfArity ``Lean.Order.PartialOrder.rel 4 then
      let (body, next) ← parts type.appFn!.appArg!
      let (body', next') ← parts type.appArg!
      pure (mkAppN (mkConst ``step) #[body, body', next, next'])
    else if type.isAppOfArity ``Eq 3 then
      let (body, next) ← parts type.appFn!.appArg!
      pure (mkAppN (mkConst ``skip) #[body, next, type.appArg!])
    else throwError "no goal about clauses"
  let .forallE _ firstType rest _ ← inferType proof | throwError "no first clause"
  let .forallE _ restType _ _ := rest | throwError "no other clause"
  let tag ← goal.getTag
  let first ← mkFreshExprSyntheticOpaqueMVar (← Core.betaReduce firstType) tag
  let others ← mkFreshExprSyntheticOpaqueMVar restType tag
  goal.assign (mkApp2 proof first others)
  return [first.mvarId!, others.mvarId!]

open Lean Meta Elab Tactic in
/-- Makes a separate theorem from the proof of the goal. Without it, Lean reduces the type of the
proof, and the result is very large. -/
elab "theorem " name:ident " => " tactics:tacticSeq : tactic => withMainContext do
  let goal ← getMainGoal
  let others ← Tactic.run goal (evalTactic tactics)
  unless others.isEmpty do throwError "the proof has open goals"
  let result ← Closure.mkValueTypeClosure (← goal.getType) (← instantiateMVars (mkMVar goal)) false
  let name := (← getCurrNamespace) ++ name.getId
  withExporting <| addDecl <| .thmDecl
    { name, levelParams := result.levelParams.toList, type := result.type, value := result.value }
  goal.assign (mkAppN (mkConst name result.levelArgs.toList) result.exprArgs)

end Clauses
