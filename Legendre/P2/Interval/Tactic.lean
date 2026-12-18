-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Interval/Tactic.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Interval.Expr
import Lean.Meta.LitValues

/-! # Reification of closed real inequalities

Blueprint §2, C0–C1 and §5. The tactic constructs an expression for each side,
applies the proved comparison theorem, then uses kernel reduction on its Boolean
premise. The goal itself checks the correspondence with real semantics.
-/

open Lean Elab Tactic Meta

namespace Legendre.P2.Interval

private partial def reifyReal (parameter : TSyntax `num) (e : Lean.Expr) : TacticM (TSyntax `term) := do
  let e := e.consumeMData
  let recArg := reifyReal parameter
  if let some (n, _) ← getOfNatValue? e ``Real then
    return ← `(Expr.lit $(quote n))
  if e.isConstOf ``Real.pi then return ← `(Expr.pi $parameter)
  if e.isConstOf ``Real.eulerMascheroniConstant then return ← `(Expr.gamma $parameter)
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b => `(Expr.add $(← recArg a) $(← recArg b))
  | HSub.hSub _ _ _ _ a b => `(Expr.sub $(← recArg a) $(← recArg b))
  | HMul.hMul _ _ _ _ a b => `(Expr.mul $(← recArg a) $(← recArg b))
  | HDiv.hDiv _ _ _ _ a b =>
    if let some (n, _) ← getOfNatValue? a ``Real then
      if let some (d, _) ← getOfNatValue? b ``Real then
        if d ≠ 0 then return ← `(Expr.lit ($(quote n) / $(quote d)))
    `(Expr.div $(← recArg a) $(← recArg b))
  | Neg.neg _ _ a => `(Expr.sub (.lit 0) $(← recArg a))
  | Real.log a => `(Expr.log $(← recArg a))
  | Real.exp a => `(Expr.exp $(← recArg a))
  | Real.sqrt a => `(Expr.sqrt $(← recArg a))
  | HPow.hPow _ ty _ _ a b =>
    let a' ← recArg a
    if let some n ← getNatValue? b then
      return ← `(Expr.ipow $a' (($(quote n) : ℕ) : ℤ))
    if let some i ← getIntValue? b then
      match i with
      | .ofNat n => return ← `(Expr.ipow $a' $(quote n))
      | .negSucc n => return ← `(Expr.ipow $a' (-$(quote (n+1))))
    unless ← isDefEq ty (mkConst ``Real) do
      throwError "interval_cert expects a literal integer or a real exponent, got {b}"
    `(Expr.pow $a' $(← recArg b))
  | _ => throwError "interval_cert cannot reify {e}"

/-- Prove a strict inequality of closed real expressions with the given binary
grid precision and series truncation parameter. -/
elab "interval_cert " bits:num terms:num : tactic => withMainContext do
  let target ← getMainTarget
  let_expr LT.lt ty _ a b := target | throwError "interval_cert expects a strict inequality"
  unless ← isDefEq ty (mkConst ``Real) do throwError "interval_cert expects real operands"
  let a' ← reifyReal terms a
  let b' ← reifyReal terms b
  evalTactic (← `(tactic|
    simpa only [Expr.denote, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_div,
        zero_sub, zpow_natCast] using (Expr.closedLT $bits $terms $a' $b' (by decide +kernel))))

end Legendre.P2.Interval
