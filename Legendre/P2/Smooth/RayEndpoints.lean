import Legendre.P2.Smooth.RayModel
import Legendre.P2.Interval.Expr

namespace Legendre.P2.Smooth.Ray

open Ray55 _root_.Legendre.P2.Interval
noncomputable section

def flatExpr (R : Ray) : Expr :=
  .div (.sub (.lit 1) (.exp (.lit (-R.flatArgument)))) (.lit R.flatArgument)

def flatBound (R : Ray) : ℚ :=
  ((RayReceipt.flat R.parameters R.header).1 : ℚ) /
    (RayReceipt.flat R.parameters R.header).2

def phaseExprLo (R : Ray) : Expr :=
  .div (.exp (.lit (4*R.radiusOffset))) (.lit (R.tau*R.lo))

def phaseExprHi (R : Ray) : Expr :=
  .div (.exp (.lit (4*R.radiusOffset*R.hi/R.lo))) (.lit (R.tau*R.hi))

def phaseBound (R : Ray) : ℚ :=
  (R.parameters.phase : ℚ)/unitScale * (16*R.delta*(1-R.delta))

/-- Finite checks for one ray. The analytic estimates are supplied separately. -/
structure Certificate (R : Ray) : Prop where
  geometry : RayReceipt.geometry R.parameters R.header = true
  lo_pos : 0 < R.lo
  tau_pos : 0 < R.tau
  delta_pos : 0 < R.delta
  delta_lt_one : R.delta < 1
  start_eq : (R.header.start : ℚ)/R.header.den = R.b
  finish_eq : (R.header.finish : ℚ)/R.header.den = R.U
  lowerLevel_eq : (R.parameters.levelNum : ℚ)/R.parameters.levelDen = R.tau*R.lo
  flat_lt : Expr.checkLT 80 24 (fun _ => Box.point 0) R.flatExpr (.lit R.flatBound) = true
  phase_lo_lt : Expr.checkLT 96 24 (fun _ => Box.point 0)
    R.phaseExprLo (.lit R.phaseBound) = true
  phase_hi_lt : Expr.checkLT 96 24 (fun _ => Box.point 0)
    R.phaseExprHi (.lit R.phaseBound) = true
  chunks : R.chunks.all (RayReceipt.check R.parameters R.header) = true
  splice : Ray55.splice R.stop ⟨0, Heights.zero⟩ R.chunks = true
  terminal : R.stop.index = R.header.count
  debit : (R.chunks.map Chunk.debit).sum = R.debitTotal
  balance : R.debitTotal < R.supplyFloor
  supply : (R.supplyFloor : ℚ)/unitScale ≤ R.rootGrant + R.markGrant - R.badCap

variable {R : Ray}

private theorem geometryFacts (C : R.Certificate) :
    0 < R.header.den ∧ 0 < R.header.start ∧ 0 < R.header.stride ∧ 0 < R.header.count ∧
    0 < R.parameters.startDen ∧ 0 < R.parameters.finishDen ∧
    0 < R.parameters.levelNum ∧ 0 < R.parameters.levelDen ∧
    0 < R.parameters.phase ∧ 0 < R.parameters.bins ∧
    R.header.start + R.header.count*R.header.stride = R.header.finish ∧
    R.parameters.startDen*R.header.start = R.parameters.startNum*R.header.den ∧
    R.parameters.finishDen*R.header.finish = R.parameters.finishNum*R.header.den := by
  simpa only [RayReceipt.geometry, decide_eq_true_eq] using C.geometry

theorem den_pos (C : R.Certificate) : 0 < R.header.den := (geometryFacts C).1

theorem start_pos (C : R.Certificate) : 0 < R.header.start := (geometryFacts C).2.1

theorem stride_pos (C : R.Certificate) : 0 < R.header.stride := (geometryFacts C).2.2.1

theorem flat_den_pos (C : R.Certificate) : 0 < (RayReceipt.flat R.parameters R.header).2 := by
  have h : 0 < R.parameters.levelDen := (geometryFacts C).2.2.2.2.2.2.2.1
  have hd := Nat.mul_pos h (den_pos C)
  exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 6) hd) hd

theorem edge_finish (C : R.Certificate) : edge R.header R.header.count = R.header.finish := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_,_⟩ := geometryFacts C
  exact h

theorem edge_succ (H : Header) (i : ℕ) : edge H (i+1) = edge H i + H.stride := by
  simp only [edge, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

theorem edge_start (C : R.Certificate) : R.edgeAt 0 = (R.b : ℝ) := by
  simpa only [edgeAt, edge, Nat.zero_mul, Nat.add_zero, Rat.cast_div, Rat.cast_natCast]
    using congrArg (fun q : ℚ => (q : ℝ)) C.start_eq

theorem edge_stop (C : R.Certificate) : R.edgeAt R.header.count = (R.U : ℝ) := by
  simpa only [edgeAt, edge_finish C, Rat.cast_div, Rat.cast_natCast]
    using congrArg (fun q : ℚ => (q : ℝ)) C.finish_eq

theorem edgeAt_pos (C : R.Certificate) (i : ℕ) : 0 < R.edgeAt i := by
  unfold edgeAt
  apply div_pos _ (Nat.cast_pos.mpr (den_pos C))
  exact Nat.cast_pos.mpr ((start_pos C).trans_le (Nat.le_add_right _ _))

theorem edgeAt_mono (R : Ray) : Monotone R.edgeAt := by
  intro i j hij
  unfold edgeAt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (Nat.add_le_add_left (Nat.mul_le_mul_right R.header.stride hij) R.header.start)

theorem n_pos (C : R.Certificate) {n : ℕ} (hn : R.InSlab n) : 0 < n := by
  by_contra! hn'
  have he : n = 0 := by omega
  subst n
  have hlo : (0 : ℝ) < R.lo := Nat.cast_pos.mpr C.lo_pos
  have h := hn.1
  simp only [logSquare, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Real.log_zero] at h
  exact hlo.not_ge h

/-- Convert the closed logarithmic slab to exact integer endpoints. -/
theorem inSlab_iff (C : R.Certificate) (n : ℕ) :
    R.InSlab n ↔ ⌈Real.exp ((R.lo : ℝ)/2)⌉₊ ≤ n ∧
      n ≤ ⌊Real.exp ((R.hi : ℝ)/2)⌋₊ := by
  rw [Nat.ceil_le, Nat.le_floor_iff (Real.exp_pos _).le]
  by_cases hz : n = 0
  · subst n
    constructor
    · intro h
      exact (Nat.lt_irrefl 0 (n_pos C h)).elim
    · intro h
      exact ((Real.exp_pos _).not_ge (by simpa only [Nat.cast_zero] using h.1)).elim
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have he : Real.exp (logSquare n / 2) = (n : ℝ) := by
    unfold logSquare
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * Real.log (n : ℝ) / 2 = Real.log (n : ℝ) by ring, Real.exp_log hp]
  rw [← he, Real.exp_le_exp, Real.exp_le_exp]
  unfold InSlab
  constructor <;> intro h
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem ell_pos (C : R.Certificate) {n : ℕ} (hn : R.InSlab n) : 0 < R.ell n :=
  mul_pos (Rat.cast_pos.mpr C.tau_pos) ((Nat.cast_pos.mpr C.lo_pos).trans_le hn.1)

theorem shortLength_nonneg (C : R.Certificate) (n : ℕ) : 0 ≤ R.shortLength n := by
  have h : 0 < 1-(R.delta : ℝ) := sub_pos.mpr (by exact_mod_cast C.delta_lt_one)
  unfold shortLength
  positivity

theorem shiftLength_nonneg (C : R.Certificate) (n : ℕ) : 0 ≤ R.shiftLength n := by
  have h : (0 : ℝ) < R.delta := Rat.cast_pos.mpr C.delta_pos
  unfold shiftLength
  positivity

theorem shortLength_pos (C : R.Certificate) {n : ℕ} (hn : R.InSlab n) :
    0 < R.shortLength n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (n_pos C hn)
  have h : 0 < 1-(R.delta : ℝ) := sub_pos.mpr (by exact_mod_cast C.delta_lt_one)
  unfold shortLength
  positivity

theorem shiftLength_pos (C : R.Certificate) {n : ℕ} (hn : R.InSlab n) :
    0 < R.shiftLength n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (n_pos C hn)
  have h : (0 : ℝ) < R.delta := Rat.cast_pos.mpr C.delta_pos
  unfold shiftLength
  positivity

end
end Legendre.P2.Smooth.Ray
