import Legendre.MaxShift.Complete
open Finset
open scoped ComplexConjugate
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

private def posPart (A : ℝ) (v w H U : ℕ) := ∑ h ∈ Icc 1 H, ∑ j ∈ Icc 1 H,
  if j*v<h*w then ∑ u ∈ Ioc U (2*U), e (A*((h*w-j*v:ℕ):ℝ)/u) else 0

private theorem positive_price {P A : ℝ} {D R U g v w H : ℕ}
    (hP : 64 ≤ P) (hAlo : P^14757 ≤ A) (hAhi : A ≤ P^15290) (hR' : 0 < R)
    (hUlo : P^9800 ≤ (U:ℝ)) (hUhi : (U:ℝ) ≤ P^10000)
    (hR : (R:ℝ) ≤ P^350) (hD : (D:ℝ) ≤ P^5240) (hDR : (D:ℝ)*R ≤ P^5250)
    (hmax : A*D ≤ (R:ℝ)*U^2) (hg : P^5250 ≤ (2:ℝ)^g) (hg' : 10000*((g:ℝ)+1) ≤ P^2)
    (hv : 0 < v) (hw : 0 < w) (hHv : H*v ≤ D) (hHw : H*w ≤ D) (hM : 2*D < v*w)
    (hH₁ : H ≤ v) (hH₂ : H ≤ w) :
    ‖posPart A v w H U‖ ≤ 25*(v.gcd w)*harmonic v*harmonic w*(U/P^48) := by
  have Hp : 0 < P := by linarith
  have hvw : 0 < (v:ℝ)*w := by exact_mod_cast Nat.mul_pos hv hw
  let K := (U:ℝ)/P^48
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hi := congrArg norm (positive_completion (U:=U) A hv hw hHv hHw hM)
  rw [norm_mul,Complex.norm_natCast,Nat.cast_mul] at hi
  have h (r : ℕ) : ‖(conj (aperture v H r)*aperture w H r)*
      (∑ k ∈ Ioc 0 D, ∑ u ∈ Ioc U (2*U), e (A*k/u-(r:ℝ)/(v*w)*k))‖ ≤
      (‖aperture v H r‖*‖aperture w H r‖)*K := by
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (critical_kernel hP hAlo hAhi hR' hUlo hUhi hR hD hDR hmax hg hg') (by positivity)
  apply le_of_mul_le_mul_left ?_ hvw
  calc
    _ = _ := hi
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ r ∈ range (v*w), (‖aperture v H r‖*‖aperture w H r‖)*K := sum_le_sum fun r _ => h r
    _ ≤ (25*(v*w:ℝ)*(v.gcd w)*harmonic v*harmonic w)*K := by
      rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (aperture_joint hv hw hH₁ hH₂) hK
    _ = _ := by dsimp [K]; ring

def collisionCount (v w H : ℕ) := ∑ h ∈ Icc 1 H, ∑ j ∈ Icc 1 H, if h*w=j*v then (1:ℕ) else 0

def pairKernel (A : ℝ) (v w H U : ℕ) := ∑ h ∈ Icc 1 H, ∑ j ∈ Icc 1 H,
  ∑ u ∈ Ioc U (2*U), e (A*((h*w:ℕ)-(j*v:ℕ):ℝ)/u)

private theorem pair_split (A : ℝ) (v w H U : ℕ) :
    pairKernel A v w H U = posPart A v w H U + conj (posPart A w v H U) + (U:ℂ)*collisionCount v w H := by
  unfold pairKernel posPart collisionCount
  simp only [map_sum,Nat.cast_sum,Finset.mul_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  conv_rhs => lhs; rhs; rw [sum_comm]
  simp only [←sum_add_distrib]
  refine sum_congr rfl fun h _ => sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy (h*w) (j*v) with hlt | he | hgt
  · simp only [ite_eq_right hlt.not_gt,ite_eq_left hlt,ite_eq_right hlt.ne,mul_zero,zero_add,add_zero,map_sum,←e_neg]
    refine sum_congr rfl fun u _ => ?_
    rw [Nat.cast_sub hlt.le]; congr 1; ring
  · rw [he]; simp [e,Nat.card_Ioc,show 2*U-U=U by omega]
  · simp only [ite_eq_left hgt,ite_eq_right hgt.not_gt,ite_eq_right hgt.ne',mul_zero,map_zero,add_zero]
    refine sum_congr rfl fun u _ => ?_
    rw [Nat.cast_sub hgt.le]

/-- Actual signed pair correlation of every h/j aperture at v,w, with the
exact collision count and only a gcd-weighted small off-diagonal error. -/
theorem pair_price {P A : ℝ} {D R U g v w H : ℕ}
    (hP : 64 ≤ P) (hAlo : P^14757 ≤ A) (hAhi : A ≤ P^15290) (hR' : 0 < R)
    (hUlo : P^9800 ≤ (U:ℝ)) (hUhi : (U:ℝ) ≤ P^10000)
    (hR : (R:ℝ) ≤ P^350) (hD : (D:ℝ) ≤ P^5240) (hDR : (D:ℝ)*R ≤ P^5250)
    (hmax : A*D ≤ (R:ℝ)*U^2) (hg : P^5250 ≤ (2:ℝ)^g) (hg' : 10000*((g:ℝ)+1) ≤ P^2)
    (hv : 0 < v) (hw : 0 < w) (hHv : H*v ≤ D) (hHw : H*w ≤ D) (hM : 2*D < v*w)
    (hH₁ : H ≤ v) (hH₂ : H ≤ w) :
    ‖pairKernel A v w H U‖ ≤ 50*(v.gcd w)*harmonic v*harmonic w*(U/P^48)+U*collisionCount v w H := by
  have ha := positive_price hP hAlo hAhi hR' hUlo hUhi hR hD hDR hmax hg hg' hv hw hHv hHw hM hH₁ hH₂
  have hb := positive_price hP hAlo hAhi hR' hUlo hUhi hR hD hDR hmax hg hg' hw hv hHw hHv
    (by simpa only [Nat.mul_comm w v] using hM) hH₂ hH₁
  rw [Nat.gcd_comm w v] at hb
  rw [pair_split]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [Complex.norm_conj,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  linarith only [ha,hb]

end
end Legendre.SquareShift
