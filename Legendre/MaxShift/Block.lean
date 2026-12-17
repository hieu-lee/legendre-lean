import Legendre.MaxShift.Optimized
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

private lemma harmonic_mono {a b : ℕ} (h : a ≤ b) : harmonic a ≤ harmonic b := by
  unfold harmonic
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (by intros; positivity)

/-- Uniform dual-block estimate with no shift-length hypotheses. The
caller supplies the block scale, total-frequency window, and one dyadic
cap; arbitrary truncations and arbitrary real linear twists are allowed. -/
theorem root_block {L b d θ Q : ℝ} {a z g : ℕ}
    (hL : 0 < L) (hb : 0 < b) (hd : 0 ≤ d) (hbalance : 100*d ≤ b*L)
    (ha : L ≤ a) (hz : (z:ℝ)+2 ≤ 40*L)
    (hQ : 0 < Q) (hcap : L ≤ (2:ℝ)^g)
    (hlength : L^3 ≤ Q^4) (hflow : Q^2 ≤ b*Real.sqrt L)
    (hfhigh : 2*(b*Real.sqrt L)*L^3 ≤ Q^6) :
    ‖∑ n ∈ Ioc a z, e (b*Real.sqrt n+d/Real.sqrt n-θ*n)‖ ≤ 10000*Q*(g+1) := by
  by_cases h : L ≤ Q
  · refine (norm_sum_le _ _).trans ?_
    simp only [norm_e, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    have hz' : ((z-a:ℕ):ℝ) ≤ z := by exact_mod_cast Nat.sub_le z a
    nlinarith only [hz',hz,hQ,h,mul_nonneg hQ.le (Nat.cast_nonneg (α:=ℝ) g)]
  let R := ⌊L/Q⌋₊
  have hs : 1 ≤ L/Q := (le_div_iff₀ hQ).mpr (by linarith)
  have hp : 0 < R := Nat.floor_pos.mpr hs
  have hRq : (R:ℝ)*Q ≤ L := (le_div_iff₀ hQ).mp (Nat.floor_le (div_nonneg hL.le hQ.le))
  have hRq' : L < ((R:ℝ)+1)*Q := (div_lt_iff₀ hQ).mp (Nat.lt_floor_add_one _)
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hp
  have hRQ : L ≤ 2*Q*R := by nlinarith only [hRq', mul_nonneg (sub_nonneg.mpr hR1) hQ.le]
  have hp4 : (R:ℝ)^4 ≤ L := by
    apply le_of_mul_le_mul_right ?_ (pow_pos hQ 4)
    calc
      (R:ℝ)^4*Q^4 = ((R:ℝ)*Q)^4 := (mul_pow ..).symm
      _ ≤ L^4 := pow_le_pow_left₀ (by positivity) hRq 4
      _ ≤ L*Q^4 := by nlinarith only [mul_le_mul_of_nonneg_left hlength hL.le]
  have hscale : b*Real.sqrt L*(R:ℝ)^6 ≤ L^3/2 := by
    apply le_of_mul_le_mul_right ?_ (pow_pos hQ 6)
    calc
      _ = (b*Real.sqrt L)*((R:ℝ)*Q)^6 := by ring
      _ ≤ (b*Real.sqrt L)*L^6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRq 6) (by positivity)
      _ ≤ L^3/2 * Q^6 := by nlinarith only [mul_le_mul_of_nonneg_left hfhigh (show 0 ≤ L^3 by positivity)]
  have hRa : R^4 ≤ a := by exact_mod_cast hp4.trans ha
  have hg4 : R^4 ≤ 2^g := by exact_mod_cast hp4.trans hcap
  have hg2 : R^2 ≤ 2^g :=
    (Nat.pow_le_pow_right (by omega : 1 ≤ R) (by decide : 2 ≤ 4)).trans hg4
  exact root_optimized hL hb hd hbalance ha hz hp hRa hQ (by linarith only [Nat.cast_nonneg (α:=ℝ) g])
    ((harmonic_mono hg2).trans (harmonic_dyadic g))
    ((harmonic_mono hg4).trans (harmonic_dyadic g)) hRQ hflow hscale

end
end Legendre.SquareShift
