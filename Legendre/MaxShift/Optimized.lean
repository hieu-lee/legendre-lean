import Legendre.Shift.Root
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

/-- A truncated dual block has square-root phase with total frequency F.
Below, R gives the pair of differencing lengths R² and R⁴.  F ≥ Q² and
L ≤ 2QR make its length-L norm essentially Q up to a harmonic factor. -/
theorem root_optimized {L b d θ Q M : ℝ} {a z R : ℕ}
    (hL : 0 < L) (hb : 0 < b) (hd : 0 ≤ d) (hbalance : 100*d ≤ b*L)
    (ha : L ≤ a) (hz : (z:ℝ)+2 ≤ 40*L)
    (hR : 0 < R) (hRa : R^4 ≤ a) (hQ : 0 < Q) (hM : 1 ≤ M)
    (hH : harmonic (R^2) ≤ M) (hK : harmonic (R^4) ≤ M)
    (hLR : L ≤ 2*Q*R) (hF : Q^2 ≤ b*Real.sqrt L)
    (hscale : b*Real.sqrt L*(R:ℝ)^6 ≤ L^3/2) :
    ‖∑ n ∈ Ioc a z, e (b*Real.sqrt n+d/Real.sqrt n-θ*n)‖ ≤ 10000*Q*M := by
  let F := b*Real.sqrt L
  have hFp : 0 < F := by dsimp [F]; positivity
  have hpQ : 0 < Q^2 := by positivity
  have hM₀ : 0 ≤ M := by linarith
  have hRP : 0 < (R:ℝ) := by exact_mod_cast hR
  have hL₃ : 0 < L^3 := by positivity
  have heq : b*L^(-(5/2):ℝ) = F/L^3 := by
    rw [show -(5/2:ℝ) = 1/2-(3:ℝ) by norm_num,Real.rpow_sub hL,← Real.sqrt_eq_rpow]
    norm_num [F, mul_div_assoc]
  have hs : b*L^(-(5/2):ℝ)*(R^2:ℕ)*(R^4:ℕ) ≤ 1/2 := by
    rw [heq]
    push_cast
    rw [show F/L^3*(R:ℝ)^2*R^4 = F*R^6/L^3 by ring,div_le_iff₀ hL₃]
    linarith only [hscale]
  have ha₂ : R^2 ≤ a := (Nat.pow_le_pow_right (by omega : 1 ≤ R) (by decide : 2 ≤ 4)).trans hRa
  have hh := root_vdc (θ:=θ) hL hb hd hbalance ha hz (pow_pos hR 2) (pow_pos hR 4) ha₂ hRa hs
  rw [heq] at hh
  push_cast at hh
  let S := ‖∑ n ∈ Ioc a z, e (b*Real.sqrt n+d/Real.sqrt n-θ*n)‖
  have hrw : 16000000*(z:ℝ)^3*(R:ℝ)^2*harmonic (R^2)*harmonic (R^4)/(F/L^3) ≤
      16000000*40^3*(R:ℝ)^2*M^2*(2*Q*R)^6/Q^2 := by
    calc
      _ = 16000000*(z:ℝ)^3*R^2*harmonic (R^2)*harmonic (R^4)*L^3/F := by rw [div_div_eq_mul_div]
      _ ≤ 16000000*(40*L)^3*R^2*M*M*L^3/Q^2 := by
        apply le_trans (div_le_div_of_nonneg_right _ hFp.le)
        · apply div_le_div_of_nonneg_left (by positivity) hpQ hF
        · have hpos (n : ℕ) : 0 ≤ harmonic n := by unfold harmonic; positivity
          gcongr <;> first | apply hpos | linarith only [hz]
      _ = 16000000*40^3*(R:ℝ)^2*M^2*L^6/Q^2 := by ring
      _ ≤ _ := by gcongr
  have hrw' : 16000000*(z:ℝ)^3*(R:ℝ)^2*harmonic (R^2)*harmonic (R^4)/(F/L^3) ≤
     16000000*40^3*2^6*(R:ℝ)^8*Q^4*M^2 := by
    apply hrw.trans_eq
    field_simp
  have hzb : (z:ℝ) ≤ 80*Q*R := by linarith only [hz,hLR]
  have hm₂ : 1 ≤ M^2 := by nlinarith only [hM,sq_nonneg (M-1)]
  have hm₄ : M^2 ≤ M^4 := by nlinarith only [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hm₂)]
  have h₀ : (R:ℝ)^8*S^4 ≤ (R:ℝ)^8*(10000*Q*M)^4 := by
    calc
      _ = ((R:ℝ)^2)^2*R^4*S^4 := by ring
      _ ≤ _ := hh
      _ ≤ 2*(80*Q*R)^4*R^4 + 8*(80*Q*R)^4*(R^2)^2 +
          16000000*40^3*2^6*(R:ℝ)^8*Q^4*M^2 := by gcongr
      _ ≤ _ := by
        have h1 := mul_nonneg (show 0 ≤ (R:ℝ)^8*Q^4 by positivity) (sub_nonneg.mpr (hm₂.trans hm₄))
        have h2 := mul_nonneg (show 0 ≤ (R:ℝ)^8*Q^4 by positivity) (sub_nonneg.mpr hm₄)
        have h3 : 0 ≤ (R:ℝ)^8*Q^4*M^4 := by positivity
        nlinarith only [h1,h2,h3]
  have hpow := le_of_mul_le_mul_left h₀ (pow_pos hRP 8)
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hpow

end
end Legendre.SquareShift
