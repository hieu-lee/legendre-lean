import Legendre.MaxShift.Critical
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

private theorem low_tail {P A θ : ℝ} {a U : ℕ} (hP : 64 ≤ P)
    (hAlo : P^14757 ≤ A) (hAhi : A ≤ P^15290) (hUlo : P^9800 ≤ (U:ℝ))
    (hUhi : (U:ℝ) ≤ P^10000) (ha : (a:ℝ) ≤ P^1100) :
    ‖∑ k ∈ Ioc 0 a, ∑ u ∈ Ioc U (2*U), e (A*k/u-θ*k)‖ ≤ P^8801 := by
  have hp : 0 < P := by linarith
  have hP' : 1 ≤ P := by linarith
  have pm {i j : ℕ} (h : i ≤ j) : P^i ≤ P^j := pow_le_pow_right₀ hP' h
  have hU' : 0 < (U:ℝ) := (pow_pos hp _).trans_le hUlo
  have hA : 0 < A := (pow_pos hp _).trans_le hAlo
  have hrow (k : ℕ) (hk : k ∈ Ioc 0 a) : ‖∑ u ∈ Ioc U (2*U), e (A*k/u-θ*k)‖ ≤ P^7701 := by
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hk
    have hl' : 1 ≤ (k:ℝ) := by exact_mod_cast hl
    have hh' : (k:ℝ) ≤ P^1100 := (Nat.cast_le.mpr hh).trans ha
    let L := A*k/U
    have hL : 0 < L := by dsimp [L]; positivity
    have hLow : P^2300 ≤ Real.sqrt L := by
      apply Real.le_sqrt_of_sq_le
      apply (le_div_iff₀ hU').mpr
      calc
        _ ≤ (P^2300)^2*P^10000 := mul_le_mul_of_nonneg_left hUhi (by positivity)
        _ ≤ A := by rw [←pow_mul,←pow_add]; exact (pm (by decide)).trans hAlo
        _ ≤ _ := by nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr hl')]
    have hHi : Real.sqrt L ≤ P^3300 := by
      apply (Real.sqrt_le_iff).mpr; refine ⟨by positivity,?_⟩
      apply (div_le_iff₀ hU').mpr
      calc
        _ ≤ P^15290*P^1100 := mul_le_mul hAhi hh' (by positivity) (by positivity)
        _ ≤ (P^3300)^2*P^9800 := by rw [←pow_mul,←pow_add,←pow_add]; exact pm (by decide)
        _ ≤ _ := mul_le_mul_of_nonneg_left hUlo (by positivity)
    have hcut : (U:ℝ)/Real.sqrt L ≤ P^7700 :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hL)).mpr (hUhi.trans (by
        calc
          P^10000 = P^7700*P^2300 := pow_add P 7700 2300
          _ ≤ _ := mul_le_mul_of_nonneg_left hLow (by positivity)))
    have hbig := second_derivative (a:=U) (b:=2*U) (by exact_mod_cast hU') le_rfl le_rfl hL
    have he : L*(U:ℝ) = A*k := div_mul_cancel₀ _ hU'.ne'
    rw [he] at hbig
    simp only [sub_eq_add_neg,e_add,←sum_mul,norm_mul,norm_e,mul_one]
    refine hbig.trans ?_
    calc
      _ ≤ 32*(P^7700+P^7700) := by gcongr; exact hHi.trans (pm (by decide))
      _ = 64*P^7700 := by ring
      _ ≤ P*P^7700 := mul_le_mul_of_nonneg_right hP (by positivity)
      _ = P^7701 := (pow_succ' P _).symm
  refine (norm_sum_le _ _).trans ((sum_le_sum hrow).trans ?_)
  simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  calc
    _ ≤ P^1100*P^7701 := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := (pow_add P 1100 7701).symm

/-- Uniform power saving for the entire sharp-truncated reciprocal kernel,
including the small-frequency range, two stationary dual shifts, arbitrary
real linear twist, and every nonstationary complement. The input ranges
are all explicit numerical relations between scales, not analytic hypotheses. -/
theorem critical_kernel {P A θ : ℝ} {z R U g : ℕ}
    (hP : 64 ≤ P) (hAlo : P^14757 ≤ A) (hAhi : A ≤ P^15290) (hR' : 0 < R)
    (hUlo : P^9800 ≤ (U:ℝ)) (hUhi : (U:ℝ) ≤ P^10000)
    (hR : (R:ℝ) ≤ P^350) (hz : (z:ℝ) ≤ P^5240) (hzR : (z:ℝ)*R ≤ P^5250)
    (hmax : A*z ≤ (R:ℝ)*U^2) (hg : P^5250 ≤ (2:ℝ)^g) (hg' : 10000*((g:ℝ)+1) ≤ P^2) :
    ‖∑ k ∈ Ioc 0 z, ∑ u ∈ Ioc U (2*U), e (A*k/u-θ*k)‖ ≤ (U:ℝ)/P^48 := by
  have hp : 0 < P := by linarith
  have hP' : 1 ≤ P := by linarith
  have pm {i j : ℕ} (h : i ≤ j) : P^i ≤ P^j := pow_le_pow_right₀ hP' h
  have hU' : 0 < (U:ℝ) := (pow_pos hp _).trans_le hUlo
  have hA : 0 < A := (pow_pos hp _).trans_le hAlo
  let a := ⌊P^1100⌋₊
  have hal : (a:ℝ) ≤ P^1100 := Nat.floor_le (by positivity)
  have hsmall : P^8801 ≤ (U:ℝ)/P^49 := (le_div_iff₀ (pow_pos hp _)).mpr (by
    rw [←pow_add]; exact (pm (by decide)).trans hUlo)
  by_cases h : z ≤ a
  · have hs := low_tail (θ:=θ) hP hAlo hAhi hUlo hUhi ((Nat.cast_le.mpr h).trans hal)
    exact (hs.trans hsmall).trans (div_le_div_of_nonneg_left hU'.le (pow_pos hp _) (pm (by decide : 48 ≤ 49)))
  have hA' : 4*A ≤ (U:ℝ)^2 := by
    calc
      _ ≤ P*P^15290 := mul_le_mul (by linarith) hAhi hA.le hp.le
      _ = P^15291 := (pow_succ' P _).symm
      _ ≤ (P^9800)^2 := by rw [←pow_mul]; exact pm (by decide)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hUlo 2
  have ht := one_le_pow₀ (n:=5300) hP'
  have hspace : 144*(R:ℝ)^3*(P^5300+1)^2 ≤ A*(a+1) := by
    calc
      _ ≤ 144*(P^350)^3*(P^5300+P^5300)^2 := by gcongr
      _ = 576*((P^350)^3*(P^5300)^2) := by ring
      _ ≤ P^2*((P^350)^3*(P^5300)^2) := by gcongr; nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) hP 2]
      _ ≤ A := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add]; exact (pm (by decide)).trans hAlo
      _ ≤ _ := by nlinarith only [mul_nonneg hA.le (Nat.cast_nonneg (α:=ℝ) a)]
  have hT : P^5300*U ≤ A*(a+1) := by
    calc
      _ ≤ P^5300*P^10000 := mul_le_mul_of_nonneg_left hUhi (by positivity)
      _ ≤ P^14757*P^1100 := by rw [←pow_add,←pow_add]; exact pm (by decide)
      _ ≤ _ := mul_le_mul hAlo (Nat.lt_floor_add_one (P^1100)).le (by positivity) hA.le
  have hhi := critical_tail (θ:=θ) hP hA hA' hR' hUlo hUhi hR hz hzR hg hg' hspace hmax hT
  have hlo := low_tail (θ:=θ) hP hAlo hAhi hUlo hUhi hal
  rw [←sum_Ioc_consecutive _ (Nat.zero_le a) (le_of_not_ge h)]
  refine (norm_add_le _ _).trans ((add_le_add (hlo.trans hsmall) hhi).trans ?_)
  have hx : (U:ℝ)/P^48 = ((U:ℝ)/P^49)*P := by rw [show (49:ℕ)=48+1 by decide,pow_succ]; field_simp
  rw [hx]
  nlinarith only [mul_nonneg (show 0 ≤ (U:ℝ)/P^49 by positivity) (show 0 ≤ P-2 by linarith)]

end
end Legendre.SquareShift
