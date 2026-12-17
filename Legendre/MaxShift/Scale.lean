import Legendre.MaxShift.Cells
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

/-- On the critical bilinear geometry, each fixed signed tangent offset costs
at most P^4413 uniformly in the truncation and the real linear modulation.
These are power inequalities in a symbolic scale, not bounded checks. -/
theorem stationary_cell_scaled {P A W θ L : ℝ} {a z ℓ U g : ℕ} (s : ℤ)
    (hP : 64 ≤ P) (hA : 0 < A) (hl : 0 < ℓ) (hL1 : 1 ≤ L)
    (hscale : 4*(A/ℓ)*L = (U:ℝ)^2) (hs : |(s:ℝ)| ≤ W) (hW : W ≤ P^5300)
    (hUlo : P^9800 ≤ (U:ℝ)) (hUhi : (U:ℝ) ≤ P^10000)
    (hℓ : (ℓ:ℝ) ≤ P^350) (hz : (z:ℝ) ≤ P^5240) (hL : L ≤ P^5250)
    (hg : P^5250 ≤ (2:ℝ)^g) (hg' : 10000*((g:ℝ)+1) ≤ P^2) :
    ‖∑ k ∈ (Ioc a z).filter (fun k => U < ordinate A ℓ s k ∧ ordinate A ℓ s k ≤ 2*U),
      e (A*k/(ordinate A ℓ s k)-θ*k)‖ ≤ P^4413 := by
  have hP' : 1 ≤ P := by linarith
  have hp : 0 < P := by linarith
  have hU' : 0 < (U:ℝ) := (pow_pos hp _).trans_le hUlo
  have hℓ' : 1 ≤ (ℓ:ℝ) := by exact_mod_cast hl
  have hL' : 0 ≤ L := by linarith
  have hW' := (abs_nonneg (s:ℝ)).trans hs
  have pm {i j : ℕ} (h : i ≤ j) : P^i ≤ P^j := pow_le_pow_right₀ hP' h
  have hT : 1 ≤ P^5300 := one_le_pow₀ hP'
  have width : 20*(W+1) ≤ P^5301 := by
    calc
      _ ≤ 40*P^5300 := by linarith only [hW,hT]
      _ ≤ P^5300*P := by nlinarith only [mul_nonneg (pow_nonneg hp.le 5300) (show 0 ≤ P-40 by linarith)]
      _ = _ := (pow_succ P _).symm
  have hq1 : L^3 ≤ (P^4410)^4 := by
    rw [← pow_mul]
    exact (pow_le_pow_left₀ hL' hL 3).trans (by rw [←pow_mul]; exact pm (by decide))
  have hq2 : (P^4410)^2 ≤ (ℓ:ℝ)*U := by
    rw [←pow_mul]
    refine ((pm (by decide : 4410*2 ≤ 9800)).trans hUlo).trans ?_
    nlinarith only [mul_nonneg (sub_nonneg.mpr hℓ') hU'.le]
  have hq3 : 2*((ℓ:ℝ)*U)*L^3 ≤ (P^4410)^6 := by
    calc
      _ ≤ P*(P^350*P^10000)*(P^5250)^3 := by gcongr; linarith
      _ = P^(350+10000+5250*3+1) := by rw [←pow_mul,←pow_add,pow_succ,pow_add]; ring
      _ ≤ _ := by rw [←pow_mul]; exact pm (by decide)
  have hcell := stationary_cell (a:=a) (z:=z) (θ:=θ) s hA hl (by exact_mod_cast hU') hL1 hscale hs
    ((width.trans (pm (by decide : 5301 ≤ 9800))).trans hUlo) (pow_pos hp 4410) (hL.trans hg) hq1 hq2 hq3
  have h1 : (2*W+1)/(U:ℝ) ≤ 1/P^2000 := by
    apply (div_le_div_iff₀ hU' (pow_pos hp _)).mpr
    rw [one_mul]
    calc
      _ ≤ P^5301*P^2000 := mul_le_mul_of_nonneg_right (by linarith only [width,hW'] : 2*W+1 ≤ P^5301) (by positivity)
      _ ≤ _ := by rw [←pow_add]; exact (pm (by decide : 5301+2000 ≤ 9800)).trans hUlo
  have h2 : (2*W^2*(W+1))/(U:ℝ)^2 ≤ 1/P^2000 := by
    apply (div_le_div_iff₀ (pow_pos hU' _) (pow_pos hp _)).mpr
    rw [one_mul]
    calc
      _ ≤ 2*(P^5300)^2*(P^5300+P^5300)*P^2000 := by gcongr
      _ = 4*((P^5300)^3*P^2000) := by ring
      _ ≤ P*((P^5300)^3*P^2000) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = P^(5300*3+2000+1) := by rw [←pow_mul,←pow_add,pow_succ]; ring
      _ ≤ (P^9800)^2 := by rw [←pow_mul]; exact pm (by decide)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hUlo 2
  have herr : (z:ℝ)*(8*ℓ*((2*W+1)/U+(2*W^2*(W+1))/(U:ℝ)^2)) ≤ P^4412 := by
    calc
      _ ≤ (z:ℝ)*(8*ℓ*(1/P^2000 + 1/P^2000)) := by gcongr
      _ = (16*((z:ℝ)*ℓ))/P^2000 := by ring
      _ ≤ _ := by
        apply (div_le_iff₀ (pow_pos hp _)).mpr
        calc
          _ ≤ P*(P^5240*P^350) := by gcongr; linarith
          _ = P^(5240+350+1) := by rw [←pow_add,pow_succ]; ring
          _ ≤ _ := by rw [←pow_add]; exact pm (by decide)
  have hmain : 10000*P^4410*((g:ℝ)+1) ≤ P^4412 := by
    calc
      _ = P^4410*(10000*((g:ℝ)+1)) := by ring
      _ ≤ P^4410*P^2 := mul_le_mul_of_nonneg_left hg' (by positivity)
      _ = P^4412 := (pow_add P 4410 2).symm
  refine hcell.trans ((add_le_add hmain herr).trans ?_)
  calc
    P^4412+P^4412 = P^4412*2 := by ring
    _ ≤ P^4412*P := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = P^4413 := (pow_succ P 4412).symm

end
end Legendre.SquareShift
