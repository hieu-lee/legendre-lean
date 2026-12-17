import Legendre.MaxShift.Reindex
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

/-- Saving for the original reciprocal bilinear kernel after removing its
low-k tail. Every term is kept and exactly one complementary estimate applies. -/
theorem critical_tail {P A θ : ℝ} {a z R U g : ℕ}
    (hP : 64 ≤ P) (hA : 0 < A) (hA' : 4*A ≤ (U:ℝ)^2) (hR' : 0 < R)
    (hUlo : P^9800 ≤ (U:ℝ)) (hUhi : (U:ℝ) ≤ P^10000)
    (hR : (R:ℝ) ≤ P^350) (hz : (z:ℝ) ≤ P^5240) (hzR : (z:ℝ)*R ≤ P^5250)
    (hg : P^5250 ≤ (2:ℝ)^g) (hg' : 10000*((g:ℝ)+1) ≤ P^2)
    (hspace : 144*(R:ℝ)^3*(P^5300+1)^2 ≤ A*(a+1)) (hmax : A*z ≤ (R:ℝ)*U^2)
    (hT : P^5300*U ≤ A*(a+1)) :
    ‖∑ k ∈ Ioc a z, ∑ u ∈ Ioc U (2*U), e (A*k/u-θ*k)‖ ≤ (U:ℝ)/P^49 := by
  have hp : 0 < P := by linarith
  have hP' : 1 ≤ P := by linarith
  have pm {i j : ℕ} (h : i ≤ j) : P^i ≤ P^j := pow_le_pow_right₀ hP' h
  have hU' : 0 < (U:ℝ) := (pow_pos hp _).trans_le hUlo
  have hN := near_bound (a:=a) (θ:=θ) hP hA hA' hUlo hUhi hR hz hg hg'
  have hF (k : ℕ) (hk : k ∈ Ioc a z) (m : ℕ) (hm : m ∈ range R) :=
    far_cell (θ:=θ) (m:=m) hA hp (by exact_mod_cast hU')
      (hT.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Ioc.mp hk).1 : (a:ℝ)+1 ≤ k) hA.le))
      (show 2*((m:ℝ)+1) ≤ P^5300 by
        have he : (m:ℝ)+1 ≤ R := by exact_mod_cast mem_range.mp hm
        calc
          _ ≤ P*P^350 := mul_le_mul (by linarith) (he.trans hR) (by positivity) hp.le
          _ = P^351 := by rw [mul_comm]; exact (pow_succ P _).symm
          _ ≤ _ := pm (by decide))
  have hS : ‖∑ k ∈ Ioc a z, ∑ m ∈ range R, farKernel A P θ U k m‖ ≤ 20*(z*R)*U/P^5300 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun k hk => (norm_sum_le _ _).trans (sum_le_sum (hF k hk)))).trans ?_)
    simp only [sum_const,card_range,Nat.card_Ioc,nsmul_eq_mul]
    have he : ((z-a:ℕ):ℝ) ≤ z := by exact_mod_cast Nat.sub_le z a
    calc
      _ ≤ (z:ℝ)*(R*(20*U/P^5300)) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by ring
  have hs : P^9716 ≤ (U:ℝ)/P^50 := (le_div_iff₀ (pow_pos hp _)).mpr (by
    rw [←pow_add]; exact (pm (by decide : 9716+50 ≤ 9800)).trans hUlo)
  have hf : 20*((z:ℝ)*R)*U/P^5300 ≤ 20*(U/P^50) := by
    calc
      _ ≤ 20*P^5250*U/P^5300 := by gcongr
      _ = _ := by rw [show (5300:ℕ)=5250+50 by decide,pow_add]; field_simp
  have hall := kernel_assembly (θ:=θ) hA hp hR' hspace hmax
  rw [hall]
  refine (norm_add_le _ _).trans ((add_le_add (hN.trans hs) (hS.trans hf)).trans ?_)
  rw [show (50:ℕ)=49+1 by decide,pow_succ]
  apply (le_div_iff₀ (pow_pos hp 49)).mpr
  have hev : ((U:ℝ)/(P^49*P)+20*((U:ℝ)/(P^49*P)))*P^49=21*(U:ℝ)/P := by field_simp; ring
  rw [hev,div_le_iff₀ hp]
  nlinarith only [mul_nonneg hU'.le (show 0 ≤ P-21 by linarith)]

end
end Legendre.SquareShift
