import Legendre.MaxShift.Stationary
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

/-- One complete stationary strip, with a fixed offset from the integral
stationary point, in the reciprocal kernel. This is an estimate on the
original reciprocal phase, not its formal square-root approximation. -/
theorem stationary_strip {A U W s θ L Q : ℝ} {a z ℓ g : ℕ} (u : ℕ → ℕ)
    (hA : 0 < A) (hl : 0 < ℓ) (hU : 0 < U) (hL1 : 1 ≤ L)
    (hscale : 4*(A/ℓ)*L = U^2) (hs : |s| ≤ W) (hwidth : 20*(W+1) ≤ U)
    (hu : ∀ k ∈ Ioc a z, U ≤ (u k:ℝ) ∧ (u k:ℝ) ≤ 2*U ∧ |(u k:ℝ)-Real.sqrt (A/ℓ)*Real.sqrt k-s| ≤ 1)
    (hQ : 0 < Q) (hcap : L ≤ (2:ℝ)^g) (hlength : L^3 ≤ Q^4)
    (hflow : Q^2 ≤ ℓ*U) (hfhigh : 2*(ℓ*U)*L^3 ≤ Q^6) :
    ‖∑ k ∈ Ioc a z, e (A*k/(u k)-θ*k)‖ ≤ 10000*Q*(g+1) +
      (z-a:ℕ)*(8*ℓ*((2*W+1)/U+(2*W^2*(W+1))/U^2)) := by
  by_cases haz : a < z
  swap
  · have hh : z ≤ a := by omega
    rw [Ioc_eq_empty_of_le hh,sum_empty,norm_zero,Nat.sub_eq_zero_of_le hh]
    simp only [Nat.cast_zero,zero_mul,add_zero]
    positivity
  let C := Real.sqrt (A/ℓ)
  have hℓ : 0 < (ℓ:ℝ) := by exact_mod_cast hl
  have hB : 0 < A/ℓ := by positivity
  have hC : 0 < C := Real.sqrt_pos.mpr hB
  have hL : 0 < L := by linarith
  have hW := (abs_nonneg s).trans hs
  have hCs : C^2 = A/ℓ := Real.sq_sqrt hB.le
  have hCs' (k : ℕ) : (C*Real.sqrt k)^2 = (A/ℓ)*k := by
    rw [mul_pow,hCs,Real.sq_sqrt (Nat.cast_nonneg _)]
  have bound (k : ℕ) (hk : k ∈ Ioc a z) :
      3*U ≤ 4*(C*Real.sqrt k) ∧ C*Real.sqrt k ≤ 3*U := by
    obtain ⟨hl,hh,hd⟩ := hu k hk
    change |(u k:ℝ)-C*Real.sqrt k-s| ≤ 1 at hd
    obtain ⟨ha,hb⟩ := abs_le.mp hs
    obtain ⟨hc,he⟩ := abs_le.mp hd
    constructor <;> linarith
  have hba := bound (a+1) (mem_Ioc.mpr (by omega))
  have hbz := bound z (mem_Ioc.mpr ⟨haz,le_rfl⟩)
  have hal : L ≤ (a:ℝ) := by
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ 3*U) hba.1 2
    rw [mul_pow 4,hCs',Nat.cast_add_one] at H
    apply le_of_mul_le_mul_left ?_ hB
    nlinarith only [H,hscale,mul_nonneg hB.le (sub_nonneg.mpr hL1)]
  have hzl : (z:ℝ)+2 ≤ 40*L := by
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ C*Real.sqrt z) hbz.2 2
    rw [hCs'] at H
    apply le_of_mul_le_mul_left ?_ hB
    nlinarith only [H,hscale,mul_nonneg hB.le (sub_nonneg.mpr hL1)]
  have hbal : 100*((ℓ:ℝ)*s^2/C) ≤ (2*(ℓ:ℝ)*C)*L := by
    have H := pow_le_pow_left₀ (show 0 ≤ 20*|s| by positivity) (show 20*|s| ≤ U by linarith) 2
    rw [mul_pow,sq_abs] at H
    have h2 : 100*s^2 ≤ 2*C^2*L := by rw [hCs]; nlinarith only [H,hscale,sq_nonneg s]
    apply le_of_mul_le_mul_right ?_ hC
    calc
      _ = (ℓ:ℝ)*(100*s^2) := by field_simp
      _ ≤ ℓ*(2*C^2*L) := mul_le_mul_of_nonneg_left h2 hℓ.le
      _ = _ := by ring
  have hf : 2*(ℓ:ℝ)*C*Real.sqrt L = ℓ*U := by
    have he : (2*C*Real.sqrt L)^2 = U^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hL.le,hCs]; linarith only [hscale]
    have hp := congrArg Real.sqrt he
    rw [Real.sqrt_sq (by positivity),Real.sqrt_sq hU.le] at hp
    rw [←hp]; ring
  let f (k : ℕ) := e (A*k/(u k)-θ*k)
  let b := 2*(ℓ:ℝ)*C
  let d := ℓ*s^2/C
  let v (k : ℕ) := e (b*Real.sqrt k + d/Real.sqrt k-θ*k)
  have hdual : ‖∑ k ∈ Ioc a z, v k‖ ≤ 10000*Q*(g+1) :=
    root_block hL (by dsimp [b]; positivity) (by dsimp [d]; positivity) hbal hal hzl hQ hcap hlength
      (by dsimp [b]; rwa [hf]) (by dsimp [b]; rwa [hf])
  let E := 8*(ℓ:ℝ)*((2*W+1)/U+(2*W^2*(W+1))/U^2)
  have herr : ‖∑ k ∈ Ioc a z, (f k-v k)‖ ≤ (z-a:ℕ)*E := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => E) fun k hk => ?_).trans_eq ?_)
    · have hcenter : U ≤ 2*(C*Real.sqrt k) := by linarith only [(bound k hk).1,hU]
      exact stationary_change hA hl (Nat.zero_lt_of_lt (mem_Ioc.mp hk).1) hU (hu k hk).1 hcenter hs (hu k hk).2.2
    · simp [Nat.card_Ioc, nsmul_eq_mul]
  change ‖∑ k ∈ Ioc a z, f k‖ ≤ _
  have hid : (∑ k ∈ Ioc a z, f k) = (∑ k ∈ Ioc a z, v k) + ∑ k ∈ Ioc a z, (f k-v k) := by
    rw [sum_sub_distrib]; abel
  rw [hid]
  exact (norm_add_le ..).trans (add_le_add hdual herr)

end
end Legendre.SquareShift
