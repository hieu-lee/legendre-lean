import Legendre.Periodic
import Legendre.Reciprocal

/-!
# A periodic multiplier on a reciprocal phase

At nonzero rational frequencies a small forward drop stays within
the first cell. Larger drops use the tilted second-derivative bound.
The price saved on each nonzero frequency pays for completing an
arbitrary periodic multiplier. The sole zero mode is costed separately.
-/

open Finset Real
namespace Legendre.Reciprocal

private theorem tilted_price {U F a b q j : ℕ} (hU : 0 < U) (hF : 0 < F)
    (ha : U ≤ a) (hb : b ≤ 2*U) (hj : 0 < j) (hjq : j < q)
    {L : ℝ} (hL : 0 < L) (hhi : 256*q*L*(F:ℝ)^4 ≤ (U:ℝ)^2)
    (hsize : 256*(q:ℝ)^2*(F:ℝ)^4 ≤ U) :
    ‖∑ u ∈ Ioc a b, e (L * U / u - (j:ℝ)/q*u)‖ ≤ 32*U/((F:ℝ)^2*√q) := by
  have hq := hj.trans hjq
  have hq₀ : (0:ℝ) < q := by exact_mod_cast hq
  have hF₀ : (0:ℝ) < F := by exact_mod_cast hF
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hF₁ : (1:ℝ) ≤ F := by exact_mod_cast hF
  have hU₀ : (0:ℝ) < U := by exact_mod_cast hU
  have hq' := Real.sqrt_pos.mpr hq₀
  rcases le_total (2*q*L) (U:ℝ) with hh|hh
  · refine (rational_low hU ha hb hj hjq hL hh).trans ?_
    have h₁ : √q ≤ (q:ℝ) := by
      exact Real.sqrt_le_left hq₀.le |>.mpr (by nlinarith only [hq₁])
    have h₂ : (F:ℝ)^2 ≤ (F:ℝ)^4 := pow_le_pow_right₀ hF₁ (by decide)
    have h₃ := mul_le_mul h₂ h₁ (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₃ hq₀.le,hsize,hU₀]
  · have h₁ : 16*√q*√L*(F:ℝ)^2 ≤ U := by
      apply le_of_sq_le_sq _ hU₀.le
      rw [mul_pow,mul_pow,mul_pow,sq_sqrt hq₀.le,sq_sqrt hL.le]
      linarith only [hhi]
    have h₂ : 8*√q*(F:ℝ)^2 ≤ √L := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,sq_sqrt hq₀.le,sq_sqrt hL.le]
      apply le_of_mul_le_mul_left _ hq₀
      linarith only [hsize,hh,hU₀]
    have h₃ : (j:ℝ)/q ≤ 1 := (div_le_one hq₀).mpr (by exact_mod_cast hjq.le)
    have h₄ : (1+(j:ℝ)/q)*U/√L ≤ 2*U/√L := by
      gcongr; linarith
    refine (second_linear (show 0 ≤ (j:ℝ)/q by positivity) hU ha hb hL).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right h₄ _) (by norm_num : (0:ℝ) ≤ 32)) ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg L),
      mul_le_mul_of_nonneg_right h₂ hU₀.le,show 0 ≤ (U:ℝ)*√L by positivity]

/-- A periodic analogue of `band_phase`: the same O(U/F²) upper price,
without multiplying it by the number of residue classes. -/
theorem periodic_band {U F a b q : ℕ} (hq : 0 < q) (hU : 0 < U) (hF : 0 < F)
    (ha : U ≤ a) (hb : b ≤ 2*U) {L : ℝ} (hlo : (F:ℝ)^2 ≤ L)
    (hhi : 256*q*L*(F:ℝ)^4 ≤ (U:ℝ)^2)
    (hsize : 256*(q:ℝ)^2*(F:ℝ)^4 ≤ U)
    (w : ℕ → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖∑ u ∈ Ioc a b, w (u%q) * e (L * U / u)‖ ≤ 48*U/(F:ℝ)^2 := by
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℝ) < U := by exact_mod_cast hU
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hlo
  have h₀ : ‖∑ u ∈ Ioc a b, e (L * U / u)‖ ≤ 12*U/(F:ℝ)^2 := by
    refine (band_phase hU (show 0 < 2*F by positivity) ha hb ?_ ?_).trans_eq ?_
    · push_cast
      linarith only [hlo]
    · push_cast
      linarith only [hhi,mul_le_mul_of_nonneg_right hq₁ (show 0 ≤ L*(F:ℝ)^4 by positivity),
        show 0 ≤ L*(F:ℝ)^4 by positivity]
    · push_cast
      field_simp
      ring
  refine (periodic_bound hq w hw (Ioc a b) (fun u => L * U / u)
    (B:=12*U/(F:ℝ)^2) (C:=32*U/((F:ℝ)^2*√q)) (by positivity) (by positivity) ?_).trans ?_
  · intro j hj
    by_cases hz : j = 0
    · simp only [hz,Nat.cast_zero,zero_div,zero_mul,sub_zero,ite_true]
      exact h₀.trans (le_add_of_nonneg_left (by positivity))
    rw [ite_eq_right hz,add_zero]
    exact tilted_price hU hF ha hb (Nat.pos_of_ne_zero hz) (mem_range.mp hj) hL hhi hsize
  · have hq' : 0 < √q := by positivity
    field_simp
    linarith

end Legendre.Reciprocal
