import Legendre.HyperbolaStrip

/-!
# A quantitative bound on rough pairs near the square

With the sieve scale tied to the smaller coordinate, the two-coordinate estimate
gives a uniform bound per dyadic bin. The strip estimate holds for
arbitrary rough products, not just semiprimes.
-/

open Finset
namespace Legendre.PairSieve
open Density Rough

theorem power_floor {j : ℕ} (hj : 16 ≤ j) : 32*(j+1) ≤ 2^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [pow_succ]; omega

private theorem residual_budget {r t : ℕ} (hr : 512 ≤ r) (ht : t ≤ 135*r) :
    1200*(33*r+1)*((16*r+1)^15+1)*t^2 ≤ 2^r := by
  let j := r/32
  have hh : r ≤ 2^j := by
    refine le_trans ?_ (power_floor (show 16 ≤ j by unfold j; omega))
    unfold j; omega
  have h₁ : 33*r+1 ≤ 2^(6+j) := by
    rw [pow_add]
    norm_num
    omega
  have h₂ : (16*r+1)^15+1 ≤ 2^((5+j)*15+1) := by
    have hu : 16*r+1 ≤ 2^(5+j) := by
      rw [pow_add]
      norm_num
      omega
    conv_rhs => rw [pow_succ,pow_mul]
    have := Nat.pow_le_pow_left hu 15
    have := Nat.one_le_pow 15 (2^(5+j)) (by positivity)
    omega
  have h₃ : t^2 ≤ 2^((8+j)*2) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    rw [pow_add]
    norm_num
    omega
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (by decide : 1200 ≤ 2^11) h₁) h₂) h₃) ?_
  rw [←pow_add,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)

/-- Convert the two-coordinate estimate at any admissible sieve scale
into a count with an inverse-square logarithmic factor. -/
theorem convert_bound {r t n y : ℕ} (hr : 512 ≤ r) (ht : t ≤ 135*r)
    (h : (y:ℚ) ≤ (7/5*n)/(mass (2^(16*r)))^2 +
      1200*(33*r+1)*n/2^r * ((16*(r:ℚ)+1)^15+1)) :
    t^2*y ≤ 210*n := by
  let M := mass (2^(16*r))
  have hm : 693 * (16*(r:ℚ)) / 1000 + 1/2 ≤ M := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using mass_lower (show 4 ≤ 16*r by omega)
  have hc : (135:ℚ)*r ≥ t := by exact_mod_cast ht
  have hh : (41/500:ℚ)*t ≤ M := by linarith only [hm,hc,Nat.cast_nonneg (α:=ℚ) r]
  have hp : 0 < M := by linarith only [hm,Nat.cast_nonneg (α:=ℚ) r]
  have hmain : (t:ℚ)^2*((7/5*n)/M^2) ≤ 209*n := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have hs := pow_le_pow_left₀ (by positivity) hh 2
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℚ) n),
      mul_nonneg (sq_nonneg (t:ℚ)) (Nat.cast_nonneg (α:=ℚ) n)]
  have he : (1200:ℚ)*(33*r+1)*((16*r+1)^15+1)*t^2 ≤ 2^r := by
    exact_mod_cast residual_budget hr ht
  have herr :
      (t:ℚ)^2*(1200*(33*r+1)*n/2^r*((16*(r:ℚ)+1)^15+1)) ≤ n := by
    rw [div_mul_eq_mul_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) n))
  have hout : (t:ℚ)^2*y ≤ 210*n :=
    (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (by
      rw [mul_add]
      exact (add_le_add hmain herr).trans_eq (by ring))
  exact_mod_cast hout

/-- At most 210 n / j² simultaneous rough pairs in each dyadic strip,
uniformly up to the exact square root. -/
theorem dyadic_rough_box {n j : ℕ} (ht : 100000 ≤ j) (hu : j ≤ Nat.log 2 n)
    {R : Finset (Σ _ : ℕ, ℕ)} (hs : R ⊆ strip n (2^j))
    (hR : ∀ z ∈ R, ∀ p ∈ through (2^(16*(j/134))), ¬p ∣ z.1 ∧ ¬p ∣ z.2) :
    j^2 * R.card ≤ 210*n := by
  let r := j/134
  have hn : n ≠ 0 := by intro h; simp [h] at hu; omega
  have hr : 512 ≤ r := by unfold r; omega
  have h₂ : 2^(132*r) ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) (by unfold r; omega)
  have h₃ := Nat.pow_le_of_le_log hn hu
  exact convert_bound hr (by unfold r; omega) (rough_box (by omega)
    (h₂.trans h₃) ((Nat.pow_le_pow_right (by decide) (by omega)).trans h₂) h₃ hs hR)

end Legendre.PairSieve
