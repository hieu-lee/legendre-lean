import Legendre.P2.Tree.Interpolation
import Legendre.P2.Tree.Price

namespace Legendre.P2.Tree

theorem certified_profiles : ProfileBounds E O lowerBudget upperBudget where
  lower_nonneg x _ := (grid_nonneg upperGrid 64 448 (x - 1)).2
  upper_nonneg x _ := by
    rw [upperBudget]
    split
    · have h := (grid_nonneg lowerGrid 128 384 2).2
      linarith
    · exact (grid_nonneg lowerGrid 128 384 (x - 1)).2
  lower_increment x y hx hxy := by
    have h := (upper_profile_interval (s := x - 1) (t := y - 1)
      (by linarith) (by linarith)).2
    simpa only [show y - 1 - (x - 1) = y - x by ring, sub_add_cancel] using h
  upper_increment x y _ hxy := by
    by_cases hy : y ≤ 3
    · simp only [upperBudget, ite_eq_left hy, ite_eq_left (hxy.trans hy), upperCharge,
        ite_eq_right (not_lt.mpr hy)]
      nlinarith only []
    have hy' := lt_of_not_ge hy
    have hc : upperCharge E y ≤ E (y - 1) := by simp [upperCharge, hy']
    have hc' : upperCharge E y ≤ 1 := by simp [upperCharge, hy']
    by_cases hx : x ≤ 3
    · simp only [upperBudget, ite_eq_left hx, ite_eq_right hy]
      have h := (lower_profile_interval (s := 2) (t := y - 1) le_rfl (by linarith)).2
      have h₁ := mul_le_mul_of_nonneg_left hc (show 0 ≤ y - 1 - 2 by linarith)
      have h₂ := mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr hx)
      nlinarith only [h, h₁, h₂]
    · simp only [upperBudget, ite_eq_right hx, ite_eq_right hy]
      have h := (lower_profile_interval (s := x - 1) (t := y - 1)
        (by linarith [lt_of_not_ge hx]) (by linarith)).2
      exact (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hxy)).trans
        (by simpa only [show y - 1 - (x - 1) = y - x by ring] using h)
  lower_price _ := lower_profile_price
  upper_price _ := upper_profile_price

/-- The smaller Euler coordinate gives the normalized lower price.
The odd divisor model has nominal mass A/2, with scale ℓ. -/
theorem lower_ledger_price {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p)
    {c σ ℓ : ℝ} (hc : 0 < c) (hσ : 0 < σ) (hℓ : 0 < ℓ)
    (hV : (1.12077 : ℝ) ≤ c * ℓ * density ps)
    (hs : 2 ≤ (1.12077 : ℝ) * σ / (1.1266 * c))
    (hfee : E ((1.12077 : ℝ) * σ / (1.1266 * c)) ≤ 1) :
    (1.12077 : ℝ) / (2 * c) * (1 - E ((1.12077 : ℝ) * σ / (1.1266 * c))) ≤
      (ℓ / 2) * mainValue E ps false (σ * ℓ / 1.1266) := by
  have hd : 0 < σ * ℓ / (1.1266 : ℝ) := by positivity
  have hcoordinate : (1.12077 : ℝ) * σ / (1.1266 * c) ≤
      σ * ℓ / 1.1266 * density ps := by
    apply (div_le_iff₀ (by positivity : 0 < (1.1266 : ℝ) * c)).mpr
    have h := mul_le_mul_of_nonneg_right hV hσ.le
    convert h using 1; ring
  have hmass : (1.12077 : ℝ) / (2 * c) ≤ (ℓ / 2) * density ps := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * c)).mpr
    convert hV using 1; ring
  have hm := main_lower certified_profiles ps hp hd (hs.trans hcoordinate)
  have he := (lower_profile_interval hs hcoordinate).1
  calc
    _ ≤ ((ℓ / 2) * density ps) * (1 - E ((1.12077 : ℝ) * σ / (1.1266 * c))) :=
      mul_le_mul_of_nonneg_right hmass (sub_nonneg.mpr hfee)
    _ ≤ ((ℓ / 2) * density ps) * (1 - E (σ * ℓ / 1.1266 * density ps)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left he _) (mul_nonneg (by positivity) (density_pos ps hp).le)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- The polygonal upper price uses the same lower bound for the coordinate
and the upper bound for the Euler density. -/
theorem upper_ledger_price {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p)
    {c σ ℓ : ℝ} (hc : 0 < c) (hσ : 0 < σ) (hℓ : 0 < ℓ)
    (hV₁ : (1.12077 : ℝ) ≤ c * ℓ * density ps)
    (hV₂ : c * ℓ * density ps ≤ (1.1266 : ℝ))
    (hs : 1 ≤ (1.12077 : ℝ) * σ / (1.1266 * c)) :
    (ℓ / 2) * mainValue E ps true (σ * ℓ / 1.1266) ≤
      (1.1266 : ℝ) / (2 * c) * (1 + O ((1.12077 : ℝ) * σ / (1.1266 * c))) := by
  have hd : 0 < σ * ℓ / (1.1266 : ℝ) := by positivity
  have hcoordinate : (1.12077 : ℝ) * σ / (1.1266 * c) ≤
      σ * ℓ / 1.1266 * density ps := by
    apply (div_le_iff₀ (by positivity : 0 < (1.1266 : ℝ) * c)).mpr
    have h := mul_le_mul_of_nonneg_right hV₁ hσ.le
    convert h using 1; ring
  have hmass : (ℓ / 2) * density ps ≤ (1.1266 : ℝ) / (2 * c) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * c)).mpr
    convert hV₂ using 1; ring
  have hm := main_upper certified_profiles ps hp hd (hs.trans hcoordinate)
  have he := (upper_profile_interval hs hcoordinate).1
  have hn : 0 ≤ O ((1.12077 : ℝ) * σ / (1.1266 * c)) :=
    (grid_nonneg upperGrid 64 448 _).1
  calc
    _ ≤ ((ℓ / 2) * density ps) * (1 + O (σ * ℓ / 1.1266 * density ps)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ ((ℓ / 2) * density ps) * (1 + O ((1.12077 : ℝ) * σ / (1.1266 * c))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (mul_nonneg (by positivity) (density_pos ps hp).le)
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (by linarith)

/-- The short upper price uses the exact branch budget and is independent
of the cap once the true Euler coordinate is at most 3. -/
theorem short_upper_ledger_price {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p)
    {σ ℓ : ℝ} (hσ : 0 < σ) (hℓ : 0 < ℓ)
    (hs' : (σ * ℓ / 1.1266) * density ps ≤ 3) :
    (ℓ / 2) * mainValue E ps true (σ * ℓ / 1.1266) ≤
      3 * 1.1266 * (1 + height upperGrid 128) / (2 * σ) := by
  have hd : 0 < σ * ℓ / (1.1266 : ℝ) := by positivity
  have h := main_upper_of_budget certified_profiles ps hp hd
    (Q := 3 * (1 + height upperGrid 128) / (σ * ℓ / 1.1266)) (by
      rw [mul_div_cancel₀ _ hd.ne']
      exact short_upper_budget hs')
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ℓ / 2)).trans_eq ?_
  field_simp [hσ.ne', hℓ.ne']

end Legendre.P2.Tree
