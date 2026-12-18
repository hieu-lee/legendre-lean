import Legendre.Rough

/-!
# Signed profiles for a density-indexed sieve

Let s be the logarithmic width divided by a local scale. The positive
error joins a hyperbola to a fifth-power tail at s = 4. The negative
error is capped at one, so sufficiently narrow children require no
estimate at all. The inequalities below are finite-difference versions
of the signed recursion, with no passage to a continuous limit.
-/
namespace Legendre.Profile

def upper (s : ℚ) := if s ≤ 4 then 5/s - 1 else 256/s^5

def lower (s : ℚ) := min 1 (222/s^5)

def rat (p : ℚ) := (p-1)/p

theorem upper_anti {s t : ℚ} (hs : 0 < s) (ht : s ≤ t) : upper t ≤ upper s := by
  unfold upper
  split_ifs with h1 h2
  · gcongr
  · linarith
  · have h3 : 256 / t^5 ≤ (256:ℚ)/4^5 := by gcongr; linarith
    have h4 : 5/(4:ℚ) ≤ 5/s := by gcongr
    linarith
  · gcongr

theorem lower_anti {s t : ℚ} (hs : 0 < s) (ht : s ≤ t) : lower t ≤ lower s := by
  unfold lower
  gcongr

theorem rat_bounds {p : ℚ} (hp : 125 ≤ p) :
    124/125 ≤ rat p ∧ rat p ≤ 1 ∧ p * rat p = p-1 := by
  have hp0 : 0 < p := by linarith
  unfold rat
  exact ⟨(le_div_iff₀ hp0).mpr (by linarith),(div_le_iff₀ hp0).mpr (by linarith),
    by field_simp⟩

private theorem scale_gain {p : ℚ} (hp : 125 ≤ p) :
    98/25 ≤ (p-1) - p * rat p ^ 5 := by
  obtain ⟨hr,_,he⟩ := rat_bounds hp
  have hr0 : 0 ≤ rat p := by linarith
  have h : p * (1-rat p) = 1 := by linarith
  calc
    (98:ℚ)/25 ≤ 124/125 * (1 + 124/125 + (124/125)^2 + (124/125)^3) := by norm_num
    _ ≤ rat p * (1+rat p+rat p^2+rat p^3) := by gcongr
    _ = _ := by
      have hh := congrArg (· * (rat p * (1+rat p+rat p^2+rat p^3))) h
      linarith only [hh,he]

private theorem power_gain {p A s : ℚ} (hp : 125 ≤ p) (hA : 0 ≤ A) (hs : 0 < s) :
    p * (A / (s / rat p)^5) + 98/25 * (A / s^5) ≤ (p-1) * (A / s^5) := by
  have h := mul_le_mul_of_nonneg_right (scale_gain hp) (div_nonneg hA (pow_nonneg hs.le 5))
  rw [div_pow, div_div_eq_mul_div, mul_comm A, mul_div_assoc]
  linarith only [h]

private theorem fourth_bound {s : ℚ} (hs : 0 ≤ s) : s^4 * (6-s) ≤ 640 := by
  have h : 0 ≤ (s-24/5)^2 * (s^3 + 18/5*s^2 + 288/25*s + 3456/125) := by positivity
  linarith only [h]

private theorem tail_to_upper {s : ℚ} (hs : 29/10 < s) :
    upper (s-1) ≤ 98/25 * (222/s^5) := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s-1 := by linarith
  unfold upper
  split_ifs with h
  · have hc : s^5 * (6-s) ≤ 98/25 * 222 * (s-1) := by
      by_cases hg : 4 ≤ s
      · linarith only [mul_le_mul_of_nonneg_right (fourth_bound hs0.le) hs0.le,hg]
      · have hh : 0 ≤ -s^4 + 2*s^3 + 8*s^2 + 32*s + 128 := by
          have h4 : 0 ≤ 4-s := by linarith
          linarith only [mul_nonneg h4 (pow_nonneg hs0.le 3),
            mul_nonneg h4 (pow_nonneg hs0.le 2), hs0]
        have hv : s^4 * (6-s) ≤ 512 := by
          linarith only [mul_nonneg (by linarith : 0 ≤ 4-s) hh]
        linarith only [mul_le_mul_of_nonneg_right hv hs0.le,hs]
    field_simp
    linarith only [hc]
  · have hpow := pow_le_pow_left₀ hs0.le (show s ≤ (5/4)*(s-1) by linarith) 5
    rw [mul_pow] at hpow
    field_simp
    linarith only [hpow,pow_pos hs1 5]

theorem live {s : ℚ} (hs : 0 < s) (hlo : lower s < 1) : 29/10 < s := by
  by_contra! h
  have h1 := pow_le_pow_left₀ hs.le h 5
  have h2 : 1 ≤ 222/s^5 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact (not_lt.mpr (le_min le_rfl h2)) hlo

theorem lower_step {p s : ℚ} (hp : 125 ≤ p) (hs : 0 < s) (hlo : lower s < 1) :
    p * lower (s/rat p) + upper (s-1) ≤ (p-1) * lower s := by
  have hs' := live hs hlo
  have h1 : lower s = 222/s^5 := by
    unfold lower at *
    exact min_eq_right (not_le.mp fun h => (not_lt.mpr (le_min le_rfl h)) hlo).le
  rw [h1]
  refine le_trans ?_ (power_gain hp (by norm_num : (0:ℚ) ≤ 222) hs)
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith))
    (tail_to_upper hs')

private theorem tangent {r y : ℚ} (hr : 0 ≤ r) (hy : r ≤ y) (hy1 : y ≤ 1) :
    y^5-r^5 ≤ 5*(y-r) := by
  have hr1 := hy.trans hy1
  have hy0 := hr.trans hy
  have h : y^4+y^3*r+y^2*r^2+y*r^3+r^4 ≤ 5 := by
    calc
      _ ≤ (1:ℚ)^4+1^3*1+1^2*1^2+1*1^3+1^4 := by gcongr
      _ = 5 := by norm_num
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hy)]

private theorem cross {p s : ℚ} (hp : 125 ≤ p) (hs : 0 < s) (hs4 : s ≤ 4)
    (ht : 4 < s/rat p) :
    p * (256 / (s/rat p)^5) + 98/100 ≤ (p-1) * (5/s-1) := by
  obtain ⟨hr,_,he⟩ := rat_bounds hp
  have hr0 : 0 < rat p := by linarith
  let y := 4 * rat p / s
  have hy : rat p ≤ y := (le_div_iff₀ hs).mpr (by nlinarith)
  have hy1 : y ≤ 1 := (div_le_iff₀ hs).mpr (by linarith only [(lt_div_iff₀ hr0).mp ht])
  have h1 := mul_le_mul_of_nonneg_left (tangent hr0.le hy hy1) (by linarith : 0 ≤ p)
  have h2 : (256:ℚ) / (s/rat p)^5 = y^5/4 := by
    unfold y
    rw [div_pow,div_div_eq_mul_div,div_pow]
    ring
  have h3 : p*y = 4*(p-1)/s := by
    unfold y
    rw [← mul_div_assoc, mul_left_comm, he]
  have h4 : (p-1) * (5/s-1) = 5/4*(p*y) - (p-1) := by rw [h3]; ring
  rw [h2,h4]
  linarith only [h1,he,scale_gain hp]

private theorem tail_to_lower {s : ℚ} (hs : 4 < s) :
    lower (s-1) ≤ 98/25 * (256/s^5) := by
  refine (min_le_right _ _).trans ?_
  have h1 : 0 < s-1 := by linarith
  have h2 : 0 < s := by linarith
  have h := pow_le_pow_left₀ h2.le (show s ≤ (4/3)*(s-1) by linarith) 5
  rw [mul_pow] at h
  field_simp
  linarith only [h,pow_pos h1 5]

theorem upper_step {p s d : ℚ} (hp : 125 ≤ p) (hs : 0 < s) (hd : d ≤ 1)
    (hl : 1 < s → d ≤ lower (s-1)) :
    p * upper (s/rat p) + d ≤ (p-1) * upper s := by
  obtain ⟨hr,hr1,he⟩ := rat_bounds hp
  have hr0 : 0 < rat p := by linarith
  by_cases ht : s/rat p ≤ 4
  · have hs4 : s ≤ 4 := by linarith only [hr1,(div_le_iff₀ hr0).mp ht]
    rw [upper, ite_eq_left ht, upper, ite_eq_left hs4, div_div_eq_mul_div]
    have h : p * (5 * rat p / s) = (p-1) * (5/s) := by
      rw [← mul_div_assoc,mul_left_comm,he]
      ring
    linarith only [hd,h]
  rw [upper,ite_eq_right ht]
  by_cases hs4 : s ≤ 4
  · rw [upper, ite_eq_left hs4]
    have hs0 : 2968/1000 ≤ s-1 := by linarith only [hr,(lt_div_iff₀ hr0).mp (not_le.mp ht)]
    have hh : d ≤ 98/100 := by
      refine (hl (by linarith)).trans ((min_le_right _ _).trans ?_)
      exact (div_le_iff₀ (pow_pos (by linarith : 0 < s-1) 5)).mpr
        (by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 2968/1000) hs0 5])
    exact (add_le_add_right hh _).trans (cross hp hs hs4 (not_le.mp ht))
  rw [upper,ite_eq_right hs4]
  have h := (hl (by linarith)).trans (tail_to_lower (not_le.mp hs4))
  exact (add_le_add_right h _).trans (power_gain hp (by norm_num) hs)

end Legendre.Profile
