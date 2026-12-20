import Legendre.P2.Moment.Signed

/-!
# Rational quadratic pieces of the 210-wheel primitive

The signed moment method is from PHASE8.md and phase8_moment.py of
bernkastel299792458/legendre-almost-primes, revision
712e9027e019827c8dfe6b7d5d3948885681399d (Apache-2.0).
-/

namespace Legendre.P2.Moment

open Finset
open scoped ArithmeticFunction.Moebius

/-- The coefficient, after grouping by lcm, at one modulus. -/
def wheelCoeff (s t d : ℕ) : ℤ :=
  ∏ p ∈ d.primeFactors, if p ∣ s ∧ p ∣ t then (p : ℤ) * (p-2) else -(p : ℤ)

def groupedCoeff (s t d : ℕ) : ℤ :=
  ∑ ij ∈ (s.divisors ×ˢ t.divisors).filter (fun ij => ij.1.lcm ij.2 = d),
    (μ ij.1 : ℤ) * μ ij.2 * ij.1 * ij.2

/-- A grouped-coefficient check for one wheel pair. -/
def coefficientsOK (s t : ℕ) : Bool :=
  (List.range (s.lcm t + 1)).all fun d =>
    if d ∈ (s.lcm t).divisors then decide (wheelCoeff s t d = groupedCoeff s t d) else true

private theorem neg_pairPrimitive_eq {s t : ℕ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hc : coefficientsOK s t = true) (x : ℝ) :
    -pairPrimitive s t x =
      ∑ d ∈ (s.lcm t).divisors, (wheelCoeff s t d : ℝ) * (-(d : ℝ) * primitive (x/d)) := by
  have hp : s.lcm t ≠ 0 := (Nat.lcm_pos (Nat.pos_of_ne_zero hs) (Nat.pos_of_ne_zero ht)).ne'
  have hm : ∀ ij ∈ s.divisors ×ˢ t.divisors, ij.1.lcm ij.2 ∈ (s.lcm t).divisors := by
    intro ij hij
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    exact Nat.mem_divisors.mpr ⟨Nat.lcm_dvd
      ((Nat.dvd_of_mem_divisors hi).trans (Nat.dvd_lcm_left _ _))
      ((Nat.dvd_of_mem_divisors hj).trans (Nat.dvd_lcm_right _ _)), hp⟩
  unfold pairPrimitive Selberg.pairSum
  rw [← sum_product', ← sum_fiberwise_of_maps_to hm, ← sum_neg_distrib]
  refine sum_congr rfl fun d hd => ?_
  have he : wheelCoeff s t d = groupedCoeff s t d := by
    have hd' : d ∈ List.range (s.lcm t + 1) :=
      List.mem_range.mpr (Nat.lt_succ_of_le (Nat.divisor_le hd))
    unfold coefficientsOK at hc
    simpa [hd] using List.all_eq_true.mp hc d hd'
  rw [he, groupedCoeff, Int.cast_sum, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun ij hij => ?_
  rw [(mem_filter.mp hij).2]
  push_cast
  ring

/-- Constant, linear and quadratic terms of `-2*w*pairPrimitive (j+u)`, where
`w = lcm s t` and `0 ≤ u < 1`. Keeping the coefficients integral makes the
per-segment checks small. -/
def segment (s t j : ℕ) : ℤ × ℤ × ℤ :=
  let w := s.lcm t
  let ds := w.divisors
  let a (d : ℕ) := wheelCoeff s t d * (w / d : ℕ)
  (∑ d ∈ ds, a d * (j % d : ℕ) * ((d : ℤ) - (j % d : ℕ)),
    ∑ d ∈ ds, a d * ((d : ℤ) - 2 * (j % d : ℕ)),
    -(∑ d ∈ ds, a d))

private theorem fract_on_segment {d j : ℕ} (hd : 0 < d) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u < 1) :
    Int.fract (((j : ℝ)+u)/d) = (((j % d : ℕ) : ℝ)+u)/d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmod : ((j % d : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt j hd)
  have hdiv : (j : ℝ) = (j % d : ℕ) + d * (j / d : ℕ) := by exact_mod_cast (Nat.mod_add_div j d).symm
  rw [hdiv]
  rw [show ((↑(j % d) + ↑d * ↑(j / d)) + u) / (d : ℝ) =
      (↑(j % d) + u) / d + (j / d : ℕ) by field_simp; ring, Int.fract_add_natCast]
  exact Int.fract_eq_self.mpr ⟨div_nonneg (by positivity) hdR.le,
    (div_lt_one hdR).mpr (by linarith)⟩

private theorem fract_period {d w : ℕ} (hd : 0 < d) (hdw : d ∣ w) (a : ℝ) (n : ℤ) :
    Int.fract ((a + (w : ℝ) * n) / d) = Int.fract (a / d) := by
  obtain ⟨k, rfl⟩ := hdw
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h : ((a + (↑(d*k) : ℝ) * n) / (d : ℝ)) =
      a / d + ((k : ℤ) * n : ℤ) := by push_cast; field_simp
  rw [h, Int.fract_add_intCast]

private theorem segment_eq {s t : ℕ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hc : coefficientsOK s t = true) (j : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (n : ℤ) :
    2 * (s.lcm t : ℝ) * (-pairPrimitive s t ((j : ℝ)+u+(s.lcm t : ℝ)*n)) =
      ((segment s t j).1 : ℝ) + ((segment s t j).2.1 : ℝ)*u +
        ((segment s t j).2.2 : ℝ)*u^2 := by
  rw [neg_pairPrimitive_eq hs ht hc]
  unfold segment
  push_cast
  simp only [mul_sum, sum_mul, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd₀ := Nat.pos_of_mem_divisors hd
  have hdw := Nat.dvd_of_mem_divisors hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
  have hdiv : ((s.lcm t / d : ℕ) : ℝ) = (s.lcm t : ℕ) / (d : ℝ) := by
    rw [eq_div_iff hdR.ne']
    exact_mod_cast Nat.div_mul_cancel hdw
  simp only [← Int.natCast_ediv, ← Int.natCast_mod, Int.cast_natCast]
  rw [primitive, fract_period hd₀ hdw, fract_on_segment hd₀ hu hu', hdiv]
  field_simp
  ring

/-- Least endpoint of a concave quadratic on the unit segment. -/
def segmentLower (abc : ℤ × ℤ × ℤ) : ℚ :=
  min (abc.1 : ℚ) (abc.1 + abc.2.1 + abc.2.2)

/-- Greatest endpoint or stationary value of a concave quadratic on the unit segment. -/
def segmentUpper (abc : ℤ × ℤ × ℤ) : ℚ :=
  let a : ℚ := abc.1
  let b : ℚ := abc.2.1
  let c : ℚ := abc.2.2
  if 0 < b ∧ b < -2*c then a - b^2/(4*c) else max a (a+b+c)

private theorem quadratic_bounds (abc : ℤ × ℤ × ℤ) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hc : abc.2.2 ≤ 0) :
    (segmentLower abc : ℝ) ≤ (abc.1 : ℝ) + abc.2.1*u + abc.2.2*u^2 ∧
    (abc.1 : ℝ) + abc.2.1*u + abc.2.2*u^2 ≤ (segmentUpper abc : ℝ) := by
  rcases abc with ⟨a,b,c⟩
  change c ≤ 0 at hc
  have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast hc
  have hprod : 0 ≤ u * (1-u) := mul_nonneg hu (sub_nonneg.mpr hu')
  constructor
  · unfold segmentLower
    push_cast
    have h₁ : min (a : ℝ) (a+b+c) ≤ a := min_le_left _ _
    have h₂ : min (a : ℝ) (a+b+c) ≤ a+b+c := min_le_right _ _
    have hlin := add_le_add (mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ 1-u))
      (mul_le_mul_of_nonneg_right h₂ hu)
    nlinarith [mul_nonneg (neg_nonneg.mpr hcR) hprod]
  · unfold segmentUpper
    dsimp
    split_ifs with h
    · have hb : (0 : ℝ) < b := by exact_mod_cast h.1
      have hb' : (b : ℝ) < -2 * c := by exact_mod_cast h.2
      have hden : (4 : ℝ) * c < 0 := by linarith
      push_cast
      calc
        _ ≤ (a : ℝ) + b*u + c*u^2 + (-(2*c*u+b)^2)/(4*c) :=
          le_add_of_nonneg_right (div_nonneg_of_nonpos
            (neg_nonpos.mpr (sq_nonneg _)) hden.le)
        _ = _ := by
          have hcn : (c : ℝ) ≠ 0 := by
            intro hc0
            rw [hc0, mul_zero] at hden
            exact (lt_irrefl _ hden)
          field_simp [hcn]
          ring
    · push_cast
      by_cases hb : (b : ℝ) ≤ 0
      · apply le_max_of_le_left
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hb hu,
          mul_nonpos_of_nonpos_of_nonneg hcR (sq_nonneg u)]
      · have hb' : (-2 : ℝ) * c ≤ b := by
          have h₁ : (0 : ℚ) < b := by exact_mod_cast lt_of_not_ge hb
          exact_mod_cast le_of_not_gt (fun h₂ => h ⟨h₁,h₂⟩)
        apply le_max_of_le_right
        nlinarith [mul_nonneg (show 0 ≤ (b : ℝ) + 2*c by linarith) (sub_nonneg.mpr hu'),
          mul_nonneg (neg_nonneg.mpr hcR) (sq_nonneg (1-u))]

private theorem primitive_even (x : ℝ) : primitive (-x) = primitive x := by
  unfold primitive
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h]
    ring

private theorem pairPrimitive_even (s t : ℕ) (x : ℝ) :
    pairPrimitive s t (-x) = pairPrimitive s t x := by
  simp only [pairPrimitive, neg_div, primitive_even]

private theorem pairPrimitive_period {s t : ℕ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hc : coefficientsOK s t = true) (x : ℝ) (n : ℤ) :
    pairPrimitive s t (x + (s.lcm t : ℝ)*n) = pairPrimitive s t x := by
  apply neg_inj.mp
  rw [neg_pairPrimitive_eq hs ht hc, neg_pairPrimitive_eq hs ht hc]
  refine sum_congr rfl fun d hd => ?_
  rw [primitive, primitive, fract_period (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd)]

/-- Evenness and periodicity reduce the exact oscillation check to half a period. -/
theorem wheel_oscillation_half {s t : ℕ} (hs : s ≠ 0) (ht : t ≠ 0) {lo hi : ℚ}
    (hc : coefficientsOK s t = true)
    (hsegments : ∀ j ≤ s.lcm t / 2, (segment s t j).2.2 ≤ 0 ∧
      lo ≤ segmentLower (segment s t j) ∧ segmentUpper (segment s t j) ≤ hi) (x y : ℝ) :
    |pairPrimitive s t x - pairPrimitive s t y| ≤ ((hi-lo : ℚ) : ℝ) / (2 * (s.lcm t : ℝ)) := by
  let w : ℝ := s.lcm t
  have hw : 0 < w := by
    show (0 : ℝ) < (s.lcm t : ℝ)
    exact_mod_cast Nat.lcm_pos (Nat.pos_of_ne_zero hs) (Nat.pos_of_ne_zero ht)
  have hhalf (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ w/2) :
      (lo : ℝ) ≤ 2*w*(-pairPrimitive s t z) ∧ 2*w*(-pairPrimitive s t z) ≤ (hi : ℝ) := by
    let j : ℕ := ⌊z⌋.toNat
    have hj : (j : ℤ) = ⌊z⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hz₀)
    have hjR : (j : ℝ) = (⌊z⌋ : ℝ) := by exact_mod_cast hj
    have hj₂ : (j : ℝ)*2 ≤ w := by
      linarith [Int.floor_le z]
    dsimp [w] at hj₂
    have hjle : j ≤ s.lcm t / 2 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by exact_mod_cast hj₂)
    have hpoly := hsegments j hjle
    obtain ⟨hl, hh⟩ := quadratic_bounds (segment s t j) (Int.fract_nonneg z)
      (Int.fract_lt_one z).le hpoly.1
    have he := segment_eq hs ht hc j (Int.fract_nonneg z) (Int.fract_lt_one z) 0
    have harg : (j : ℝ) + Int.fract z + (s.lcm t : ℝ)*(0 : ℤ) = z := by
      rw [hjR, Int.cast_zero, mul_zero, add_zero, add_comm, Int.fract_add_floor]
    rw [harg] at he
    change (lo : ℝ) ≤ 2 * (s.lcm t : ℝ) * (-pairPrimitive s t z) ∧
      2 * (s.lcm t : ℝ) * (-pairPrimitive s t z) ≤ (hi : ℝ)
    rw [he]
    exact ⟨(by exact_mod_cast hpoly.2.1 : (lo : ℝ) ≤ _).trans hl,
      hh.trans (by exact_mod_cast hpoly.2.2)⟩
  have hrange (z : ℝ) :
      (lo : ℝ) ≤ 2*w*(-pairPrimitive s t z) ∧ 2*w*(-pairPrimitive s t z) ≤ (hi : ℝ) := by
    let n : ℤ := ⌊z/w⌋
    let a := z - w*n
    have ha₀ : 0 ≤ a := by
      have h : (n : ℝ)*w ≤ z := (le_div_iff₀ hw).mp (Int.floor_le (z/w))
      dsimp [a]
      linarith
    have haw : a < w := by
      have h : z < ((n : ℝ)+1)*w := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (z/w))
      dsimp [a]
      linarith
    have hza : pairPrimitive s t z = pairPrimitive s t a := by
      rw [show z = a + (s.lcm t : ℝ)*n by dsimp [a, w]; ring, pairPrimitive_period hs ht hc]
    rw [hza]
    by_cases h : a ≤ w/2
    · exact hhalf a ha₀ h
    · have hreflect : pairPrimitive s t (w-a) = pairPrimitive s t a := by
        rw [show w-a = -a + (s.lcm t : ℝ)*(1 : ℤ) by simp [w, sub_eq_add_neg, add_comm],
          pairPrimitive_period hs ht hc, pairPrimitive_even]
      rw [← hreflect]
      exact hhalf (w-a) (sub_nonneg.mpr haw.le) (by linarith)
  apply (le_div_iff₀ (show 0 < (2 : ℝ) * s.lcm t by positivity)).mpr
  rw [← abs_of_nonneg (show 0 ≤ (2 : ℝ) * s.lcm t by positivity), ← abs_mul, abs_le]
  push_cast
  dsimp [w] at hrange
  constructor <;> nlinarith [(hrange x).1, (hrange x).2, (hrange y).1, (hrange y).2]

end Legendre.P2.Moment
