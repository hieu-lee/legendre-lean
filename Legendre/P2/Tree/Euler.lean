import Legendre.P2.Tree.Basic

namespace Legendre.P2.Tree

noncomputable def density : List ℕ → ℝ := survival (fun p => 1 / (p : ℝ))

theorem density_cons (p : ℕ) (ps : List ℕ) :
    density (p :: ps) = (1 - 1 / (p : ℝ)) * density ps := rfl

theorem density_pos (ps : List ℕ) (hp : ∀ p ∈ ps, 1 < p) : 0 < density ps := by
  induction ps with
  | nil => exact zero_lt_one
  | cons p ps ih =>
    have h : (1 : ℝ) < p := by exact_mod_cast hp p (by simp)
    rw [density_cons]
    exact mul_pos (sub_pos.mpr ((div_lt_iff₀ (by linarith : (0 : ℝ) < p)).2 (by linarith only [h]))) (ih (by
      intro q hq
      exact hp q (by simp [hq])))

private theorem density_le (p : ℕ) (ps : List ℕ) (h : 0 ≤ density ps) :
    density (p :: ps) ≤ density ps := by
  rw [density_cons]
  exact mul_le_of_le_one_left h (by linarith [show 0 ≤ 1 / (p : ℝ) by positivity])

theorem density_le_one (ps : List ℕ) (hp : ∀ p ∈ ps, 1 < p) :
    density ps ≤ 1 := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    have htail : ∀ q ∈ ps, 1 < q := fun q hq => hp q (by simp [hq])
    exact (density_le p ps (density_pos ps htail).le).trans (ih htail)

/-- The Euler coordinates use the log level divided by the tag constant.
An Euler step with head prime p has width d·V(p)/p. -/
noncomputable def rightSum (F : ℝ → ℝ) (d : ℝ) : List ℕ → ℝ
  | [] => 0
  | p :: ps => rightSum F d ps + d * density ps / (p : ℝ) * F (d * density ps)

private theorem coordinate_width (p : ℕ) (ps : List ℕ) (d : ℝ) :
    d * density ps - d * density (p :: ps) = d * density ps / (p : ℝ) := by
  rw [density_cons]
  ring

/-- Right-endpoint quadrature. In an application, F is decreasing and B is
its remaining tail integral, so the increment condition follows by
integrating the pointwise lower bound F(y) on [x,y]. -/
theorem rightSum_le (F B : ℝ → ℝ) (a d : ℝ) (hd : 0 ≤ d) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 1 < p) (ha : a ≤ d * density ps)
    (hB : ∀ x y, a ≤ x → x ≤ y → (y - x) * F y ≤ B x - B y) :
    rightSum F d ps ≤ B (d * density ps) - B d := by
  induction ps with
  | nil => simp [rightSum, density, survival]
  | cons p ps ih =>
    have htail : ∀ q ∈ ps, 1 < q := fun q hq => hp q (by simp [hq])
    have hxy := mul_le_mul_of_nonneg_left (density_le p ps (density_pos ps htail).le) hd
    have h := hB _ _ ha hxy
    rw [coordinate_width] at h
    exact (add_le_add (ih htail (ha.trans hxy)) h).trans_eq (by ring)

/-- Charge 1 to a skipped upper branch in the range where the lower
profile has no applicable improvement. -/
noncomputable def upperCharge (E : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 3 < y then min 1 (E (y - 1)) else 1

noncomputable def eulerTerms (E : ℝ → ℝ) (ps : List ℕ) (upper : Bool) (d : ℝ) :
    List Term := by
  classical
  exact terms (fun qs _ => 1 / density qs)
    (fun qs _ t => 3 < t * density qs ∧ E (t * density qs - 1) < 1) ps upper d

noncomputable def mainValue (E : ℝ → ℝ) (ps : List ℕ) (upper : Bool) (d : ℝ) : ℝ :=
  value (eulerTerms E ps upper d) (fun n => 1 / (n : ℝ))

private theorem reciprocal_child (row : List Term) (p : ℕ) :
    value row (fun m => 1 / ((p * m : ℕ) : ℝ)) =
      (1 / (p : ℝ)) * value row (fun m => 1 / (m : ℝ)) := by
  apply value_scale
  intro t _
  push_cast
  simp [div_eq_mul_inv, mul_inv_rev, mul_comm]

private theorem main_lower_cons (E : ℝ → ℝ) (p : ℕ) (ps : List ℕ) (d : ℝ) :
    mainValue E (p :: ps) false d = mainValue E ps false d -
      (1 / (p : ℝ)) * mainValue E ps true (d - 1 / density ps) := by
  classical
  simp only [mainValue, eulerTerms, value_lower_cons, reciprocal_child]

private theorem main_upper_cons (E : ℝ → ℝ) (p : ℕ) (ps : List ℕ) (d : ℝ) :
    mainValue E (p :: ps) true d = mainValue E ps true d -
      if 3 < d * density ps ∧ E (d * density ps - 1) < 1 then
        (1 / (p : ℝ)) * mainValue E ps false (d - 1 / density ps)
      else 0 := by
  classical
  simp only [mainValue, eulerTerms, value_upper_cons, reciprocal_child]

private theorem child_coordinate (v d : ℝ) (hv : v ≠ 0) :
    (d - 1 / v) * v = d * v - 1 := by
  rw [sub_mul, div_mul_cancel₀ _ hv]

/-- Analytic inputs to the deterministic tree. L and U are budgets in the
Euler coordinate, with L starting at s-1 and U charging skipped branches. -/
structure ProfileBounds (E O L U : ℝ → ℝ) : Prop where
  lower_nonneg : ∀ x, 2 ≤ x → 0 ≤ L x
  upper_nonneg : ∀ x, 0 ≤ x → 0 ≤ U x
  lower_increment : ∀ x y, 2 ≤ x → x ≤ y →
    (y - x) * O (y - 1) ≤ L x - L y
  upper_increment : ∀ x y, 0 ≤ x → x ≤ y →
    (y - x) * upperCharge E y ≤ U x - U y
  lower_price : ∀ x, 2 ≤ x → L x ≤ x * E x
  upper_price : ∀ x, 1 ≤ x → U x ≤ x * O x

/-- The scaled Euler main-term errors are bounded by the right-endpoint sums.
The upper branch also covers the short levels below s = 1. -/
theorem euler_errors {E O L U : ℝ → ℝ} (P : ProfileBounds E O L U)
    (ps : List ℕ) (hp : ∀ p ∈ ps, 1 < p) (d : ℝ) (hd : 0 < d) :
    (2 ≤ d * density ps →
      d * (density ps - mainValue E ps false d) ≤ rightSum (fun y => O (y - 1)) d ps) ∧
    (0 ≤ d * density ps →
      d * (mainValue E ps true d - density ps) ≤ rightSum (upperCharge E) d ps) := by
  induction ps generalizing d with
  | nil =>
    constructor <;> intro _ <;>
      simp [density, survival, mainValue, eulerTerms, terms, value, sign, rightSum]
  | cons p ps ih =>
    have htail : ∀ q ∈ ps, 1 < q := fun q hq => hp q (by simp [hq])
    have hv := density_pos ps htail
    have hxy := mul_le_mul_of_nonneg_left (density_le p ps hv.le) hd.le
    have hcoord := child_coordinate (density ps) d hv.ne'
    have hlevels {a : ℝ} (ha : 1 ≤ a) (hx : a ≤ d * density ps - 1) :
        0 < d - 1 / density ps := by
      by_contra! hh
      linarith [mul_nonpos_of_nonpos_of_nonneg hh hv.le]
    have hr : 0 ≤ 1 / (p : ℝ) := by positivity
    constructor
    · intro hs
      have hy := hs.trans hxy
      have hz : 1 ≤ d * density ps - 1 := by linarith
      have hz' : 0 ≤ (d - 1 / density ps) * density ps := by rw [hcoord]; linarith
      have hi := (ih htail (d - 1 / density ps) (hlevels le_rfl hz)).2 hz'
      have hb := rightSum_le (upperCharge E) U 0 _ (hlevels le_rfl hz).le ps htail
        hz' P.upper_increment
      have hn := P.upper_nonneg _ (hlevels le_rfl hz).le
      have hc := P.upper_price ((d - 1 / density ps) * density ps) (by rwa [hcoord])
      rw [hcoord] at hb hc
      have hm : mainValue E ps true (d - 1 / density ps) - density ps ≤
          density ps * O (d * density ps - 1) := by
        apply (mul_le_mul_iff_right₀ (hlevels le_rfl hz)).mp
        rw [← mul_assoc, hcoord]
        exact hi.trans (hb.trans ((sub_le_self _ hn).trans hc))
      have hterm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hr) hd.le
      have hsame := (ih htail d hd).1 hy
      rw [main_lower_cons, density_cons, rightSum]
      simp only [div_eq_mul_inv, one_mul] at hterm ⊢
      nlinarith only [hterm, hsame]
    · intro hs
      have hy := hs.trans hxy
      have hsame := (ih htail d hd).2 hy
      rw [main_upper_cons, density_cons, rightSum]
      by_cases hgate : 3 < d * density ps ∧ E (d * density ps - 1) < 1
      · have hz : 2 ≤ d * density ps - 1 := by linarith [hgate.1]
        have hdc := hlevels (by norm_num) hz
        have hz' : 2 ≤ (d - 1 / density ps) * density ps := by rwa [hcoord]
        have hi := (ih htail _ hdc).1 hz'
        have hb := rightSum_le (fun y => O (y - 1)) L 2 _ hdc.le ps htail
          hz' P.lower_increment
        have hn : 0 ≤ L (d - 1 / density ps) := P.lower_nonneg _ (hz'.trans
          (by simpa using mul_le_mul_of_nonneg_left (density_le_one ps htail) hdc.le))
        have hc := P.lower_price _ hz'
        rw [hcoord] at hb hc
        have hm : density ps - mainValue E ps false (d - 1 / density ps) ≤
            density ps * E (d * density ps - 1) := by
          apply (mul_le_mul_iff_right₀ hdc).mp
          rw [← mul_assoc, hcoord]
          exact hi.trans (hb.trans ((sub_le_self _ hn).trans hc))
        have hterm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hr) hd.le
        rw [ite_eq_left hgate, upperCharge, ite_eq_left hgate.1, min_eq_right hgate.2.le]
        simp only [div_eq_mul_inv, one_mul] at hterm ⊢
        nlinarith only [hterm, hsame]
      · have hskip : upperCharge E (d * density ps) = 1 := by
          unfold upperCharge
          split
          · exact min_eq_left (le_of_not_gt (fun he => hgate ⟨by assumption, he⟩))
          · rfl
        rw [ite_eq_right hgate, hskip]
        simp only [div_eq_mul_inv, one_mul, mul_one] at ⊢
        nlinarith only [hsame]

end Legendre.P2.Tree
