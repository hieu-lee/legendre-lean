import Legendre.P2.Moment.Absolute

/-! Absolute prices pay the mixed orders and the full auxiliary square. -/

namespace Legendre.P2.Moment

open Finset Selberg
noncomputable section

/-- First absolute moment of a general divisor polynomial. -/
def absoluteMoment (D : Finset ℕ) (base : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, (d : ℝ) * |base d|

/-- The averaged residue error is bounded by the product of the two first moments. -/
theorem abs_bilinear_discrepancy_le (D E : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hE : ∀ e ∈ E, 0 < e)
    (base correction : ℕ → ℝ) (X A : ℝ) {B q : ℝ} (hB : 0 < B) (hq : 0 < q) :
    |∑ d ∈ D, ∑ e ∈ E, base d * correction e * discrepancy X A B q (d.lcm e)| ≤
      q/(4*B) * absoluteMoment D base * absoluteMoment E correction := by
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ E, q/(4*B) * (d * |base d|) * (e * |correction e|) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
      have hm : (0 : ℝ) < (d.lcm e : ℕ) := by exact_mod_cast Nat.lcm_pos (hD d hd) (hE e he)
      have h₀ : (d.lcm e : ℝ) ≤ (d : ℝ)*e := by
        exact_mod_cast (Nat.lcm_le_mul (hD d hd) (hE e he))
      have h := (abs_residueError_le X A 0 hB (mul_pos hq hm)).trans (min_le_right _ _)
      rw [abs_mul, abs_mul]
      calc
        _ ≤ |base d| * |correction e| * (q * (d.lcm e : ℕ) / (4*B)) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ ≤ |base d| * |correction e| * (q * ((d : ℝ)*e) / (4*B)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hq.le) (by positivity))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = _ := by ring
    _ = (∑ d ∈ D, (q/(4*B) * (d * |base d|)) *
          (∑ e ∈ E, (e : ℝ) * |correction e|)) := by
      exact sum_congr rfl fun d _ => by rw [mul_sum]
    _ = _ := by
      unfold absoluteMoment
      rw [← sum_mul, ← mul_sum]

/-- The footprint of adding a correction charges both mixed orders and the
whole correction square. `M` can be the normalized weighted moment of a mixture. -/
theorem correction_discrepancy_le (D : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (base correction : ℕ → ℝ) (X A : ℝ)
    {B q R M B₀ : ℝ} (hB : 0 < B) (hq : 0 < q)
    (hM : absoluteMoment D base ≤ R^2*M) (h₀ : absoluteMoment D correction ≤ R^2*B₀) :
    |(∑ d ∈ D, ∑ e ∈ D, (base d+correction d)*(base e+correction e)*discrepancy X A B q (d.lcm e)) -
      (∑ d ∈ D, ∑ e ∈ D, base d*base e*discrepancy X A B q (d.lcm e))| ≤
      q*R^4/(4*B) * (B₀ * (2*M+B₀)) := by
  let Q (f g : ℕ → ℝ) :=
    ∑ d ∈ D, ∑ e ∈ D, f d * g e * discrepancy X A B q (d.lcm e)
  have he : Q (fun d => base d+correction d) (fun e => base e+correction e) - Q base base = Q base correction + Q correction base + Q correction correction := by
    unfold Q
    simp only [mul_add, add_mul, sum_add_distrib]
    ring
  have ha : 0 ≤ absoluteMoment D base := sum_nonneg fun d _ =>
    mul_nonneg (Nat.cast_nonneg d) (abs_nonneg _)
  have hb : 0 ≤ absoluteMoment D correction := sum_nonneg fun d _ =>
    mul_nonneg (Nat.cast_nonneg d) (abs_nonneg _)
  have hcoeff : 0 ≤ q/(4*B) := by positivity
  have hPrice {a b a' b' : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
      (ha' : a ≤ a') (hb' : b ≤ b') : q/(4*B)*a*b ≤ q/(4*B)*a'*b' :=
    mul_le_mul (mul_le_mul_of_nonneg_left ha' hcoeff) hb' hb₀
      (mul_nonneg hcoeff (ha₀.trans ha'))
  have hA := abs_bilinear_discrepancy_le D D hD hD base correction X A hB hq
  have hB' := abs_bilinear_discrepancy_le D D hD hD correction base X A hB hq
  have hC := abs_bilinear_discrepancy_le D D hD hD correction correction X A hB hq
  change |Q (fun d => base d+correction d) (fun e => base e+correction e) - Q base base| ≤ _
  rw [he]
  calc
    _ ≤ |Q base correction| + |Q correction base| + |Q correction correction| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ q/(4*B)*absoluteMoment D base*absoluteMoment D correction +
        q/(4*B)*absoluteMoment D correction*absoluteMoment D base +
        q/(4*B)*absoluteMoment D correction*absoluteMoment D correction :=
      add_le_add (add_le_add hA hB') hC
    _ ≤ q/(4*B)*(R^2*M)*(R^2*B₀) + q/(4*B)*(R^2*B₀)*(R^2*M) +
        q/(4*B)*(R^2*B₀)*(R^2*B₀) :=
      add_le_add (add_le_add (hPrice ha hb hM h₀) (hPrice hb ha h₀ hM))
        (hPrice hb hb h₀ h₀)
    _ = _ := by ring

/-- The moment of a positive mixture is bounded by the weighted sum of the
individual moments, with independent radii and Gram sums. -/
theorem mixture_absoluteMoment_le {ι : Type*} (I : Finset ι) (S : Finset ℕ)
    (D : ι → Finset ℕ) (α R : ι → ℝ)
    (hsub : ∀ i ∈ I, D i ⊆ S) (hα : ∀ i ∈ I, 0 ≤ α i)
    (h1 : ∀ i ∈ I, 1 ∈ D i)
    (hclosed : ∀ i ∈ I, ∀ k ∈ D i, ∀ d, d ∣ k → d ∈ D i)
    (hR : ∀ i ∈ I, 0 < R i) (hD : ∀ i ∈ I, ∀ k ∈ D i, (k : ℝ) < R i ∧ Squarefree k) :
    absoluteMoment S (fun d => ∑ i ∈ I, α i * (if d ∈ D i then weight (D i) d else 0)) ≤
      ∑ i ∈ I, α i * ((R i)^2 * mixedMomentCap (R i) / gram (D i)) := by
  unfold absoluteMoment
  calc
    _ ≤ ∑ d ∈ S, ∑ i ∈ I, (d : ℝ) * |α i * (if d ∈ D i then weight (D i) d else 0)| := by
      refine sum_le_sum fun d _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg d)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      have he : S.filter (· ∈ D i) = D i := by
        ext d
        simp only [mem_filter]
        exact ⟨And.right, fun hd => ⟨hsub i hi hd, hd⟩⟩
      calc
        _ = α i * (∑ d ∈ D i, (d : ℝ) * |weight (D i) d|) := by
          simp only [abs_mul, abs_of_nonneg (hα i hi)]
          calc
            _ = ∑ d ∈ S.filter (· ∈ D i), α i * ((d : ℝ) * |weight (D i) d|) := by
              rw [sum_filter]
              refine sum_congr rfl fun d _ => ?_
              by_cases hd : d ∈ D i
              · simp only [ite_eq_left hd]
                ring
              · simp [hd]
            _ = _ := by rw [he, mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (absoluteMoment_le (D i) (h1 i hi) (hclosed i hi) (hR i hi) (hD i hi)) (hα i hi)

/-- Specialize the correction charge to the optimal polynomial. The ambient
support may include the extra divisors introduced by the correction. -/
theorem correction_discrepancy_le_optimum (D S : Finset ℕ) (hDS : D ⊆ S)
    (hS : ∀ d ∈ S, 0 < d) (h1 : 1 ∈ D)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (correction : ℕ → ℝ) (X A : ℝ) {B q T B₀ : ℝ}
    (hB : 0 < B) (hq : 0 < q) (hT : 0 < T)
    (hD : ∀ k ∈ D, (k : ℝ) < T ∧ Squarefree k)
    (h₀ : absoluteMoment S correction ≤ T^2 * B₀) :
    |(∑ d ∈ S, ∑ e ∈ S, (weight D d + correction d) *
          (weight D e + correction e) * discrepancy X A B q (d.lcm e)) -
      (∑ d ∈ S, ∑ e ∈ S, weight D d * weight D e * discrepancy X A B q (d.lcm e))| ≤
      q*T^4/(4*B) * (B₀ * (2*mixedMomentCap T/gram D+B₀)) := by
  have hm : absoluteMoment S (weight D) = ∑ d ∈ D, (d : ℝ) * |weight D d| := by
    unfold absoluteMoment
    symm
    apply sum_subset hDS
    intro d _ hd
    rw [weight_eq_zero D hclosed hd, abs_zero, mul_zero]
  have hb := absoluteMoment_le D h1 hclosed hT hD
  rw [mul_div_assoc, ← hm] at hb
  simpa only [mul_div_assoc'] using
    correction_discrepancy_le S hS (weight D) correction X A hB hq hb h₀

end
end Legendre.P2.Moment
