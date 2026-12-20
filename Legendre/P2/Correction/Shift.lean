import Legendre.P2.Correction.Nested

/-!
# A correction at one prime

Multiplication by the prime-divisibility bit multiplies every divisor label
by that prime. Its support fits inside each base support used in the mixture.
-/

open Finset

namespace Legendre.P2.Correction
noncomputable section

open Selberg

/-- The auxiliary support at radius ρ excludes multiples of p. -/
def auxiliary (S : Finset ℕ) (ρ : ℝ) (p : ℕ) : Finset ℕ :=
  S.filter fun d => (d : ℝ) < ρ ∧ ¬ p ∣ d

theorem auxiliary_one {S : Finset ℕ} {ρ : ℝ} {p : ℕ}
    (h1 : 1 ∈ S) (hρ : 1 < ρ) (hp : p.Prime) : 1 ∈ auxiliary S ρ p := by
  exact mem_filter.mpr ⟨h1, by simpa using hρ, hp.not_dvd_one⟩

theorem auxiliary_closed {S : Finset ℕ} {ρ : ℝ} {p : ℕ}
    (hS : ∀ k ∈ S, ∀ d, d ∣ k → d ∈ S)
    (hpos : ∀ k ∈ S, k ≠ 0) :
    ∀ k ∈ auxiliary S ρ p, ∀ d, d ∣ k → d ∈ auxiliary S ρ p := by
  intro k hk d hd
  obtain ⟨hkS, hkρ, hkp⟩ := mem_filter.mp hk
  have hdk : (d : ℝ) ≤ k := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hpos k hkS)) hd
  exact mem_filter.mpr ⟨hS k hkS d hd, hdk.trans_lt hkρ, fun h => hkp (h.trans hd)⟩

/-- Multiplication of a divisor polynomial by the bit indexed by p. -/
def shift (p : ℕ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  if p ∣ d then f (d / p) else 0

/-- Divisor evaluation of the shifted coefficients is zero when p does not divide m. -/
theorem eval_shift (A : Finset ℕ) {p : ℕ} (hp : p.Prime) (f : ℕ → ℝ) (m : ℕ) :
    (∑ d ∈ A.image (p * ·) with d ∣ m, shift p f d) =
      if p ∣ m then ∑ d ∈ A with d ∣ m / p, f d else 0 := by
  rw [sum_filter, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  simp only [shift, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp.pos]
  by_cases hm : p ∣ m
  · rw [ite_eq_left hm, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    simp [Nat.dvd_div_iff_mul_dvd hm, Nat.mul_comm p d]
  · rw [ite_eq_right hm]
    exact sum_eq_zero fun d _ => ite_eq_right fun h => hm ((dvd_mul_right p d).trans h)

/-- At a prime argument the correction is exactly the corresponding coordinate bit. -/
theorem eval_singleton (A : Finset ℕ) (h1 : 1 ∈ A) (hsq : ∀ d ∈ A, Squarefree d)
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    (∑ d ∈ A.image (p * ·) with d ∣ r, shift p (weight A) d) =
      if p = r then 1 else 0 := by
  simp only [eval_shift A hp, Nat.prime_dvd_prime_iff_eq hp hr]
  by_cases h : p = r
  · subst r
    have hf : A.filter (· ∣ 1) = {1} := by
      ext d
      simp only [mem_filter, Nat.dvd_one, mem_singleton]
      exact ⟨And.right, fun h => ⟨h.symm ▸ h1, h⟩⟩
    rw [Nat.div_self hp.pos, hf, sum_singleton, weight_one A h1 hsq]
  · simp [h]

/-- Every base optimum whose support contains the shifted labels is orthogonal to the
correction. In a chain of nested supports it suffices to check the smallest support. -/
theorem pairing_shift_zero {S A : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hsub : A.image (p * ·) ⊆ S) (h1 : 1 ∈ S)
    (hS : ∀ k ∈ S, ∀ d, d ∣ k → d ∈ S) (hsq : ∀ k ∈ S, Squarefree k) :
    pairing S (A.image (p * ·)) (weight S) (shift p (weight A)) = 0 := by
  rw [pairing_weight_subset hsub h1 hS hsq]
  simp [shift, hp.not_dvd_one]

/-- The diagonal cost from one correction. -/
theorem pairing_shift_self {A : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (h1 : 1 ∈ A) (hA : ∀ k ∈ A, ∀ d, d ∣ k → d ∈ A) (hsq : ∀ k ∈ A, Squarefree k) :
    pairing (A.image (p * ·)) (A.image (p * ·)) (shift p (weight A)) (shift p (weight A)) =
      1 / ((p : ℝ) * gram A) := by
  unfold pairing
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  simp_rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
    shift, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp.pos, Nat.lcm_mul_left, Nat.cast_mul]
  calc
    _ = (∑ d ∈ A, ∑ e ∈ A, weight A d * weight A e / (d.lcm e : ℝ)) / (p : ℝ) := by
      simp_rw [sum_div]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      rw [div_div, mul_comm (p : ℝ)]
    _ = _ := by rw [quadratic_eq A h1 hA hsq, div_div, mul_comm]

/-- Shifted diagonal coordinates. The index drops one occurrence of p if present. -/
theorem transform_shift (A : Finset ℕ) {p : ℕ} (hp : p.Prime) (f : ℕ → ℝ) (k : ℕ) :
    transform (A.image (p * ·)) (shift p f) k =
      transform A f (if p ∣ k then k / p else k) / (p : ℝ) := by
  have hk (d : ℕ) : k ∣ p * d ↔ (if p ∣ k then k / p else k) ∣ d := by
    by_cases h : p ∣ k
    · obtain ⟨e, rfl⟩ := h
      simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp.pos,
        Nat.mul_dvd_mul_iff_left hp.pos]
    · have hc := (hp.coprime_iff_not_dvd.mpr h).symm
      rw [ite_eq_right h]
      exact ⟨hc.dvd_of_dvd_mul_left, fun hd => hd.mul_left p⟩
  rw [transform, sum_filter, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
    transform, sum_div, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  simp only [shift, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp.pos, Nat.cast_mul, hk d]
  rw [div_div, mul_comm (p : ℝ)]

end
end Legendre.P2.Correction
