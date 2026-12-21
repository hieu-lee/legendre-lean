import Legendre.P2.Smooth.RayWindow

namespace Legendre.P2.Smooth.Ray

open Classical Finset Greaves
noncomputable section

variable {R : Ray}

private theorem average_factor_exchange (R : Ray) (n : ℕ) (z Z : ℝ) (f : ℕ → ℕ → ℝ) :
    R.average n (fun m => ∑ p ∈ factorsBetween m z Z, f p (m/p)) =
      ∑ p ∈ primesIn z Z, R.quotient n p (f p) := by
  unfold quotient average
  simp_rw [mul_sum,mul_ite,mul_zero,← sum_filter]
  apply sum_comm'
  intro m p
  simp only [factorsBetween,mem_filter,mem_primesIn]
  constructor
  · rintro ⟨hm,hp,hz,hZ⟩
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨⟨hm,hpd⟩,hpp,hz,hZ⟩
  · rintro ⟨⟨hm,hd⟩,hpp,hz,hZ⟩
    have hm₀ := ((Nat.zero_le _).trans_lt (Finset.mem_Ioo.mp hm).1).ne'
    exact ⟨hm, Nat.mem_primeFactors.mpr ⟨hpp,hd,hm₀⟩,hz,hZ⟩

theorem marks_eq_quotient_sum (R : Ray) (n : ℕ) :
    R.marks n = ∑ p ∈ primesIn (R.z n) (R.Z n),
      R.linearWeight n p * (R.quotient n p (fun m => I m (R.Z n))/R.unit n) := by
  unfold marks
  rw [average_factor_exchange R n (R.z n) (R.Z n) (fun p k => R.linearWeight n p*I k (R.Z n)),
    Finset.sum_div]
  apply sum_congr rfl
  intro p _
  have he : R.quotient n p (fun m => R.linearWeight n p*I m (R.Z n)) =
      R.linearWeight n p * R.quotient n p (fun m => I m (R.Z n)) := by
    unfold quotient average
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    by_cases h : p ∣ m <;> simp [h,mul_left_comm]
  rw [he,mul_div_assoc]

/-- The left rate in a clipped-linear cell needs only the bottom
coordinate. The Tree grant is already normalized by the prime label. -/
theorem markCell_floor {R : Ray} (C : R.Certificate) {n p : ℕ} (hn : R.InSlab n)
    {l v g : ℝ} (hp : p ∈ primesIn (R.cut n l) (R.cut n v))
    (hV : (R.V : ℝ) ≤ l) (hU : l ≤ (R.U : ℝ)) (hg : 0 ≤ g)
    (hGrant : g/(p : ℝ) ≤ R.quotient n p (fun m => I m (R.Z n))/R.unit n) :
    (l-(R.V : ℝ))*g/(p : ℝ) ≤
      R.linearWeight n p*(R.quotient n p (fun m => I m (R.Z n))/R.unit n) := by
  obtain ⟨hPrime,hLeft,_⟩ := mem_primesIn.mp hp
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr hPrime.pos
  have hx : l ≤ R.logCoordinate n p := by
    unfold logCoordinate
    rw [le_div_iff₀ (ell_pos C hn),mul_comm]
    exact (Real.le_log_iff_exp_le hp₀).mpr hLeft
  have hW : (R.W : ℝ) = (R.U : ℝ)-(R.V : ℝ) := by simp [W]
  have hw : l-(R.V : ℝ) ≤ R.linearWeight n p := le_min
    (by rw [hW]; exact sub_le_sub_right hU _)
    (sub_le_sub_right hx _)
  have h₀ := sub_nonneg.mpr hV
  rw [mul_div_assoc]
  exact mul_le_mul hw hGrant (div_nonneg hg hp₀.le) (h₀.trans hw)

/-- Discrete summation by parts with the incoming rate initially zero.
Every jump is paid once, and the final endpoint is charged separately. -/
theorem markAbel_errors (rate E err : ℕ → ℝ)
    (hErr : ∀ i, |E i| ≤ err i) (N : ℕ) :
    let prior := fun i => if i = 0 then 0 else rate (i-1)
    (∑ i ∈ range N, rate i*(E (i+1)-E i)) ≥
      -(∑ i ∈ range N, |rate i-prior i| * err i)-|prior N| * err N := by
  let a (i : ℕ) := if i = 0 then (0 : ℝ) else rate (i-1)
  have ha (i : ℕ) : a (i+1) = rate i := by simp [a]
  have hExact :
      (∑ i ∈ range N, rate i*(E (i+1)-E i)) =
        a N*E N-∑ i ∈ range N, (rate i-a i)*E i := by
    induction N with
    | zero => simp [a]
    | succ N ih =>
        rw [sum_range_succ,sum_range_succ,ih,ha]
        ring
  change -(∑ i ∈ range N, |rate i-a i| * err i)-|a N| * err N ≤ _
  rw [hExact]
  have h₁ : (∑ i ∈ range N, (rate i-a i)*E i) ≤ ∑ i ∈ range N, |rate i-a i| * err i :=
    sum_le_sum fun i _ => (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hErr i) (abs_nonneg _))
  have h₂ : -(|a N| * err N) ≤ a N*E N := by
    have h := mul_le_mul_of_nonneg_left (hErr N) (abs_nonneg (a N))
    rw [← abs_mul] at h
    exact (neg_le_neg h).trans (neg_abs_le _)
  linarith only [h₁,h₂]

end
end Legendre.P2.Smooth.Ray
