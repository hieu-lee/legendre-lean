import Legendre.EulerFee
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Inverting the precision weight

Removing a prime with Euler ratio ρ ≥ 1 moves the precision σ to the point σ'
with w(σ') = ρ·w(σ). Below the cap this is σ' = ρσ. In general σ' ≤ ρσ, and
the precision rises by at most (1922)·(ρ−1), since every slope of w is at least
w/1922.
-/

namespace Legendre.EulerSieve

theorem wq_slope (k : ℕ) : (scaleW : ℚ) ≤ wq (k+1) - wq k ∧
    wq (k+1) ≤ (capM + 2) * (wq (k+1) - wq k) ∧ wq k ≤ k * (wq (k+1) - wq k) := by
  have hT : topN = 2880 := rfl
  have hM : capM = 1920 := rfl
  have hW : (0:ℚ) < scaleW := by exact_mod_cast scaleW_pos
  by_cases hk : k < capM
  · rw [wq_nat (by omega), wq_nat (by omega), wnat_low _ (by omega), wnat_low _ (by omega)]
    push_cast
    refine ⟨by linarith, ?_, by nlinarith⟩
    have : ((k:ℚ) + 1) ≤ capM + 2 := by
      have : (k:ℚ) < capM := by exact_mod_cast hk
      linarith
    nlinarith
  -- beyond the cap the weight grows by at least 1921/1920 per unit
  have hgrow : wq k * (capM + 1) ≤ wq (k+1) * capM := by
    by_cases ht : k < topN
    · rw [wq_nat (by omega), wq_nat (by omega)]
      exact_mod_cast wnat_grow (by omega)
    · rw [wq_tail (by omega), wq_tail (by omega), show k + 1 - topN = (k - topN) + 1 by omega,
        pow_succ]
      unfold rr
      have : (0:ℚ) < capM := by rw [hM]; norm_num
      field_simp
      rfl
  have hlow : (capM : ℚ) * scaleW ≤ wq k := by
    by_cases ht : k ≤ topN
    · rw [wq_nat ht]
      exact_mod_cast le_trans (Nat.mul_le_mul_right _ (by omega)) (wnat_ge k)
    · rw [wq_tail (by omega)]
      have h1 : ((capM : ℚ) * scaleW) ≤ wnat topN := by
        exact_mod_cast le_trans (Nat.mul_le_mul_right _ (by omega)) (wnat_ge topN)
      exact le_trans h1 (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ rr_ge))
  have hk' : (capM:ℚ) ≤ k := by exact_mod_cast (show capM ≤ k by omega)
  have hΔ : wq k ≤ capM * (wq (k+1) - wq k) := by linarith
  have hM0 : (0:ℚ) < capM := by rw [hM]; norm_num
  have hd : 0 ≤ wq (k+1) - wq k := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right hk' hd]

theorem wQ_zero : wQ 0 = 0 := by
  have := lin_nat wq 0
  simpa [wQ, wq, wnat_zero] using this

theorem wq_unbounded (k : ℕ) : (k:ℚ) * scaleW ≤ wq k := by
  induction k with
  | zero => simp [wq, wnat_zero]
  | succ k ih => push_cast; linarith [(wq_slope k).1]

/-- Slopes of the interpolated weight. -/
theorem wQ_lip {x y : ℚ} (hx : 0 ≤ x) (h : x ≤ y) :
    scaleW * (y - x) ≤ wQ y - wQ x ∧ (y - x) * wQ x ≤ (capM + 2) * (wQ y - wQ x) ∧
      wQ x * y ≤ wQ y * x := by
  refine cell_induction (P := fun a b => scaleW * (b - a) ≤ wQ b - wQ a ∧
      (b - a) * wQ a ≤ (capM + 2) * (wQ b - wQ a) ∧ wQ a * b ≤ wQ b * a) 0
    ?_ ?_ x y (by simpa using hx) h
  · intro a b c ha hab hbc ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
    have ha0 : (0:ℚ) ≤ a := by simpa using ha
    have hwa : 0 ≤ wQ a := by
      rcases ha0.lt_or_eq with ha' | ha'
      · exact (wQ_pos ha').le
      · rw [← ha', wQ_zero]
    have hwab := wQ_mono ha0 hab
    have hb : (0:ℚ) ≤ b := le_trans ha0 hab
    refine ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left hwab (sub_nonneg.2 hbc)], ?_⟩
    rcases hb.lt_or_eq with hb' | hb'
    · have e1 := mul_le_mul_of_nonneg_right h3 (le_trans hb hbc)
      have e2 := mul_le_mul_of_nonneg_left g3 ha0
      have : wQ a * c * b ≤ wQ c * a * b := by nlinarith
      exact le_of_mul_le_mul_right this hb'
    · have ha00 : a = 0 := by linarith
      subst ha00
      rw [wQ_zero]; simp
  · intro k _ t1 t2 h1 h12 h2
    simp only [wQ, lin_cell _ k h1 (h12.trans h2), lin_cell _ k (h1.trans h12) h2]
    obtain ⟨s1, s2, s3⟩ := wq_slope k
    have hw0 := wq_nonneg k
    have hle : (1-t1) * wq k + t1 * wq (k+1) ≤ wq (k+1) := by nlinarith
    refine ⟨by nlinarith, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left (hle.trans s2) (sub_nonneg.2 h12)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left s3 (sub_nonneg.2 h12)]

/-- The precision after removing a prime with Euler ratio ρ. -/
theorem exists_step {σ ρ : ℚ} (hσ : 0 < σ) (hρ : 1 ≤ ρ) :
    ∃ σ', σ ≤ σ' ∧ wQ σ' = ρ * wQ σ ∧ σ' ≤ ρ * σ ∧ σ' - σ ≤ (capM + 2) * (ρ - 1) := by
  have hW : (0:ℚ) < scaleW := by exact_mod_cast scaleW_pos
  set y := ρ * wQ σ with hy
  have hwσ := wQ_pos hσ
  have hex : ∃ k : ℕ, y < wq (k+1) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (y / scaleW)
    refine ⟨k, lt_of_lt_of_le ?_ (wq_unbounded (k+1))⟩
    rw [div_lt_iff₀ hW] at hk
    push_cast
    nlinarith
  classical
  let K := Nat.find hex
  have hK : y < wq (K+1) := Nat.find_spec hex
  have hK' : wq K ≤ y := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h]; simp only [wq, wnat_zero]; norm_num; positivity
    · have := Nat.find_min hex (show K - 1 < K by omega)
      rw [show K - 1 + 1 = K by omega] at this
      exact le_of_not_gt this
  obtain ⟨s1, _, _⟩ := wq_slope K
  set t := (y - wq K) / (wq (K+1) - wq K) with ht
  have hd : 0 < wq (K+1) - wq K := lt_of_lt_of_le hW s1
  have t0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have t1 : t ≤ 1 := by rw [ht, div_le_one hd]; linarith
  have hval : wQ (K + t) = y := by
    rw [wQ, lin_cell _ K t0 t1, ht]
    field_simp
    ring
  -- the weight is strictly increasing, so σ' is pinned down by its weight
  have strict : ∀ a b : ℚ, 0 ≤ a → wQ a ≤ wQ b → 0 ≤ b → a ≤ b := by
    intro a b ha hab hb
    by_contra hc
    push Not at hc
    have := (wQ_lip hb hc.le).1
    nlinarith
  refine ⟨K + t, ?_, by rw [hval], ?_, ?_⟩
  · exact strict σ (K + t) hσ.le (by rw [hval, hy]; nlinarith) (by positivity)
  · have h3 := (wQ_lip hσ.le (le_mul_of_one_le_left hσ.le hρ)).2.2
    have hge : y ≤ wQ (ρ * σ) := by
      rw [hy]
      have := h3
      nlinarith
    exact strict _ _ (by positivity) (by rw [hval]; exact hge) (by positivity)
  · have hσ' : σ ≤ K + t := strict σ (K + t) hσ.le (by rw [hval, hy]; nlinarith) (by positivity)
    have h2 := (wQ_lip hσ.le hσ').2.1
    rw [hval, hy] at h2
    have : (K + t - σ) * wQ σ ≤ (capM + 2) * (ρ - 1) * wQ σ := by nlinarith
    exact le_of_mul_le_mul_right this hwσ

end Legendre.EulerSieve
