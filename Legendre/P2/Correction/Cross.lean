import Legendre.P2.Correction.Shift

/-!
# Exact mixed term of two prime corrections

After grouping the divisor-sum coordinates by the two marked primes, the
coordinates that have a marked-prime extension cancel. The surviving cofactor
belongs to both auxiliary supports and has neither extension.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Legendre.P2.Correction
noncomputable section

open Selberg

private def withPrime (D : Finset ℕ) (p : ℕ) : Finset ℕ := D ∪ D.image (p * ·)

private theorem sum_withPrime (D : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hD : ∀ d ∈ D, ¬ p ∣ d) (f : ℕ → ℝ) :
    ∑ d ∈ withPrime D p, f d = (∑ d ∈ D, f d) + ∑ d ∈ D, f (p * d) := by
  have h : Disjoint D (D.image (p * ·)) := by
    rw [disjoint_left]
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := mem_image.mp hd'
    exact hD _ hd (dvd_mul_right p e)
  rw [withPrime, sum_union h, sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e)]

private theorem mem_withPrime {D : Finset ℕ} {p k : ℕ}
    (h : (if p ∣ k then k / p else k) ∈ D) : k ∈ withPrime D p := by
  by_cases hk : p ∣ k
  · rw [ite_eq_left hk] at h
    exact mem_union_right _ (mem_image.mpr ⟨_, h, Nat.mul_div_cancel' hk⟩)
  · rw [ite_eq_right hk] at h
    exact mem_union_left _ h

private theorem transform_weight_all (A : Finset ℕ)
    (hA : ∀ k ∈ A, ∀ d, d ∣ k → d ∈ A) (hsq : ∀ k ∈ A, Squarefree k) (d : ℕ) :
    transform A (weight A) d = if d ∈ A then dual A d else 0 := by
  by_cases hd : d ∈ A
  · simpa [transform, hd] using weight_transform A hA hsq hd
  · rw [ite_eq_right hd, transform, filter_false_of_mem (fun k hk h => hd (hA k hk d h)), sum_empty]

private theorem cancel_coordinate {A : Finset ℕ} {r k : ℕ} (hr : r.Prime) (hrk : ¬ r ∣ k)
    (hA : ∀ a ∈ A, ∀ d, d ∣ a → d ∈ A) (hsq : ∀ a ∈ A, Squarefree a) :
    transform A (weight A) k + ((r : ℝ) - 1) * transform A (weight A) (r * k) =
      if k ∈ A ∧ r * k ∉ A then dual A k else 0 := by
  rw [transform_weight_all A hA hsq, transform_weight_all A hA hsq]
  by_cases hk : r * k ∈ A
  · have hkA := hA _ hk _ (dvd_mul_left k r)
    have hc : Nat.Coprime r k := hr.coprime_iff_not_dvd.mpr hrk
    have hm : (μ (r * k) : ℝ) = -(μ k : ℝ) := by
      rw [isMultiplicative_moebius.map_mul_of_coprime hc, moebius_apply_prime hr]
      push_cast
      ring
    have ht : ((r * k).totient : ℝ) = ((r : ℝ) - 1) * (k.totient : ℝ) := by
      rw [Nat.totient_mul hc, Nat.totient_prime hr, Nat.cast_mul, Nat.cast_sub hr.one_le, Nat.cast_one]
    have hr1 : (r : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr.ne_one)
    simp only [hkA, hk, true_and, not_true_eq_false, ite_true, ite_false, dual, hm, ht]
    rw [show gram A * (((r : ℝ) - 1) * k.totient) =
      ((r : ℝ) - 1) * (gram A * k.totient) by ring]
    rw [← mul_div_assoc, mul_div_mul_left _ _ hr1]
    ring
  · by_cases hkA : k ∈ A <;> simp [hk, hkA]

/-- Mixed correction term for arbitrary divisor-closed auxiliary supports. -/
theorem pairing_shift_cross {A B K : Finset ℕ} {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hAp : ∀ d ∈ A, ¬ p ∣ d)
    (hK : ∀ d ∈ K, ¬ p ∣ d ∧ ¬ r ∣ d)
    (hAB : ∀ d ∈ A, ∀ e ∈ B, ∀ k, k ∣ (p * d).gcd (r * e) →
      ¬ p ∣ k → ¬ r ∣ k → k ∈ K)
    (h1A : 1 ∈ A) (h1B : 1 ∈ B)
    (hA : ∀ k ∈ A, ∀ d, d ∣ k → d ∈ A) (hB : ∀ k ∈ B, ∀ d, d ∣ k → d ∈ B)
    (hsA : ∀ k ∈ A, Squarefree k) (hsB : ∀ k ∈ B, Squarefree k) :
    pairing (A.image (p * ·)) (B.image (r * ·)) (shift p (weight A)) (shift r (weight B)) =
      (∑ k ∈ K with (k ∈ A ∧ k ∈ B) ∧ (r * k ∉ A ∧ p * k ∉ B), 1 / (k.totient : ℝ)) /
        ((p : ℝ) * (r : ℝ) * gram A * gram B) := by
  have pnr : ¬ p ∣ r := fun h => hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
  have rnp : ¬ r ∣ p := fun h => hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
  have hsqmul {q n : ℕ} (hq : q.Prime) (hn : Squarefree n) (h : ¬ q ∣ n) :
      Squarefree (q * n) :=
    (Nat.squarefree_mul (hq.coprime_iff_not_dvd.mpr h)).2 ⟨hq.squarefree, hn⟩
  have hpos {D : Finset ℕ} {q : ℕ} (hq : q.Prime) (hs : ∀ k ∈ D, Squarefree k) :
      ∀ k ∈ D.image (q * ·), k ≠ 0 := by
    intro k hk
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hk
    exact mul_ne_zero hq.ne_zero (hs d hd).ne_zero
  let U := withPrime (withPrime K p) r
  have hU (a : ℕ) (ha : a ∈ A.image (p * ·)) (b : ℕ) (hb : b ∈ B.image (r * ·))
      (k : ℕ) (hk : k ∣ a.gcd b) : k ∈ U := by
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    let j := if r ∣ k then k / r else k
    have hjd : j ∣ k := by
      by_cases h : r ∣ k <;> simp [j, h, Nat.div_dvd_of_dvd]
    have hjr : ¬ r ∣ j := by
      have hs := (hsqmul hp (hsA d hd) (hAp d hd)).squarefree_of_dvd
        (hk.trans (Nat.gcd_dvd_left _ _))
      by_cases h : r ∣ k
      · intro hj
        have hs' : Squarefree (r * (k / r)) := by simpa [Nat.mul_div_cancel' h] using hs
        exact hr.ne_one ((Nat.coprime_of_squarefree_mul hs').eq_one_of_dvd
          (by simpa [j, h] using hj))
      · simp [j, h]
    apply mem_withPrime
    change j ∈ withPrime K p
    apply mem_withPrime
    by_cases h : p ∣ j
    · rw [ite_eq_left h]
      have hdv := Nat.div_dvd_of_dvd h
      have hs := (hsqmul hp (hsA d hd) (hAp d hd)).squarefree_of_dvd
        (hjd.trans (hk.trans (Nat.gcd_dvd_left _ _)))
      have hs' : Squarefree (p * (j / p)) := by simpa [Nat.mul_div_cancel' h] using hs
      exact hAB d hd e he _ (hdv.trans (hjd.trans hk))
        (fun hpj => hp.ne_one ((Nat.coprime_of_squarefree_mul hs').eq_one_of_dvd hpj))
        (fun hrj => hjr (hrj.trans hdv))
    · rw [ite_eq_right h]
      exact hAB d hd e he j (hjd.trans hk) h hjr
  have hrK (x : ℕ) (hx : x ∈ withPrime K p) : ¬ r ∣ x := by
    rcases mem_union.mp hx with hx | hx
    · exact (hK _ hx).2
    · obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      exact fun h => (hr.dvd_mul.mp h).elim rnp (hK _ hd).2
  rw [pairing_diagonal _ _ U (hpos hp hsA) (hpos hr hsB) hU]
  simp only [U, sum_withPrime (withPrime K p) hr hrK, sum_withPrime K hp (fun d hd => (hK d hd).1)]
  simp_rw [transform_shift A hp, transform_shift B hr]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, sum_div, sum_filter]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hdp, hdr⟩ := hK d hd
  have hpd : ¬ r ∣ p * d := fun h => (hr.dvd_mul.mp h).elim rnp hdr
  have hrd : ¬ p ∣ r * d := fun h => (hp.dvd_mul.mp h).elim pnr hdp
  have hpr' : r * (p * d) = p * (r * d) := by ac_rfl
  have hqp : r ∣ r * (p * d) := dvd_mul_right _ _
  have hpq : p ∣ r * (p * d) := by rw [hpr']; exact dvd_mul_right _ _
  have hdpφ : ((p * d).totient : ℝ) = ((p : ℝ) - 1) * d.totient := by
    rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hdp), Nat.totient_prime hp,
      Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hdrφ : ((r * d).totient : ℝ) = ((r : ℝ) - 1) * d.totient := by
    rw [Nat.totient_mul (hr.coprime_iff_not_dvd.mpr hdr), Nat.totient_prime hr,
      Nat.cast_mul, Nat.cast_sub hr.one_le, Nat.cast_one]
  have hdprφ : ((r * (p * d)).totient : ℝ) = ((r : ℝ) - 1) * (((p : ℝ) - 1) * d.totient) := by
    rw [Nat.totient_mul (hr.coprime_iff_not_dvd.mpr hpd), Nat.totient_prime hr,
      Nat.cast_mul, Nat.cast_sub hr.one_le, Nat.cast_one, hdpφ]
  have hprd : r * (p * d) / p = r * d := by rw [hpr', Nat.mul_div_cancel_left _ hp.pos]
  have e :
      (d.totient : ℝ) / ((p : ℝ) * r) *
        (transform A (weight A) d + ((r : ℝ) - 1) * transform A (weight A) (r * d)) *
        (transform B (weight B) d + ((p : ℝ) - 1) * transform B (weight B) (p * d)) =
          (if (d ∈ A ∧ d ∈ B) ∧ (r * d ∉ A ∧ p * d ∉ B) then 1 / (d.totient : ℝ) else 0) /
            ((p : ℝ) * (r : ℝ) * gram A * gram B) := by
    rw [cancel_coordinate hr hdr hA hsA, cancel_coordinate hp hdp hB hsB]
    have he : ((d ∈ A ∧ d ∈ B) ∧ (r * d ∉ A ∧ p * d ∉ B)) ↔
        (d ∈ A ∧ r * d ∉ A) ∧ (d ∈ B ∧ p * d ∉ B) := by tauto
    simp only [he]
    by_cases hda : d ∈ A ∧ r * d ∉ A <;> by_cases hdb : d ∈ B ∧ p * d ∉ B
    · have hφ : (d.totient : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hsA d hda.1).ne_zero)).ne'
      have hμ : (μ d : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree (hsA d hda.1)
      have hGa := (gram_pos A h1A).ne'
      have hGb := (gram_pos B h1B).ne'
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne_zero
      rw [ite_eq_left hda, ite_eq_left hdb, ite_eq_left ⟨hda, hdb⟩]
      simp only [dual]
      field_simp
      linear_combination hμ
    · simp [hda, hdb]
    · simp [hda, hdb]
    · simp [hda, hdb]
  rw [ite_div, zero_div] at e
  rw [← e]
  simp only [hdp, hdr, hpd, hrd, hqp, hpq, dvd_mul_right, ite_true, ite_false,
    Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hr.pos, hprd, hdpφ, hdrφ, hdprφ]
  ring

/-- The mixed shell has an inclusive lower edge and a strict upper edge. The two
auxiliary radii may be unequal. Shift containment is the only requirement on
the ambient support beyond divisor closure and squarefreeness. -/
theorem pairing_shift_shell (S : Finset ℕ) {ρ σ : ℝ} {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hρ : 1 < ρ) (hσ : 1 < σ)
    (h1 : 1 ∈ S) (hS : ∀ k ∈ S, ∀ d, d ∣ k → d ∈ S) (hsq : ∀ k ∈ S, Squarefree k)
    (hpS : (auxiliary S ρ p).image (p * ·) ⊆ S)
    (hrS : (auxiliary S σ r).image (r * ·) ⊆ S) :
    (let A := auxiliary S ρ p
     let B := auxiliary S σ r
     pairing (A.image (p * ·)) (B.image (r * ·)) (shift p (weight A)) (shift r (weight B))) =
      (∑ k ∈ S with
        max (ρ / r) (σ / p) ≤ ((k : ℕ) : ℝ) ∧ (k : ℝ) < min ρ σ ∧ k.Coprime (p * r),
        1 / (k.totient : ℝ)) /
        ((p : ℝ) * (r : ℝ) * gram (auxiliary S ρ p) * gram (auxiliary S σ r)) := by
  let A := auxiliary S ρ p
  let B := auxiliary S σ r
  let K := S.filter fun d => ¬ p ∣ d ∧ ¬ r ∣ d
  have h₀ (k : ℕ) (hk : k ∈ S) := (hsq k hk).ne_zero
  have hAB (d : ℕ) (hd : d ∈ A) (e : ℕ) (_ : e ∈ B) (k : ℕ)
      (hk : k ∣ (p * d).gcd (r * e)) (hkp : ¬ p ∣ k) (hkr : ¬ r ∣ k) : k ∈ K := by
    exact mem_filter.mpr ⟨hS _ (hpS (mem_image.mpr ⟨d, hd, rfl⟩)) _
      (hk.trans (Nat.gcd_dvd_left _ _)), hkp, hkr⟩
  change pairing (A.image (p * ·)) (B.image (r * ·)) (shift p (weight A)) (shift r (weight B)) = _
  rw [pairing_shift_cross hp hr hpr (fun d hd => (mem_filter.mp hd).2.2)
    (fun d hd => (mem_filter.mp hd).2) hAB (auxiliary_one h1 hρ hp) (auxiliary_one h1 hσ hr)
    (auxiliary_closed hS h₀) (auxiliary_closed hS h₀)
    (fun d hd => hsq d (mem_filter.mp hd).1) (fun d hd => hsq d (mem_filter.mp hd).1)]
  have pnr : ¬ p ∣ r := fun h => hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
  have rnp : ¬ r ∣ p := fun h => hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  suffices hf : (K.filter fun d => (d ∈ A ∧ d ∈ B) ∧ (r * d ∉ A ∧ p * d ∉ B)) =
      (S.filter fun d : ℕ => max (ρ / r) (σ / p) ≤ (d : ℝ) ∧ (d : ℝ) < min ρ σ ∧
        d.Coprime (p * r)) by rw [hf]
  ext d
  simp only [mem_filter, K, max_le_iff, lt_min_iff, Nat.coprime_mul_iff_right,
    @Nat.coprime_comm d p, @Nat.coprime_comm d r, hp.coprime_iff_not_dvd, hr.coprime_iff_not_dvd]
  constructor
  · rintro ⟨⟨hDS, hdp, hdr⟩, ⟨hdA, hdB⟩, hrA, hpB⟩
    have hrS' := hrS (mem_image.mpr ⟨d, hdB, rfl⟩)
    have hpS' := hpS (mem_image.mpr ⟨d, hdA, rfl⟩)
    have hnpr : ¬ p ∣ r * d := fun h => (hp.dvd_mul.mp h).elim pnr hdp
    have hnrp : ¬ r ∣ p * d := fun h => (hr.dvd_mul.mp h).elim rnp hdr
    have hrl : ρ ≤ (r * d : ℕ) := le_of_not_gt fun h => hrA (mem_filter.mpr ⟨hrS', h, hnpr⟩)
    have hpl : σ ≤ (p * d : ℕ) := le_of_not_gt fun h => hpB (mem_filter.mpr ⟨hpS', h, hnrp⟩)
    push_cast at hrl hpl
    exact ⟨hDS, ⟨(div_le_iff₀ hr0).2 (by simpa [mul_comm] using hrl),
      (div_le_iff₀ hp0).2 (by simpa [mul_comm] using hpl)⟩,
      ⟨(mem_filter.mp hdA).2.1, (mem_filter.mp hdB).2.1⟩, hdp, hdr⟩
  · rintro ⟨hdS, ⟨hρd, hσd⟩, ⟨hdρ, hdσ⟩, hdp, hdr⟩
    refine ⟨⟨hdS, hdp, hdr⟩, ⟨mem_filter.mpr ⟨hdS, hdρ, hdp⟩, mem_filter.mpr ⟨hdS, hdσ, hdr⟩⟩, ?_, ?_⟩
    · intro hd
      have hl : ((r * d : ℕ) : ℝ) < ρ := (mem_filter.mp hd).2.1
      have hle := (div_le_iff₀ hr0).mp hρd
      push_cast at hl
      linarith only [hl, hle, mul_comm (r : ℝ) d]
    · intro hd
      have hl : ((p * d : ℕ) : ℝ) < σ := (mem_filter.mp hd).2.1
      have hle := (div_le_iff₀ hp0).mp hσd
      push_cast at hl
      linarith only [hl, hle, mul_comm (p : ℝ) d]

/-- Exact shell for the common shifted radius Y and two ordered distinct marks. -/
theorem pairing_shift_common (S : Finset ℕ) {Y : ℝ} {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpr : p < r) (hY : (r : ℝ) < Y)
    (h1 : 1 ∈ S) (hS : ∀ k ∈ S, ∀ d, d ∣ k → d ∈ S) (hsq : ∀ k ∈ S, Squarefree k)
    (hpS : (auxiliary S (Y / p) p).image (p * ·) ⊆ S)
    (hrS : (auxiliary S (Y / r) r).image (r * ·) ⊆ S) :
    (let A := auxiliary S (Y / p) p
     let B := auxiliary S (Y / r) r
     pairing (A.image (p * ·)) (B.image (r * ·)) (shift p (weight A)) (shift r (weight B))) =
      (∑ k ∈ S with
        Y / ((p : ℝ) * r) ≤ ((k : ℕ) : ℝ) ∧ (k : ℝ) < Y / r ∧ k.Coprime (p * r),
        1 / (k.totient : ℝ)) /
        ((p : ℝ) * (r : ℝ) * gram (auxiliary S (Y / p) p) * gram (auxiliary S (Y / r) r)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hpr' : (p : ℝ) < r := by exact_mod_cast hpr
  have hpY : 1 < Y / (p : ℝ) := (lt_div_iff₀ hp0).2 (by simpa using hpr'.trans hY)
  have hrY : 1 < Y / (r : ℝ) := (lt_div_iff₀ hr0).2 (by simpa using hY)
  have hmin : min (Y / (p : ℝ)) (Y / (r : ℝ)) = Y / r :=
    min_eq_right (div_le_div_of_nonneg_left (hr0.le.trans hY.le) hp0 hpr'.le)
  rw [pairing_shift_shell S hp hr hpr.ne hpY hrY h1 hS hsq hpS hrS, hmin]
  simp only [div_div, mul_comm (r : ℝ) p, max_self]

end
end Legendre.P2.Correction
