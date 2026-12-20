-- Adapted from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G19/Bands.lean
-- and Strips.lean at commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- https://github.com/bernkastel299792458/legendre-almost-primes
import Legendre.P2.Fourier.HalfBand

/-! Split the monotone phase increments into half-unit intervals before
cutting out the increments nearest an integer. -/

namespace Legendre.P2.Fourier

open Vaaler (character character_add character_neg character_intCast)
open scoped BigOperators ComplexConjugate
noncomputable section

/-- Every integer between two members also belongs to the set. -/
private abbrev Consecutive (T : Finset ℕ) : Prop :=
  ∀ i ∈ T, ∀ k ∈ T, ∀ n : ℕ, i ≤ n → n ≤ k → n ∈ T

/-- Either side of a single nearest-integer band. -/
private def HalfStripEstimate (s : Finset ℕ) (z : ℕ → ℂ) (t : ℕ → ℝ) : Prop :=
  ∀ (T : Finset ℕ) (j : ℕ) (η : ℝ), 0 < η → T ⊆ s → Consecutive T →
    ((∀ n ∈ T, η ≤ t n - j ∧ t n - j ≤ 1/2) ∨
     (∀ n ∈ T, η ≤ (j : ℝ) - t n ∧ (j : ℝ) - t n ≤ 1/2)) →
      ‖∑ n ∈ T, z n‖ ≤ 1/2 + 1/(Real.pi*η)

private theorem filter_consecutive {T : Finset ℕ} (hc : Consecutive T)
    {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ i ∈ T, ∀ k ∈ T, ∀ n ∈ T, i ≤ n → n ≤ k → P i → P k → P n) :
    Consecutive (T.filter P) := by
  intro i hi k hk n hin hnk
  obtain ⟨hi, hPi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hk, hPk⟩ := Finset.mem_filter.mp hk
  have hn := hc i hi k hk n hin hnk
  exact Finset.mem_filter.mpr ⟨hn, hP i hi k hk n hn hin hnk hPi hPk⟩

private theorem narrow_sum {s T : Finset ℕ} {t : ℕ → ℝ} {z : ℕ → ℂ}
    {lam lo hi : ℝ} (hlam : 0 < lam) (hwidth : lo ≤ hi) (hT : T ⊆ s)
    (hz : ∀ n, ‖z n‖ = 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → lam * ((j : ℝ)-i) ≤ t i - t j)
    (hrange : ∀ n ∈ T, lo ≤ t n ∧ t n ≤ hi) :
    ‖∑ n ∈ T, z n‖ ≤ 1 + (hi-lo)/lam := by
  classical
  have hnonneg := div_nonneg (sub_nonneg.mpr hwidth) hlam.le
  by_cases hne : T.Nonempty
  · let i := T.min' hne
    let j := T.max' hne
    have hiT : i ∈ T := T.min'_mem hne
    have hjT : j ∈ T := T.max'_mem hne
    have hij : i ≤ j := T.min'_le _ hjT
    have hsub : T ⊆ Finset.Icc i j := fun n hn =>
      Finset.mem_Icc.mpr ⟨T.min'_le _ hn, T.le_max' _ hn⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcard' : (T.card : ℝ) ≤ (j : ℝ) + 1 - i := by
      apply le_sub_iff_add_le.mpr
      exact_mod_cast (show T.card + i ≤ j + 1 by omega)
    have hgap : (j : ℝ) - i ≤ (hi-lo)/lam := by
      apply (le_div_iff₀ hlam).mpr
      rcases hij.eq_or_lt with heq | hlt
      · rw [heq, sub_self, zero_mul]
        linarith
      · have h := hsep i (hT hiT) j (hT hjT) hlt
        rw [mul_comm] at h
        linarith [(hrange i hiT).2, (hrange j hjT).1]
    calc
      ‖∑ n ∈ T, z n‖ ≤ ∑ n ∈ T, ‖z n‖ := norm_sum_le _ _
      _ = T.card := by simp [hz]
      _ ≤ _ := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
    linarith

private theorem split_sum (T : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (z : ℕ → ℂ) :
    ‖∑ n ∈ T, z n‖ ≤ ‖∑ n ∈ T.filter P, z n‖ +
      ‖∑ n ∈ T.filter (fun n => ¬ P n), z n‖ := by
  conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not T P z]
  exact norm_add_le _ _

private theorem upper_cut {T : Finset ℕ} {t : ℕ → ℝ} {c : ℝ}
    (hc : Consecutive T)
    (hm : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → t j ≤ t i) :
    Consecutive (T.filter (fun n => c ≤ t n)) ∧
    Consecutive (T.filter (fun n => ¬ c ≤ t n)) := by
  constructor <;> apply filter_consecutive hc <;> intro i hi k hk n hn hin hnk hi' hk'
  · exact le_trans hk' (hm n hn k hk hnk)
  · exact fun h => hi' (le_trans h (hm i hi n hn hin))

private theorem phase_sub_nat (x : ℝ) (j : ℕ) : character (x-j) = character x := by
  conv_rhs => rw [← sub_add_cancel x (j : ℝ), character_add, show character (j : ℝ) = 1 by exact_mod_cast character_intCast (j : ℤ), mul_one]

private theorem consecutive_eq_Ico (T : Finset ℕ) (hn : T.Nonempty)
    (hT : ∀ i ∈ T, ∀ k ∈ T, ∀ n : ℕ, i ≤ n → n ≤ k → n ∈ T) :
    T = Finset.Ico (T.min' hn) (T.max' hn + 1) := by
  ext n
  rw [Finset.mem_Ico, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨T.min'_le _ h, T.le_max' _ h⟩,
    fun h => hT _ (T.min'_mem hn) _ (T.max'_mem hn) n h.1 h.2⟩

private theorem phase_half_strips (s : Finset ℕ) (z : ℕ → ℂ) (t : ℕ → ℝ)
    (hz : ∀ n, ‖z n‖ = 1)
    (hstep : ∀ n ∈ s, z (n+1) = z n * character (t n))
    (hm : AntitoneOn t (s : Set ℕ)) : HalfStripEstimate s z t := by
  classical
  intro T j η hη hs hT hside
  rcases T.eq_empty_or_nonempty with he | hn
  · subst T
    simp only [Finset.sum_empty, norm_zero]
    positivity
  let p := T.min' hn
  let q := T.max' hn + 1
  have hI : T = Finset.Ico p q := consecutive_eq_Ico T hn hT
  rw [hI] at hs hside ⊢
  have hm' : AntitoneOn t (Set.Ico p q) := by
    intro i hi k hk hik
    exact hm (hs (Finset.mem_Ico.mpr hi)) (hs (Finset.mem_Ico.mpr hk)) hik
  rcases hside with right | left
  · apply halfBand_bound z (fun n => t n-j) p q η hη hz
    · intro n hn'
      rw [phase_sub_nat, hstep n (hs hn')]
    · exact Or.inl (fun i hi k hk hik => sub_le_sub_right (hm' hi hk hik) _)
    · exact right
  · have h := halfBand_bound (fun n => conj (z n)) (fun n => (j : ℝ)-t n) p q η hη
        (fun n => (Complex.norm_conj _).trans (hz n)) (by
          intro n hn'
          rw [hstep n (hs hn'), map_mul, ← character_neg]
          congr 1
          rw [show (j:ℝ)-t n = -(t n-j) by ring, character_neg, character_neg, phase_sub_nat])
        (Or.inr (fun i hi k hk hik => sub_le_sub_left (hm' hi hk hik) _)) left
    simpa only [← map_sum, Complex.norm_conj] using h


private theorem one_sided_strip {s T : Finset ℕ} {t : ℕ → ℝ} {z : ℕ → ℂ}
    (j : ℕ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (hc : Consecutive T) (hT : T ⊆ s) (hz : ∀ n, ‖z n‖ = 1)
    (hm : AntitoneOn t (T : Set ℕ))
    (hsep : ∀ i ∈ s, ∀ k ∈ s, i < k → lam*((k : ℝ)-i) ≤ t i - t k)
    (hstrip : HalfStripEstimate s z t)
    (ht : (∀ n ∈ T, (j : ℝ) ≤ t n ∧ t n ≤ j+1/2) ∨
      (∀ n ∈ T, (j : ℝ)-1/2 ≤ t n ∧ t n ≤ j)) :
    ‖∑ n ∈ T, z n‖ ≤ 3/2 + δ/lam + 1/(Real.pi*δ) := by
  classical
  rcases ht with hr | hl
  · let P (n : ℕ) := (j : ℝ)+δ ≤ t n
    have hA : T.filter P ⊆ T := Finset.filter_subset _ _
    have hB : T.filter (fun n => ¬ P n) ⊆ T := Finset.filter_subset _ _
    have h₁ := hstrip (T.filter P) j δ hδ (hA.trans hT)
      (upper_cut (c := (j : ℝ)+δ) hc hm).1 (Or.inl (by
        intro n hn
        have hp := (Finset.mem_filter.mp hn).2
        dsimp [P] at hp
        constructor <;> linarith [(hr n (hA hn)).2]))
    have h₂ := narrow_sum (lo := (j : ℝ)) (hi := (j : ℝ)+δ) hlam (by linarith)
      (hB.trans hT) hz hsep (by
        intro n hn
        exact ⟨(hr n (hB hn)).1, (lt_of_not_ge (Finset.mem_filter.mp hn).2).le⟩)
    rw [show (j : ℝ)+δ-j = δ by ring] at h₂
    linarith only [h₁, h₂, split_sum T P z]
  · let P (n : ℕ) := t n ≤ (j : ℝ)-δ
    have hA : T.filter P ⊆ T := Finset.filter_subset _ _
    have hB : T.filter (fun n => ¬ P n) ⊆ T := Finset.filter_subset _ _
    have hcA : Consecutive (T.filter P) := by
      apply filter_consecutive hc
      intro i hi k hk n hn hin hnk hPi _
      exact (hm hi hn hin).trans hPi
    have h₁ := hstrip (T.filter P) j δ hδ (hA.trans hT) hcA (Or.inr (by
      intro n hn
      have hp := (Finset.mem_filter.mp hn).2
      dsimp [P] at hp
      constructor <;> linarith [(hl n (hA hn)).1]))
    have h₂ := narrow_sum (lo := (j : ℝ)-δ) (hi := (j : ℝ)) hlam (by linarith)
      (hB.trans hT) hz hsep (by
        intro n hn
        exact ⟨(lt_of_not_ge (Finset.mem_filter.mp hn).2).le, (hl n (hB hn)).2⟩)
    rw [show (j : ℝ)-((j : ℝ)-δ) = δ by ring] at h₂
    linarith only [h₁, h₂, split_sum T P z]

/-- Separated decreasing increments give one uncut strip at zero and at most
`2*b` other half-strips. The last phase is supplied separately by the caller. -/
theorem halfStrip_sum_le (p q : ℕ) (z : ℕ → ℂ) (t : ℕ → ℝ) (a b lam δ : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hlam : 0 < lam) (hδ : 0 < δ)
    (hz : ∀ n, ‖z n‖ = 1)
    (hstep : ∀ n ∈ Finset.Ico p q, z (n+1) = z n * character (t n))
    (ht : ∀ n ∈ Finset.Ico p q, a ≤ t n ∧ t n ≤ b)
    (hsep : ∀ i ∈ Finset.Ico p q, ∀ k ∈ Finset.Ico p q, i < k →
      lam*((k : ℝ)-i) ≤ t i - t k) :
    ‖∑ n ∈ Finset.Ico p q, z n‖ ≤
      1/2 + 1/(Real.pi*a) + (2*b)*(3/2 + δ/lam + 1/(Real.pi*δ)) := by
  classical
  let s := Finset.Ico p q
  let f (n : ℕ) := ⌊2*t n⌋₊
  let K := ⌊2*b⌋₊
  let T (j : ℕ) := s.filter (fun n => f n = j)
  let F (j : ℕ) := ∑ n ∈ T j, z n
  let cost := 3/2 + δ/lam + 1/(Real.pi*δ)
  have hm : AntitoneOn t (s : Set ℕ) := by
    intro i hi k hk hik
    rcases hik.eq_or_lt with rfl | hlt
    · rfl
    · have hc : (i : ℝ) ≤ k := by exact_mod_cast hik
      linarith [hsep i hi k hk hlt, mul_nonneg hlam.le (sub_nonneg.mpr hc)]
  have hstrip := phase_half_strips s z t hz hstep hm
  have hT : ∀ j, T j ⊆ s := fun j => Finset.filter_subset _ _
  have hc : ∀ j, Consecutive (T j) := by
    intro j
    apply filter_consecutive
    · intro i hi k hk n hin hnk
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1.trans hin,
        hnk.trans_lt (Finset.mem_Ico.mp hk).2⟩
    · intro i hi k hk n hn hin hnk hi' hk'
      have h₁ : f n ≤ f i := Nat.floor_mono (mul_le_mul_of_nonneg_left (hm hi hn hin) (by norm_num))
      have h₂ : f k ≤ f n := Nat.floor_mono (mul_le_mul_of_nonneg_left (hm hn hk hnk) (by norm_num))
      exact le_antisymm (h₁.trans_eq hi') (hk' ▸ h₂)
  have hf (j n : ℕ) (hn : n ∈ T j) : (j : ℝ) ≤ 2*t n ∧ 2*t n ≤ (j : ℝ)+1 := by
    have hp : 0 ≤ 2*t n := by linarith [(ht n (hT j hn)).1]
    have h₀ : f n = j := (Finset.mem_filter.mp hn).2
    exact ⟨h₀ ▸ Nat.floor_le hp, h₀ ▸ (Nat.lt_floor_add_one (2*t n)).le⟩
  have hzero : ‖F 0‖ ≤ 1/2 + 1/(Real.pi*a) :=
    hstrip (T 0) 0 a ha (hT 0) (hc 0) (Or.inl (by
      intro n hn
      constructor <;> simp only [Nat.cast_zero, sub_zero]
      · exact (ht n (hT 0 hn)).1
      · have h := (hf 0 n hn).2
        rw [Nat.cast_zero, zero_add] at h
        linarith only [h]))
  have hcost (j : ℕ) : ‖F j‖ ≤ cost := by
    apply one_sided_strip (j / 2 + j % 2) hlam hδ (hc j) (hT j) hz
      (fun i hi k hk hik => hm (hT j hi) (hT j hk) hik) hsep hstrip
    have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
    have hdvd : (j : ℝ) = 2 * ((j / 2 : ℕ) : ℝ) + (j % 2 : ℕ) := by
      exact_mod_cast (show j = 2 * (j / 2) + j % 2 by omega)
    rcases hmod with he | he
    · left
      intro n hn
      simp only [he, Nat.cast_zero, add_zero] at hdvd ⊢
      constructor <;> linarith only [hdvd, (hf j n hn).1, (hf j n hn).2]
    · right
      intro n hn
      simp only [he, Nat.cast_one, Nat.cast_add] at hdvd ⊢
      constructor <;> linarith only [hdvd, (hf j n hn).1, (hf j n hn).2]
  have hmaps (n : ℕ) (hn : n ∈ s) : f n ∈ Finset.range (K+1) := by
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono
      (mul_le_mul_of_nonneg_left (ht n hn).2 (by norm_num)))
  have hsplit : ∑ n ∈ s, z n = (∑ j ∈ Finset.range K, F (j+1)) + F 0 := by
    calc
      _ = ∑ j ∈ Finset.range (K+1), F j := (Finset.sum_fiberwise_of_maps_to hmaps z).symm
      _ = _ := Finset.sum_range_succ' F K
  have hsum : ‖∑ j ∈ Finset.range K, F (j+1)‖ ≤ (2*b)*cost := calc
    _ ≤ ∑ j ∈ Finset.range K, ‖F (j+1)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range K, cost := Finset.sum_le_sum (fun j _ => hcost (j+1))
    _ = (K : ℝ)*cost := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by dsimp [cost]; positivity)
  change ‖∑ n ∈ s, z n‖ ≤ _
  rw [hsplit]
  apply (norm_add_le _ _).trans
  rw [add_comm]
  exact add_le_add hzero hsum

end
end Legendre.P2.Fourier
