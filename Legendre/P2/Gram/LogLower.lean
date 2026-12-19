-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G13/LogLower.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Gram.Defs
import Mathlib.NumberTheory.Harmonic.Bounds

/-! S1 SINGLETON (1). The full Gram sum dominates the harmonic sum below
the same strict cutoff, and hence the logarithm. -/
noncomputable section
open Finset Legendre.P2.Gram
namespace Legendre.P2.Gram

private def fiber (N : ℕ) (s : Finset ℕ) :=
  (Icc 1 N).filter fun n : ℕ => n.primeFactors = s

/-- Removing one factor of `p` either removes `p` from the support or keeps
the prime support intact. The map is injective on these multiples of `p`. -/
private lemma fiber_step (N p : ℕ) (s : Finset ℕ) (hp : p.Prime) (hps : p ∉ s) :
    (p : ℝ) * (∑ n ∈ fiber N (insert p s), (n : ℝ)⁻¹) ≤
      (∑ n ∈ fiber N s, (n : ℝ)⁻¹) + ∑ n ∈ fiber N (insert p s), (n : ℝ)⁻¹ := by
  classical
  have hdvd {n : ℕ} (hn : n ∈ fiber N (insert p s)) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (by rw [(mem_filter.mp hn).2]; simp)
  have disj : Disjoint (fiber N s) (fiber N (insert p s)) := by
    apply disjoint_left.mpr
    intro n hn hn'
    have he := (mem_filter.mp hn).2.symm.trans (mem_filter.mp hn').2
    exact hps (he ▸ mem_insert_self p s)
  rw [mul_sum, ← sum_union disj]
  apply sum_le_sum_of_injOn (fun n : ℕ => n / p)
  · intro a ha b hb hab
    simpa only [Nat.div_mul_cancel (hdvd ha), Nat.div_mul_cancel (hdvd hb)] using
      congrArg (fun x : ℕ => x * p) hab
  · rintro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨m, rfl⟩ := hdvd hn
    rw [Nat.mul_div_cancel_left _ hp.pos]
    obtain ⟨hnI, hs⟩ := mem_filter.mp hn
    obtain ⟨hpos, hmax⟩ := mem_Icc.mp hnI
    have hm0 : m ≠ 0 := by rintro rfl; simp at hpos
    have hmI : m ∈ Icc 1 N :=
      mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hm0,
        (Nat.le_mul_of_pos_left m hp.pos).trans hmax⟩
    rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors, singleton_union] at hs
    by_cases hpm : p ∈ m.primeFactors
    · exact mem_union_right _ (mem_filter.mpr ⟨hmI, by simpa [hpm] using hs⟩)
    · apply mem_union_left _ (mem_filter.mpr ⟨hmI, ?_⟩)
      simpa [hpm, hps] using congrArg (fun t : Finset ℕ => t.erase p) hs
  · intro n hn
    obtain ⟨m, rfl⟩ := hdvd hn
    rw [Nat.mul_div_cancel_left _ hp.pos, Nat.cast_mul, mul_inv_rev]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp; exact le_rfl
  · intros
    positivity

private lemma fiber_bound (N : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∑ n ∈ fiber N s, (n : ℝ)⁻¹) ≤ ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hsub : fiber N ∅ ⊆ {1} := by
      intro n hn
      obtain ⟨hnI, h⟩ := mem_filter.mp hn
      have hpos := (mem_Icc.mp hnI).1
      rcases Nat.primeFactors_eq_empty.mp h with h | h <;> simp_all
    simpa using sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹)
      hsub (fun _ _ _ => by positivity)
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self p s)
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hi := ih (fun q hq => hs q (mem_insert_of_mem hq))
    rw [prod_insert hps, ← div_eq_inv_mul]
    apply (le_div_iff₀ (sub_pos.mpr hp1)).mpr
    linarith only [fiber_step N p s hp hps, hi]

/-- The first inequality of S1 SINGLETON (1), with the divisor 1 subject
to the same strict radius as all other squarefree divisors. -/
theorem full_gram_log_lower (R : ℝ) (h : 1 ≤ R) :
    Real.log R ≤ gram (gramSupport R R) := by
  classical
  let N := ⌈R⌉₊ - 1
  have hR : 0 < R := zero_lt_one.trans_le h
  have hN : N + 1 = ⌈R⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr hR)
  let rad (n : ℕ) := ∏ p ∈ n.primeFactors, p
  have toSupport (n : ℕ) (hn : n ∈ Icc 1 N) : rad n ∈ gramSupport R R := by
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
    have hle : rad n ≤ n := Nat.le_of_dvd hn1 (Nat.prod_primeFactors_dvd n)
    have hlt : n < ⌈R⌉₊ := by omega
    have hprod : Squarefree (rad n) := by
      apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro p hp q hq hpq
        exact Nat.coprime_iff_isRelPrime.mp
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
            (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
      · intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).squarefree
    exact mem_filter.mpr ⟨mem_range.mpr (hle.trans_lt hlt), hprod.ne_zero.bot_lt,
      hprod, fun p hp => Nat.lt_ceil.mp ((Nat.le_of_mem_primeFactors hp).trans_lt
        (hle.trans_lt hlt))⟩
  calc
    Real.log R ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log hR (by rw [hN]; exact Nat.le_ceil R)
    _ ≤ ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using log_add_one_le_harmonic N
    _ = ∑ d ∈ gramSupport R R, ∑ n ∈ (Icc 1 N).filter (fun n => rad n = d),
        (n : ℝ)⁻¹ := (sum_fiberwise_of_maps_to toSupport (fun n : ℕ => (n : ℝ)⁻¹)).symm
    _ ≤ gram (gramSupport R R) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨_, hdpos, hsq, _⟩ := mem_filter.mp hd
      have hrad : rad d = d := Nat.prod_primeFactors_of_squarefree hsq
      have hfilter : (Icc 1 N).filter (fun n => rad n = d) = fiber N d.primeFactors := by
        ext n
        simp only [fiber, mem_filter, and_congr_right_iff]
        intro _
        constructor
        · intro hnd
          rw [← hnd, Nat.primeFactors_prod_primeFactors]
        · intro hnd
          unfold rad
          rw [hnd]
          exact hrad
      rw [hfilter]
      apply (fiber_bound N d.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)).trans_eq
      rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
        Nat.div_self hdpos, one_mul, Nat.cast_prod, ← prod_inv_distrib]
      exact prod_congr rfl fun p hp => by
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

end Legendre.P2.Gram
