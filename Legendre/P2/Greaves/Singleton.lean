-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Greaves/Singleton.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Greaves.Defs

/-!
# The single surviving mark for an outer prime

S1, WEIGHTS §4 and S5, ASSEMBLY §1 (W4). The divisor sum uses
the actual quotient. No restriction on repeated prime factors of v is imposed.
-/
namespace Legendre.P2.Greaves
noncomputable section
open scoped BigOperators

private theorem mark_data {v p : ℕ} {u b : ℝ} (hp : p ∈ factorsBetween v u b) :
    p ∈ v.primeFactors ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < b := Finset.mem_filter.mp hp

/-- If deleting p removes every prime below q, p is the only divisor prime below q. -/
private theorem small_factor_eq {v p r : ℕ} {q : ℝ}
    (hp : p ∈ v.primeFactors) (hr : r ∈ v.primeFactors) (hrq : (r : ℝ) < q)
    (hs : Rough (v/p) q) : r = p := by
  obtain ⟨hpp, hpd, hv⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  have hprod : v/p*p = v := Nat.div_mul_cancel hpd
  rw [← hprod] at hrd
  rcases hrp.dvd_mul.mp hrd with hd | hd
  · have hk := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hpd) hpp.pos
    exact (hrq.not_ge (hs r (hrp.mem_primeFactors hd hk.ne'))).elim
  · exact (Nat.prime_dvd_prime_iff_eq hrp hpp).mp hd

theorem mark_exclusive (P : Params) {v q p : ℕ}
    (hp : p ∈ factorsBetween v P.z (P.cut q)) : ¬ Rough v (P.cut q) := by
  intro h
  exact (mark_data hp).2.2.not_ge (h p (mark_data hp).1)

theorem mark_unique (P : Params) {v q p r : ℕ} (hz : P.z ≤ q)
    (hp : p ∈ factorsBetween v P.z (P.cut q))
    (hr : r ∈ factorsBetween v P.z (P.cut q)) (hs : Rough (v/p) q) : p = r :=
  (small_factor_eq (mark_data hp).1 (mark_data hr).1
    ((mark_data hr).2.2.trans_le (P.cut_le hz)) hs).symm

private theorem square_at_rough {v : ℕ} (hv : 0 < v) {b c : ℝ} (hc : c ≤ b)
    (hs : Rough v b) (l : ℕ → ℝ) (h1 : l 1 = 1)
    (hl : ∀ d, l d ≠ 0 → ∀ r ∈ d.primeFactors, (r : ℝ) < c) :
    (∑ d ∈ v.divisors, l d) = 1 := by
  classical
  rw [← h1]
  apply Finset.sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _, hv.ne'⟩)
  intro d hd hne
  by_contra hn
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨hdv, _⟩ := Nat.mem_divisors.mp hd
  have hdpos := Nat.pos_of_dvd_of_pos hdv hv
  have hlt := hl d hn r (hr.mem_primeFactors hrd hdpos.ne')
  exact (hlt.trans_le hc).not_ge (hs r (hr.mem_primeFactors (hrd.trans hdv) hv.ne'))

private theorem square_at_mark {v p q : ℕ} {c : ℝ}
    (hp : p ∈ v.primeFactors) (hs : Rough (v/p) q) (hc : c ≤ q)
    (l : ℕ → ℝ) (h1 : l 1 = 1)
    (hl : ∀ d, l d ≠ 0 → ∀ r ∈ d.primeFactors, (r : ℝ) < c) :
    (∑ d ∈ v.divisors, l d) = 1 + l p := by
  classical
  obtain ⟨hpp, hpd, hv⟩ := Nat.mem_primeFactors.mp hp
  have hk := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hpd) hpp.pos
  let s : Finset ℕ := {1, p}
  have hsub : s ⊆ v.divisors := by
    intro d hd
    rcases (by simpa [s] using hd : d = 1 ∨ d = p) with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, hv⟩
    · exact Nat.mem_divisors.mpr ⟨hpd, hv⟩
  have hsum : (∑ d ∈ s, l d) = ∑ d ∈ v.divisors, l d := by
    apply Finset.sum_subset hsub
    intro d hd hn
    by_contra hld
    have hdv := (Nat.mem_divisors.mp hd).1
    have hdpos := Nat.pos_of_dvd_of_pos hdv (Nat.pos_of_ne_zero hv)
    have hcop : d.Coprime (v / p) := by
      by_contra hnot
      obtain ⟨r, hrp, hrd, hrk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hlt := hl d hld r (hrp.mem_primeFactors hrd hdpos.ne')
      exact (hlt.trans_le hc).not_ge (hs r (hrp.mem_primeFactors hrk hk.ne'))
    have hdp := hcop.dvd_of_dvd_mul_left (m := v/p) (n := p)
      (by simpa [Nat.div_mul_cancel hpd] using hdv)
    have hcases := hpp.eq_one_or_self_of_dvd d hdp
    exact hn (by simpa [s] using hcases)
  rw [← hsum]
  simp [s, hpp.ne_one.symm, h1]

/-- The two events in T_q are disjoint. In the single-mark event the actual
divisor sum is exactly 1 + λ_p, so only the positive shortfall is charged.
The support condition also admits the usual squarefree Selberg coefficients. -/
theorem charge_le_square (P : Params) (v q : ℕ) (hv : 0 < v) (hz : P.z ≤ q)
    (K : ℝ) (hK : P.C q ≤ K) (c : ℝ) (hc : c ≤ P.cut q) (l : ℕ → ℝ) (h1 : l 1 = 1)
    (hl : ∀ d, l d ≠ 0 → ∀ r ∈ d.primeFactors, (r : ℝ) < c) :
    P.charge v q ≤ K * (∑ d ∈ v.divisors, l d)^2 +
      ∑ p ∈ factorsBetween v P.z (P.cut q), max 0 (P.w p - K * (1 + l p)^2) * I (v/p) q := by
  classical
  let S := factorsBetween v P.z (P.cut q)
  have sum_at (f : ℕ → ℝ) {p : ℕ} (hp : p ∈ S) (hs : Rough (v/p) q) :
      (∑ r ∈ S, f r * I (v/r) q) = f p := by
    rw [Finset.sum_eq_single_of_mem p hp]
    · simp [I, hs]
    · intro r hr hne
      have hn : ¬ Rough (v/r) q := fun ht => hne (mark_unique P hz hr hp ht)
      simp [I, hn]
  unfold Params.charge
  change P.C q * I v (P.cut q) + (∑ p ∈ S, _) ≤ _ + ∑ p ∈ S, _
  by_cases he : ∃ p ∈ S, Rough (v/p) q
  · obtain ⟨p, hp, hs⟩ := he
    rw [sum_at P.w hp hs, sum_at (fun r => max 0 (P.w r - K * (1 + l r)^2)) hp hs,
      square_at_mark (mark_data hp).1 hs (hc.trans (P.cut_le hz)) l h1 hl]
    simp only [I, ite_eq_right (mark_exclusive P hp), mul_zero, zero_add]
    linarith only [le_max_right 0 (P.w p - K * (1 + l p)^2)]
  · have sum_zero (f : ℕ → ℝ) : (∑ p ∈ S, f p * I (v/p) q) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hn : ¬ Rough (v/p) q := fun hs => he ⟨p, hp, hs⟩
      simp [I, hn]
    rw [sum_zero, sum_zero, add_zero, add_zero]
    by_cases hs : Rough v (P.cut q)
    · rw [square_at_rough hv hc hs l h1 hl]
      simpa [I, hs] using hK
    · simpa [I, hs] using mul_nonneg ((P.C_nonneg q).trans hK) (sq_nonneg (∑ d ∈ v.divisors, l d))

end
end Legendre.P2.Greaves
