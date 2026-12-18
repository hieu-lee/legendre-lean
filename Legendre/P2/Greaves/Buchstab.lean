-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Greaves/Buchstab.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Greaves.Defs

/-!
# Two applications of Buchstab's identity

S1, WEIGHTS §§1–2, equations (3) and (4a), and S5, ASSEMBLY §1.
The sieve excludes primes strictly below its threshold. The diagonal thus
remains present even if a third copy of the same prime divides the argument.
-/

namespace Legendre.P2.Greaves
open scoped BigOperators
noncomputable section

private theorem mem_between {m p : ℕ} {u v : ℝ} :
    p ∈ factorsBetween m u v ↔ p ∈ m.primeFactors ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < v := by
  classical
  simp [factorsBetween]

private theorem div_prime_pos {m p : ℕ} (_hm : 0 < m) (hp : p ∈ m.primeFactors) :
    0 < m / p :=
  Nat.div_pos (Nat.le_of_mem_primeFactors hp) (Nat.pos_of_mem_primeFactors hp)

private theorem prime_mem_div {m p q : ℕ} (hm : 0 < m) (hp : p ∈ m.primeFactors)
    (hq : q ∈ m.primeFactors) (hne : p ≠ q) : p ∈ (m / q).primeFactors := by
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  apply hpp.mem_primeFactors _ (div_prime_pos hm hq).ne'
  rw [← Nat.div_mul_cancel hqd] at hpd
  exact (hpp.dvd_mul.mp hpd).resolve_right (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hd))

private theorem mem_of_mem_div {m p q : ℕ} (hm : 0 < m) (hq : q ∈ m.primeFactors)
    (hp : p ∈ (m / q).primeFactors) : p ∈ m.primeFactors := by
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  apply hpp.mem_primeFactors _ hm.ne'
  exact dvd_trans (dvd_mul_left p q)
    ((Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_primeFactors hq)).mp hpd)

private theorem I_div_at_prime {m p : ℕ} (hm : 0 < m) (hp : p ∈ m.primeFactors) :
    I (m / p) p = if p = m.minFac then 1 else 0 := by
  classical
  have hmin : m.minFac ≤ p :=
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le (Nat.dvd_of_mem_primeFactors hp)
  by_cases he : p = m.minFac
  · have hrough : Rough (m / p) p := by
      intro r hr
      have h := mem_of_mem_div hm hp hr
      exact_mod_cast he ▸ Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors h).two_le
        (Nat.dvd_of_mem_primeFactors h)
    simp only [I, ite_eq_left hrough, ite_eq_left he]
  · have hm1 : m ≠ 1 := by rintro rfl; simp at hp
    have hfac := (Nat.minFac_prime hm1).mem_primeFactors (Nat.minFac_dvd m) hm.ne'
    have hrough : ¬ Rough (m / p) p := by
      intro hu
      have hle := hu _ (prime_mem_div hm hfac hp (Ne.symm he))
      exact he (le_antisymm (by exact_mod_cast hle) hmin)
    simp [I, hrough, he]

/-- At a strict sieve threshold the unique term is the least prime divisor.
One divides out exactly one copy, also when the divisor is repeated. -/
theorem buchstab {m : ℕ} (hm : 0 < m) {u v : ℝ} (huv : u ≤ v) :
    I m u = I m v + ∑ p ∈ factorsBetween m u v, I (m / p) p := by
  classical
  by_cases hm1 : m = 1
  · subst m
    simp [I, Rough, factorsBetween]
  have hfac := (Nat.minFac_prime hm1).mem_primeFactors (Nat.minFac_dvd m) hm.ne'
  have hr (x : ℝ) : Rough m x ↔ x ≤ (m.minFac : ℝ) := by
    constructor
    · intro h
      exact h _ hfac
    · intro h p hp
      apply h.trans
      exact_mod_cast Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
        (Nat.dvd_of_mem_primeFactors hp)
  have hsum : (∑ p ∈ factorsBetween m u v, I (m / p) p) =
      ∑ p ∈ factorsBetween m u v, if p = m.minFac then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun p hp => I_div_at_prime hm (mem_between.mp hp).1
  rw [hsum, Finset.sum_ite_eq']
  simp only [I, hr, mem_between, hfac, true_and]
  split_ifs <;> grind

private theorem lower_marks {m q : ℕ} {u v : ℝ} (hm : 0 < m)
    (hq : q ∈ factorsBetween m u v) :
    factorsBetween (m/q) u q = (factorsBetween m u v).filter (· < q) := by
  classical
  obtain ⟨hqf, _, hqv⟩ := mem_between.mp hq
  ext p
  simp only [Finset.mem_filter, mem_between, Nat.cast_lt]
  constructor
  · rintro ⟨hp, hup, hpq⟩
    exact ⟨⟨mem_of_mem_div hm hqf hp, hup, lt_trans (by exact_mod_cast hpq) hqv⟩, hpq⟩
  · rintro ⟨⟨hp, hup, _⟩, hpq⟩
    exact ⟨prime_mem_div hm hp hqf hpq.ne, hup, hpq⟩

private theorem upper_marks {m p : ℕ} {u v : ℝ} (hm : 0 < m)
    (hp : p ∈ factorsBetween m u v) :
    factorsBetween (m/p) p v = (factorsBetween m u v).filter (p < ·) ∪
      (if p^2 ∣ m then {p} else ∅) := by
  classical
  obtain ⟨hpf, hup, hpv⟩ := mem_between.mp hp
  have hs : p ∣ m / p ↔ p^2 ∣ m := by
    simpa [pow_two] using (Nat.dvd_div_iff_mul_dvd (a := p) (Nat.dvd_of_mem_primeFactors hpf))
  ext q
  simp only [Finset.mem_union, Finset.mem_filter, mem_between, Nat.cast_le]
  constructor
  · rintro ⟨hq, hpq, hqv⟩
    rcases hpq.eq_or_lt with he | hl
    · subst q
      simp [hs.mp (Nat.dvd_of_mem_primeFactors hq)]
    · exact Or.inl ⟨⟨mem_of_mem_div hm hpf hq, hup.trans (by exact_mod_cast hl.le), hqv⟩, hl⟩
  · rintro (⟨⟨hq, _, hqv⟩, hl⟩ | hsqr)
    · exact ⟨prime_mem_div hm hq hpf hl.ne', hl.le, hqv⟩
    · split_ifs at hsqr with h
      · have he := Finset.mem_singleton.mp hsqr
        subst q
        exact ⟨(Nat.prime_of_mem_primeFactors hpf).mem_primeFactors (hs.mpr h)
          (div_prime_pos hm hpf).ne', le_rfl, hpv⟩
      · simp at hsqr

private theorem split_marks {m : ℕ} {u v y : ℝ} (huv : u ≤ v) (hvy : v ≤ y)
    (f : ℕ → ℝ) :
    ∑ q ∈ factorsBetween m u y, f q =
      (∑ q ∈ factorsBetween m u v, f q) + ∑ q ∈ factorsBetween m v y, f q := by
  classical
  have hun : factorsBetween m u y = factorsBetween m u v ∪ factorsBetween m v y := by
    ext q
    simp only [Finset.mem_union, mem_between]
    constructor
    · rintro ⟨hq, huq, hqy⟩
      rcases lt_or_ge (q : ℝ) v with h | h
      · exact Or.inl ⟨hq, huq, h⟩
      · exact Or.inr ⟨hq, h, hqy⟩
    · rintro (⟨hq, huq, hqv⟩ | ⟨hq, hvq, hqy⟩)
      · exact ⟨hq, huq, hqv.trans_le hvy⟩
      · exact ⟨hq, huv.trans hvq, hqy⟩
  rw [hun, Finset.sum_union]
  refine Finset.disjoint_left.mpr fun q h₁ h₂ => ?_
  exact (not_lt_of_ge (mem_between.mp h₂).2.1) (mem_between.mp h₁).2.2

private theorem inner_buchstab {m p : ℕ} {u v : ℝ} (hm : 0 < m)
    (hp : p ∈ factorsBetween m u v) :
    I (m / p) p = I (m / p) v + (if p^2 ∣ m then I (m/p^2) p else 0) +
      ∑ q ∈ (factorsBetween m u v).filter (p < ·), I (m/p/q) q := by
  classical
  obtain ⟨hpf, _, hpv⟩ := mem_between.mp hp
  rw [buchstab (div_prime_pos hm hpf) hpv.le, upper_marks hm hp, Finset.sum_union]
  · by_cases h : p^2 ∣ m <;> simp [h];
      simp only [Nat.div_div_eq_div_mul, pow_two] ; ring
  · refine Finset.disjoint_left.mpr fun q hq he => ?_
    by_cases h : p^2 ∣ m
    · have heq : q = p := by simpa [h] using he
      exact (Finset.mem_filter.mp hq).2.ne' heq
    · simp [h] at he

private theorem upper_sum_eq_lower_sum (P : Params) {m : ℕ} (hm : 0 < m) :
    (∑ p ∈ factorsBetween m P.z P.Z, P.w p *
        ∑ q ∈ (factorsBetween m P.z P.Z).filter (p < ·), I (m/p/q) q) =
      ∑ q ∈ factorsBetween m P.z P.Z, ∑ p ∈ factorsBetween (m/q) P.z q,
        P.w p * I (m/q/p) q := by
  classical
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [lower_marks hm hq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p < q <;> simp [h, Nat.div_div_eq_div_mul, Nat.mul_comm p q]

/-- Equation (4a) pointwise, retaining the exact repeated-prime term.
The upper-range charges and the bad-square correction occur on both sides. -/
theorem buchstab_twice (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m) :
    P.Hcorr m = P.Hstar m + P.diagonal m := by
  classical
  let s := factorsBetween m P.z P.Z
  have hroot : I m P.z = I m P.Z + ∑ p ∈ s, I (m / p) p := buchstab hm h.z_le_Z
  have hcharge : (∑ q ∈ s, P.charge (m/q) q) =
      ∑ q ∈ s, ((P.W * I (m/q) q - P.w q * I (m/q) q) +
        ∑ p ∈ factorsBetween (m/q) P.z q, P.w p * I (m/q/p) q) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨_, hzq, hqZ⟩ := mem_between.mp hq
    rw [Params.charge, P.cut_eq_of_lt_Z h hzq hqZ, Params.C, sub_mul]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hcharge
  have hsecond : (∑ p ∈ s, P.w p * I (m/p) p) =
      ∑ p ∈ s, ((P.w p * I (m/p) P.Z +
          (if p^2 ∣ m then P.w p * I (m/p^2) p else 0)) +
        P.w p * ∑ q ∈ s.filter (p < ·), I (m/p/q) q) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [inner_buchstab hm hp]
    by_cases hsq : p^2 ∣ m <;> simp [hsq, mul_add, s]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, upper_sum_eq_lower_sum P hm] at hsecond
  change (∑ p ∈ s, P.w p * I (m/p) p) = _ + P.diagonal m + _ at hsecond
  unfold Params.Hcorr Params.H Params.Hstar
  rw [split_marks h.z_le_Z h.Z_le_y]
  change P.W * I m P.z - ((∑ q ∈ s, P.charge (m/q) q) + _) - _ =
    P.W * I m P.Z + (∑ p ∈ s, P.w p * I (m/p) P.Z) - _ - _ + _
  rw [hroot, hcharge, hsecond]
  ring

/-- The dropped diagonal in (4a) has nonnegative weight even on bad squares. -/
theorem hstar_le_hcorr (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m) :
    P.Hstar m ≤ P.Hcorr m := by
  classical
  rw [buchstab_twice P h hm]
  apply le_add_of_nonneg_right
  unfold Params.diagonal
  refine Finset.sum_nonneg fun p hp => ?_
  split_ifs
  · apply mul_nonneg (P.w_nonneg h (mem_between.mp hp).2.1)
    simp only [I]
    split <;> norm_num
  · exact le_rfl

end
end Legendre.P2.Greaves
