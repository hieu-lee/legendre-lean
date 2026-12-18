-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Greaves/Expansion.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Greaves.Buchstab

/-! # The original pair sum and its debit expansion

S1, WEIGHTS (2) and (3).  The outer occurrence of q is divided out first,
so the second quotient is the integer quotient by pq.  The equality case
p²q = D is excluded from the pair set.
-/
namespace Legendre.P2.Greaves
noncomputable section
open scoped BigOperators
open Classical

def Params.pairs (P : Params) (v q : ℕ) : Finset ℕ :=
  (factorsBetween v P.z q).filter fun p => (p : ℝ)^2*q < P.D

def Params.Hraw (P : Params) (m : ℕ) : ℝ :=
  if Rough m P.z then P.W - (∑ q ∈ factorsBetween m P.z P.y, P.C q) +
      ∑ q ∈ factorsBetween m P.z P.y, ∑ p ∈ P.pairs (m/q) q,
        (P.C q * I (m/q/p) p - P.w p * I (m/q/p) q)
  else 0

private theorem rough_div_iff {m p : ℕ} {u : ℝ} (hp : p ∈ m.primeFactors) (hu : u ≤ p) :
    Rough (m/p) u ↔ Rough m u := by
  obtain ⟨hpp, hd, hm⟩ := Nat.mem_primeFactors.mp hp
  have hk := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd) hpp.pos
  have he : m.primeFactors = (m/p).primeFactors ∪ {p} := by
    simpa only [Nat.div_mul_cancel hd, hpp.primeFactors] using
      Nat.primeFactors_mul hk.ne' hpp.ne_zero
  simp only [Rough, he, Finset.mem_union, Finset.mem_singleton]
  aesop

private theorem rough_mono {v : ℕ} {u t : ℝ} (h : u ≤ t) (hs : Rough v t) : Rough v u :=
  fun p hp => h.trans (hs p hp)

theorem raw_eq_debits (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m) :
    P.Hraw m = P.H m := by
  classical
  by_cases hs : Rough m P.z
  · have per_q (q : ℕ) (hq : q ∈ factorsBetween m P.z P.y) :
        P.C q - (∑ p ∈ P.pairs (m/q) q,
          (P.C q * I (m/q/p) p - P.w p * I (m/q/p) q)) = P.charge (m/q) q := by
      obtain ⟨hmem, hz, _⟩ := (Finset.mem_filter.mp hq :
        q ∈ m.primeFactors ∧ P.z ≤ (q : ℝ) ∧ (q : ℝ) < P.y)
      obtain ⟨hqp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
      have hv := Nat.div_pos (Nat.le_of_dvd hm hd) hqp.pos
      have he : P.pairs (m/q) q = factorsBetween (m/q) P.z (P.cut q) := by
        ext p
        simp only [Params.pairs, factorsBetween, Finset.mem_filter]
        by_cases hp : P.z ≤ (p : ℝ)
        · rw [P.lt_cut_iff h hp hqp.pos]
          simp [hp, and_assoc]
        · simp [hp]
      have hrow : I (m/q) P.z = I (m/q) (P.cut q) +
          ∑ p ∈ factorsBetween (m/q) P.z (P.cut q), I (m/q/p) p :=
        buchstab hv (le_max_left _ _)
      have hI : I (m/q) P.z = 1 := ite_eq_left ((rough_div_iff hmem hz).2 hs)
      rw [hI] at hrow
      rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, Params.charge]
      linear_combination P.C q * hrow
    have he := Finset.sum_congr rfl per_q
    rw [Finset.sum_sub_distrib] at he
    rw [Params.Hraw, ite_eq_left hs, Params.H, show I m P.z = 1 from ite_eq_left hs, mul_one, ← he]
    ring
  · have per_q (q : ℕ) (hq : q ∈ factorsBetween m P.z P.y) : P.charge (m/q) q = 0 := by
      obtain ⟨hmem, hz, _⟩ := (Finset.mem_filter.mp hq :
        q ∈ m.primeFactors ∧ P.z ≤ (q : ℝ) ∧ (q : ℝ) < P.y)
      have hv : ¬ Rough (m/q) P.z := fun hr => hs ((rough_div_iff hmem hz).1 hr)
      have hs' : ¬ Rough (m/q) (P.cut q) := fun hr => hv (rough_mono (le_max_left _ _) hr)
      simp only [Params.charge, I, ite_eq_right hs', mul_zero, zero_add]
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨hp', hzp, _⟩ := (Finset.mem_filter.mp hp :
        p ∈ (m/q).primeFactors ∧ P.z ≤ (p : ℝ) ∧ (p : ℝ) < P.cut q)
      have hn : ¬ Rough (m/q/p) q := fun hr => hv ((rough_div_iff hp' hzp).1 (rough_mono hz hr))
      simp [hn]
    simp [Params.Hraw, Params.H, I, hs, Finset.sum_eq_zero per_q]

end
end Legendre.P2.Greaves
