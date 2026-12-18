-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Greaves/FactorMass.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! # Multiplicity and logarithmic mass

S1, WEIGHTS §3.  Every copy of a large prime contributes to the logarithm
and to the total number of prime factors.
-/
namespace Legendre.P2.Greaves

theorem factor_mass (m : ℕ) (D U : ℝ) :
    ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * (U - Real.log p / Real.log D) =
      (ArithmeticFunction.cardFactors m : ℝ) * U - Real.log m / Real.log D := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Real.log_nat_eq_sum_factorization]
  simp only [Finsupp.sum, Nat.support_factorization, Nat.cast_sum, Finset.sum_mul,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The two smallest factors, counted with multiplicity, precede any pair of
distinct prime divisors coordinatewise.  The second lies in the quotient
after a single division by the first. -/
theorem first_two_factors {m a b : ℕ} (ha : a ∈ m.primeFactors)
    (hb : b ∈ m.primeFactors) (hab : a < b) :
    m.minFac ∈ m.primeFactors ∧
    (m / m.minFac).minFac ∈ (m / m.minFac).primeFactors ∧
    m.minFac ≤ a ∧ (m / m.minFac).minFac ≤ b := by
  obtain ⟨hap, had, hm⟩ := Nat.mem_primeFactors.mp ha
  obtain ⟨hbp, hbd, _⟩ := Nat.mem_primeFactors.mp hb
  have hpa := Nat.minFac_le_of_dvd hap.two_le had
  have hmp : m ≠ 1 := by
    rintro rfl
    exact hap.not_dvd_one had
  have hpp := Nat.minFac_prime hmp
  have hprod := Nat.Prime.dvd_mul_of_dvd_ne (hpa.trans_lt hab).ne
    hpp hbp (Nat.minFac_dvd m) hbd
  have hd := Nat.dvd_div_of_mul_dvd hprod
  have hpos : 0 < m / m.minFac := Nat.div_pos
    (Nat.minFac_le (Nat.pos_of_ne_zero hm)) hpp.pos
  have hgt : 1 < m / m.minFac := hbp.one_lt.trans_le (Nat.le_of_dvd hpos hd)
  exact ⟨hpp.mem_primeFactors (Nat.minFac_dvd _) hm,
    (Nat.minFac_prime hgt.ne').mem_primeFactors (Nat.minFac_dvd _) hpos.ne', hpa,
    Nat.minFac_le_of_dvd hbp.two_le hd⟩

end Legendre.P2.Greaves
