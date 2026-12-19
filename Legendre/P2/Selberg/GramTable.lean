import Legendre.P2.Selberg.Gram
import Legendre.P2.Selberg.GramTable.Compute

/-!
# Certified enclosures for the full Gram sum

`gramScaled Q N` includes d = N. The Selberg support is strict, so this
corresponds to the radius N+1. At scale 10^15, the enclosure has width
at most 262144 / 10^15 throughout the table.
-/

open Finset

namespace Legendre.P2.Selberg
namespace GramTable

private theorem dvd_mask {d : ℕ} (hd : 0 < d) (hle : d ≤ 512) : d ∣ mask := by
  suffices ∀ k : ℕ, d ≤ k → d ∣ Nat.rec 1 (fun i m : ℕ => m.lcm (i+1)) k from
    this 512 hle
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hk
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · exact (ih (by omega)).trans (Nat.dvd_lcm_left _ _)
    · exact Nat.dvd_lcm_right _ _

private theorem trial_eq {n : ℕ} (hn : n ≤ 512^2) (fuel k : ℕ)
    (hk : 512 < k + 2*fuel) : trial n fuel k = n.minFacAux k := by
  induction fuel generalizing k with
  | zero =>
    have h : n < k*k := by nlinarith
    rw [Nat.minFacAux, ite_eq_left h]
    rfl
  | succ fuel ih =>
    change (bif Nat.ble (k*k) n then
      bif Nat.beq (n % k) 0 then k else trial n fuel (k+2)
      else n) = _
    rw [Nat.minFacAux]
    simp only [Bool.cond_eq_ite, Nat.ble_eq, Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero]
    by_cases h : n < k*k
    · rw [ite_eq_left h, ite_eq_right (not_le.mpr h)]
    · rw [ite_eq_right h, ite_eq_left (le_of_not_gt h), ih _ (by omega)]

/-- A single gcd strips any prime above 512 before trial division.
If the gcd is one then n itself is prime. -/
private theorem factor_spec {n : ℕ} (hn : 1 < n) (hle : n ≤ 512^2) :
    (factor n).Prime ∧ factor n ∣ n := by
  have eq : factor n = if 2 ∣ n then 2 else
      if n.gcd mask = 1 then n else trial (n.gcd mask) 256 3 := by
    change (bif Nat.beq (n % 2) 0 then 2 else
      bif Nat.beq (n.gcd mask) 1 then n else trial (n.gcd mask) 256 3) = _
    simp only [Bool.cond_eq_ite, Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero]
  rw [eq]
  by_cases he : 2 ∣ n
  · rw [ite_eq_left he]
    exact ⟨Nat.prime_two, he⟩
  rw [ite_eq_right he]
  by_cases hg : n.gcd mask = 1
  · rw [ite_eq_left hg]
    refine ⟨?_, dvd_rfl⟩
    by_contra h
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) h
    have hp := Nat.minFac_prime hn.ne'
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd n)
      (dvd_mask hp.pos (by nlinarith)) hg
  · have hdiv := Nat.gcd_dvd_left n mask
    have hodd : ¬2 ∣ n.gcd mask := fun h => he (h.trans hdiv)
    rw [ite_eq_right hg, trial_eq ((Nat.le_of_dvd (by omega) hdiv).trans hle) _ _ (by decide),
      ← show (n.gcd mask).minFac = (n.gcd mask).minFacAux 3 by
        rw [Nat.minFac_eq, ite_eq_right hodd]]
    exact ⟨Nat.minFac_prime hg, (Nat.minFac_dvd _).trans hdiv⟩

private theorem denom_eq (fuel n : ℕ) (hn : 0 < n) (hle : n ≤ 512^2) (hf : n < 2^fuel) :
    denom fuel n = if Squarefree n then n.totient else 0 := by
  induction fuel generalizing n with
  | zero => simp at hf; omega
  | succ fuel ih =>
    change (bif Nat.beq n 1 then 1 else
      bif Nat.beq (n / factor n % factor n) 0 then 0
      else (factor n - 1) * denom fuel (n / factor n)) = _
    simp only [Bool.cond_eq_ite, Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero]
    by_cases h1 : n = 1
    · simp [h1]
    rw [ite_eq_right h1]
    obtain ⟨hp, hd⟩ := factor_spec (by omega : 1 < n) hle
    let p := factor n
    let m := n / p
    have he : p*m = n := Nat.mul_div_cancel' hd
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hm' : m < 2^fuel := by
      rw [pow_succ] at hf
      exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (hf.trans_le (Nat.mul_le_mul_left _ hp.two_le))
    have hsq : Squarefree n ↔ ¬p ∣ m ∧ Squarefree m := by
      calc
        Squarefree n ↔ Squarefree (p*m) := by rw [he]
        _ ↔ _ := by rw [Nat.squarefree_mul_iff, hp.coprime_iff_not_dvd, and_iff_right hp.squarefree]
    simp only [hsq]
    by_cases h : p ∣ m
    · rw [ite_eq_left h, ite_eq_right (show ¬(¬p ∣ m ∧ Squarefree m) from fun hs => hs.1 h)]
    · have ht : n.totient = (p-1) * m.totient := by
        rw [← Nat.totient_prime hp, ← Nat.totient_mul (hp.coprime_iff_not_dvd.mpr h), he]
      rw [ite_eq_right h, ih m hm ((Nat.div_le_self _ _).trans hle) hm', ht]
      simp [h, mul_ite]
      rfl

private theorem support_eq (N : ℕ) :
    support (N+1) (N+1) = (range (N+1)).filter Squarefree := by
  ext d
  rw [mem_support, mem_filter, mem_range]
  constructor
  · exact fun h => ⟨by exact_mod_cast h.1, h.2.1⟩
  · rintro ⟨hd, hs⟩
    have hR : (d : ℝ) < N+1 := by exact_mod_cast hd
    refine ⟨hR, hs, fun p hp => lt_of_le_of_lt ?_ hR⟩
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) (Nat.dvd_of_mem_primeFactors hp)

end GramTable

open GramTable

/-- The strict support at N+1 counts exactly the squarefree integers through N. -/
theorem gramScaled_eq (Q N : ℕ) (hN : N ≤ 2^18) :
    gramScaled Q N = ∑ d ∈ support (N+1) (N+1), Q / d.totient := by
  rw [gramScaled, tree_eq, support_eq, sum_filter]
  induction N with
  | zero =>
    change 0 = _
    simp [not_squarefree_zero]
  | succ n ih =>
    change gramBlock Q 0 n + Q / denom 19 (0+(n+1)) = _
    rw [Nat.zero_add, denom_eq 19 _ (by omega) (by omega) (by omega),
      sum_range_succ, ih (by omega)]
    split <;> simp

/-- Two-sided enclosure with at most one unit of rounding per integer. -/
theorem gramScaled_bounds {Q N : ℕ} (hQ : 0 < Q) (hN : N ≤ 2^18) :
    (gramScaled Q N : ℝ) / Q ≤ gram (support (N+1) (N+1)) ∧
    gram (support (N+1) (N+1)) ≤ ((gramScaled Q N : ℝ) + N) / Q := by
  let D := support (N+1) (N+1)
  have hc : D.card ≤ N := by
    have hsub : D ⊆ (range (N+1)).erase 0 := by
      unfold D
      rw [support_eq]
      intro d hd
      exact mem_erase.mpr ⟨(mem_filter.mp hd).2.ne_zero, (mem_filter.mp hd).1⟩
    exact (card_le_card hsub).trans (by simp)
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hp (d : ℕ) (hd : d ∈ D) : 0 < d.totient :=
    Nat.totient_pos.mpr (Nat.pos_of_ne_zero (support_squarefree d hd).ne_zero)
  rw [div_le_iff₀ hq, le_div_iff₀ hq, gramScaled_eq Q N hN, Nat.cast_sum, gram,
    sum_mul]
  constructor
  · refine sum_le_sum fun d hd => ?_
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by exact_mod_cast hp d hd : (0 : ℝ) < d.totient)]
    exact_mod_cast Nat.div_mul_le_self Q d.totient
  · calc
      _ ≤ ∑ d ∈ D, (((Q / d.totient : ℕ) : ℝ) + 1) := by
        refine sum_le_sum fun d hd => ?_
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (by exact_mod_cast hp d hd : (0 : ℝ) < d.totient)]
        exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ Q (hp d hd)).le :
          Q ≤ (Q / d.totient + 1) * d.totient)
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
        exact add_le_add le_rfl (by exact_mod_cast hc)

theorem gram_full_mono {R S : ℝ} (h : R ≤ S) :
    gram (support R R) ≤ gram (support S S) := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro d hd
  obtain ⟨hR, hs, hz⟩ := mem_support.mp hd
  exact mem_support.mpr ⟨hR.trans_le h, hs, fun p hp => (hz p hp).trans_le h⟩

theorem gramScaled_lower {Q N : ℕ} {R : ℝ} (hQ : 0 < Q) (hN : N ≤ 2^18)
    (hR : (N : ℝ) + 1 ≤ R) : (gramScaled Q N : ℝ) / Q ≤ gram (support R R) :=
  (gramScaled_bounds hQ hN).1.trans (gram_full_mono hR)

theorem gramScaled_upper {Q N : ℕ} {R : ℝ} (hQ : 0 < Q) (hN : N ≤ 2^18)
    (hR : R ≤ (N : ℝ) + 1) : gram (support R R) ≤ ((gramScaled Q N : ℝ) + N) / Q :=
  (gram_full_mono hR).trans (gramScaled_bounds hQ hN).2

end Legendre.P2.Selberg
