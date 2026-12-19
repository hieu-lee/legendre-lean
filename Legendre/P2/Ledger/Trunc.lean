import Legendre.P2.Selberg.Outer

/-!
# Truncated charges of an outer prime

The charge of an outer prime q on a quotient v pays C_q if v is free of the
primes below the cut m(q), and w(p) for each marked prime p ∈ [z, m(q)) whose
cofactor v/p is q-rough. For any t ∈ [z, m(q)] the marks in [t, m(q)) can be
folded into the unmarked term: if v is t-rough but not m(q)-rough, at most one
mark p ∈ [t, m(q)) has a q-rough cofactor (`mark_unique`), and it costs
w(p) < C_q (`w_lt_of_lt_cut`). So

  charge(v, q) ≤ C_q·I(v, t) + Σ_{p ∈ [z, t), p ∣ v} w(p)·I(v/p, q)

(`charge_le_trunc`). At t = z this is charge(v, q) ≤ C_q·I(v, z), and summed
over an interval it becomes counts sifted by the primes below t and, for each
mark p < t, below q (`sum_charge_le_trunc`).
-/

open Finset
namespace Legendre.P2.Greaves

/-- **Truncated charge.** For t ∈ [z, m(q)]. -/
theorem charge_le_trunc (P : Params) (h : P.Admissible) {v q : ℕ} (hq : q.Prime)
    (hzq : P.z ≤ q) (hqy : (q : ℝ) < P.y) {t : ℝ} (hzt : P.z ≤ t) (htc : t ≤ P.cut q) :
    P.charge v q ≤ P.C q * I v t + ∑ p ∈ factorsBetween v P.z t, P.w p * I (v / p) q := by
  have hsplit : factorsBetween v P.z (P.cut q) =
      factorsBetween v P.z t ∪ factorsBetween v t (P.cut q) := by
    ext p
    simp only [factorsBetween, mem_union, mem_filter]
    constructor
    · rintro ⟨hp, hz, hc⟩
      by_cases hpt : (p : ℝ) < t
      · exact Or.inl ⟨hp, hz, hpt⟩
      · exact Or.inr ⟨hp, not_lt.mp hpt, hc⟩
    · rintro (⟨hp, hz, ht⟩ | ⟨hp, ht, hc⟩)
      · exact ⟨hp, hz, ht.trans_le htc⟩
      · exact ⟨hp, hzt.trans ht, hc⟩
  have hdisj : Disjoint (factorsBetween v P.z t) (factorsBetween v t (P.cut q)) := by
    rw [disjoint_left]
    intro p hp hp'
    exact (not_lt.mpr (mem_filter.mp hp').2.1) (mem_filter.mp hp).2.2
  unfold Params.charge
  rw [hsplit, sum_union hdisj]
  -- it remains to fold the marks in [t, m(q)) into the unmarked term
  suffices key : P.C q * I v (P.cut q) +
      ∑ p ∈ factorsBetween v t (P.cut q), P.w p * I (v / p) q ≤ P.C q * I v t by linarith
  have hC := P.C_nonneg q
  by_cases hrt : Rough v t
  · by_cases hrc : Rough v (P.cut q)
    · -- no prime of v lies in [t, m(q))
      have hempty : factorsBetween v t (P.cut q) = ∅ := by
        ext p
        simp only [factorsBetween, mem_filter, notMem_empty, iff_false, not_and, not_lt]
        exact fun hp _ => hrc p hp
      rw [hempty, sum_empty, add_zero]
      simp only [I, hrc, hrt, ite_true, le_refl]
    · have hI : I v (P.cut q) = 0 := by simp only [I, hrc, ite_false]
      have hIt : I v t = 1 := by simp only [I, hrt, ite_true]
      rw [hI, hIt, mul_zero, zero_add, mul_one]
      -- at most one mark of [t, m(q)) has a q-rough cofactor, and it costs w(p) < C_q
      by_cases hex : ∃ p ∈ factorsBetween v t (P.cut q), Rough (v / p) q
      · obtain ⟨p₀, hp₀, hs₀⟩ := hex
        have hmem : ∀ p ∈ factorsBetween v t (P.cut q), p ∈ factorsBetween v P.z (P.cut q) :=
          fun p hp => by rw [hsplit]; exact mem_union_right _ hp
        rw [sum_eq_single p₀]
        · have hpr : p₀.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp₀).1
          have hzp : P.z ≤ p₀ := hzt.trans (mem_filter.mp hp₀).2.1
          have hw := w_lt_of_lt_cut P h hpr hzp (mem_filter.mp hp₀).2.2 hq hqy le_rfl
          simp only [I, hs₀, ite_true, mul_one]
          exact hw.le
        · intro p hp hne
          have : ¬ Rough (v / p) q := fun hs =>
            hne (mark_unique P hzq (hmem p hp) (hmem p₀ hp₀) hs)
          simp only [I, this, ite_false, mul_zero]
        · intro h'; exact absurd hp₀ h'
      · simp only [not_exists, not_and] at hex
        refine (sum_nonpos fun p hp => ?_).trans hC
        simp only [I, hex p hp, ite_false, mul_zero, le_refl]
  · -- v has a prime below t, so every cofactor v/p with p ≥ t keeps it
    have hnc : ¬ Rough v (P.cut q) := fun h' => hrt fun p hp => htc.trans (h' p hp)
    have hIc : I v (P.cut q) = 0 := by simp only [I, hnc, ite_false]
    have hIt : I v t = 0 := by simp only [I, hrt, ite_false]
    rw [hIc, hIt, mul_zero, zero_add]
    refine sum_nonpos fun p hp => ?_
    obtain ⟨hpf, htp, -⟩ := mem_filter.mp hp
    unfold Rough at hrt
    simp only [not_forall, not_le, exists_prop] at hrt
    obtain ⟨r, hr, hrt'⟩ := hrt
    have hv0 : v ≠ 0 := (Nat.mem_primeFactors.mp hpf).2.2
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hrr := Nat.prime_of_mem_primeFactors hr
    have hrp : r ≠ p := fun e => by subst e; linarith
    have hrd : r ∣ v / p := by
      have hv : v = p * (v / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hpf)).symm
      have := Nat.dvd_of_mem_primeFactors hr
      rw [hv] at this
      rcases (Nat.Prime.dvd_mul hrr).mp this with hd | hd
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hrr hpr).mp hd) hrp
      · exact hd
    have hq0 : v / p ≠ 0 := by
      intro h0
      have := Nat.div_eq_zero_iff_lt hpr.pos |>.mp h0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) (Nat.dvd_of_mem_primeFactors hpf)) (by omega)
    have hnr : ¬ Rough (v / p) q := fun hs =>
      absurd (hs r (Nat.mem_primeFactors.mpr ⟨hrr, hrd, hq0⟩))
        (not_le.mpr (hrt'.trans_le (htc.trans (P.cut_le hzq))))
    simp only [I, hnr, ite_false, mul_zero, le_refl]

/-- **Truncated charges on an interval.** For t ∈ [z, m(q)], the charges of q on
(A/q, B/q] are at most C_q times the count free of the primes below t, plus
Σ_{z ≤ p < t} w(p) times the count of (A/(qp), B/(qp)] free of the primes below q. -/
theorem sum_charge_le_trunc (P : Params) (h : P.Admissible) {q : ℕ} (hq : q.Prime)
    (hzq : P.z ≤ q) (hqy : (q : ℝ) < P.y) {t : ℝ} (hzt : P.z ≤ t) (htc : t ≤ P.cut q)
    (A B : ℕ) :
    ∑ r ∈ Ioc (A / q) (B / q), P.charge r q ≤
      P.C q * ((Legendre.Rough.sift (primesBelow t) (A / q) (B / q)).card : ℝ)
      + ∑ p ∈ primesIn P.z t,
          P.w p * ((Legendre.Rough.sift (primesBelow q) (A / (q * p)) (B / (q * p))).card : ℝ) := by
  refine (sum_le_sum fun r _ => charge_le_trunc P h hq hzq hqy hzt htc).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_I,
    sum_factors (A / q) (B / q) P.z t (fun p r => P.w p * I r q)]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, sum_I, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

end Legendre.P2.Greaves
