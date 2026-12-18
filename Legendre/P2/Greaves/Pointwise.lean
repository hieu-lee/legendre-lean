-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Greaves/Pointwise.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Greaves.Defs
import Legendre.P2.Greaves.FactorMass

/-! # The corrected pointwise Greaves bound (W1)

This is WEIGHTS §3 with the least-prime square correction used in
ASSEMBLY §1. In the paired case we retain the charges from the first
two prime factors in the nonnegative expansion (3).
-/
namespace Legendre.P2.Greaves
open Finset
noncomputable section

#check (∀ (P : Params) (_ : P.Admissible) {m : ℕ} (_ : 0 < m)
  (_ : (m : ℝ) < P.D ^ P.g) (_ : Rough m P.z),
  P.Hcorr m ≤ P.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0))

private theorem quotient_rough_at_min {n d : ℕ} (hd : d ∣ n) :
    Rough (n / d) n.minFac := by
  intro r hr
  obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  exact_mod_cast Nat.minFac_le_of_dvd hrp.two_le (hrd.trans (Nat.div_dvd_of_dvd hd))

private theorem pair_sum_nonneg (P : Params) (h : P.Admissible) (v q : ℕ) :
    0 ≤ ∑ p ∈ factorsBetween v P.z (P.cut q), P.w p * I (v/p) q := by
  classical
  apply Finset.sum_nonneg
  intro p hp
  exact mul_nonneg (P.w_nonneg h (Finset.mem_filter.mp hp).2.1) (by unfold I; split <;> norm_num)

private theorem single_le_charge (P : Params) (h : P.Admissible) (v q : ℕ) :
    P.C q * I v (P.cut q) ≤ P.charge v q := by
  exact le_add_of_nonneg_right (pair_sum_nonneg P h v q)

theorem charge_nonneg (P : Params) (h : P.Admissible) (v q : ℕ) : 0 ≤ P.charge v q :=
  (mul_nonneg (P.C_nonneg q) (by unfold I; split <;> norm_num)).trans
    (single_le_charge P h v q)

private theorem min_single (P : Params) (h : P.Admissible) {m : ℕ}
    (hp : P.z ≤ m.minFac) : P.C m.minFac ≤ P.charge (m/m.minFac) m.minFac := by
  have hr := quotient_rough_at_min (Nat.minFac_dvd m)
  have hs : Rough (m/m.minFac) (P.cut m.minFac) :=
    fun r hr' => (P.cut_le hp).trans (hr r hr')
  simpa [I, hs] using single_le_charge P h (m / m.minFac) m.minFac

private theorem bad_min_marked (P : Params) {m : ℕ} (hm : 0 < m) (hs : Rough m P.z)
    (hb : P.bad m) : m.minFac ∈ factorsBetween m P.z P.y := by
  obtain ⟨s, hs', _⟩ := hb
  obtain ⟨hf, _, hy⟩ := Finset.mem_filter.mp hs'
  obtain ⟨hsp, hsd, _⟩ := Nat.mem_primeFactors.mp hf
  have hm1 : m ≠ 1 := fun hh => hsp.not_dvd_one (hh ▸ hsd)
  have hp := (Nat.minFac_prime hm1).mem_primeFactors (Nat.minFac_dvd m) hm.ne'
  have hle : (m.minFac : ℝ) ≤ s := by exact_mod_cast Nat.minFac_le_of_dvd hsp.two_le hsd
  exact Finset.mem_filter.mpr ⟨hp, hs _ hp, hle.trans_lt hy⟩

private theorem bad_nonpos (P : Params) (h : P.Admissible) {m : ℕ}
    (hm : 0 < m) (hs : Rough m P.z) (hb : P.bad m) : P.Hcorr m ≤ 0 := by
  classical
  have hp := bad_min_marked P hm hs hb
  have hcharge := (min_single P h (Finset.mem_filter.mp hp).2.1).trans
    (Finset.single_le_sum (s := factorsBetween m P.z P.y)
      (f := fun q => P.charge (m/q) q) (fun q _ => charge_nonneg P h _ _) hp)
  simp [Params.Hcorr, Params.penalty, hs, hb, Params.H, I]
  unfold Params.C at hcharge
  linarith

/-- Presieving contributes zero at the root while all remaining charges
are subtracted. This lets window weights include all integers. -/
theorem hcorr_nonpos_of_not_rough (P : Params) (h : P.Admissible) {m : ℕ}
    (hs : ¬ Rough m P.z) : P.Hcorr m ≤ 0 := by
  classical
  simpa [Params.Hcorr, Params.penalty, Params.H, I, hs] using
    (Finset.sum_nonneg (s := factorsBetween m P.z P.y) (f := fun q => P.charge (m/q) q)
      (fun q _ => charge_nonneg P h _ _))

private theorem mass_le_singles (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m)
    (hs : Rough m P.z) (hb : ¬ P.bad m) :
    (ArithmeticFunction.cardFactors m : ℝ) * P.U - P.t m ≤
      ∑ q ∈ factorsBetween m P.z P.y, P.C q := by
  classical
  rw [Params.t, ← factor_mass m P.D P.U, factorsBetween, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p hp
  have hsingle := hs p hp
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  by_cases hy : (p : ℝ) < P.y
  · rw [ite_eq_left (show P.z ≤ (p : ℝ) ∧ (p : ℝ) < P.y from ⟨hsingle, hy⟩)]
    have hpow : ¬ p ^ 2 ∣ m :=
      fun hd => hb ⟨p, Finset.mem_filter.mpr ⟨hp, hsingle, hy⟩, hd⟩
    have hfac := mt (hpp.pow_dvd_iff_le_factorization hm.ne').mpr hpow
    have hne : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hone : m.factorization p = 1 := by omega
    rw [hone, Nat.cast_one, one_mul]
    have hw := P.w_le_linear p
    unfold Params.C Params.W
    unfold Params.t at hw
    linarith
  · rw [ite_eq_right (fun h' => hy h'.2)]
    have hu : P.U ≤ Real.logb P.D p :=
      (Real.le_logb_iff_rpow_le h.one_lt_D (by exact_mod_cast hpp.pos)).mpr (le_of_not_gt hy)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hu)

private theorem all_singles_nonpos (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m)
    (hend : (m : ℝ) < P.D ^ P.g) (hs : Rough m P.z) (hb : ¬ P.bad m)
    (homega : 2 < ArithmeticFunction.cardFactors m)
    (hall : ∀ q ∈ factorsBetween m P.z P.y, Rough (m/q) (P.cut q)) : P.H m ≤ 0 := by
  have hmass := (mass_le_singles P h hm hs hb).trans <|
    Finset.sum_le_sum fun q hq => by
      simpa [I, hall _ hq] using single_le_charge P h (m/q) q
  have he : P.t m < P.g :=
    (Real.logb_lt_iff_lt_rpow h.one_lt_D (by exact_mod_cast hm)).mpr hend
  have homega' : (3 : ℝ) ≤ ArithmeticFunction.cardFactors m := by exact_mod_cast (show 3 ≤ ArithmeticFunction.cardFactors m by omega)
  have hu : 0 ≤ P.U := h.V_pos.le.trans h.V_lt_U.le
  have ht := mul_le_mul_of_nonneg_right homega' hu
  simp only [Params.H, I, ite_eq_left hs, mul_one]
  unfold Params.W
  linarith [h.g_eq]

private theorem missing_single_nonpos (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m)
    (hs : Rough m P.z) (hb : ¬ P.bad m) {b : ℕ}
    (hbmem : b ∈ factorsBetween m P.z P.y) (hmiss : ¬ Rough (m/b) (P.cut b)) :
    P.H m ≤ 0 := by
  classical
  obtain ⟨hbf, _, hby⟩ := Finset.mem_filter.mp hbmem
  have hbp := Nat.prime_of_mem_primeFactors hbf
  have hbd := Nat.dvd_of_mem_primeFactors hbf
  unfold Rough at hmiss
  push Not at hmiss
  obtain ⟨a, ha, hacut⟩ := hmiss
  have ham : a ∈ m.primeFactors := (Nat.prime_of_mem_primeFactors ha).mem_primeFactors
    ((Nat.dvd_of_mem_primeFactors ha).trans (Nat.div_dvd_of_dvd hbd)) hm.ne'
  obtain ⟨hab, hc⟩ := (P.lt_cut_iff h (hs _ ham) hbp.pos).mp hacut
  let p := m.minFac
  let q := (m/p).minFac
  obtain ⟨(hpf : p ∈ m.primeFactors), (hqf : q ∈ (m/p).primeFactors), hpa, hqb⟩ :=
    first_two_factors ham hbf hab
  have hpd := Nat.dvd_of_mem_primeFactors hpf
  have hqdiv := Nat.dvd_of_mem_primeFactors hqf
  have hqp := Nat.prime_of_mem_primeFactors hqf
  have hqd : q ∣ m := hqdiv.trans (Nat.div_dvd_of_dvd hpd)
  have hqm := hqp.mem_primeFactors hqd hm.ne'
  have hpz := hs p hpf
  have hqz := hs q hqm
  have hpab : (p : ℝ) < b := by exact_mod_cast (hpa.trans_lt hab : p < b)
  have hqbr : (q : ℝ) ≤ b := by exact_mod_cast hqb
  have hpmark : p ∈ factorsBetween m P.z P.y :=
    Finset.mem_filter.mpr ⟨hpf, hpz, hpab.trans hby⟩
  have hqmark : q ∈ factorsBetween m P.z P.y :=
    Finset.mem_filter.mpr ⟨hqm, hqz, hqbr.trans_lt hby⟩
  have hpq : p < q := by
    apply lt_of_le_of_ne (Nat.minFac_le_of_dvd hqp.two_le hqd)
    rintro heq
    exact hb ⟨p, hpmark, by simpa [pow_two, ← heq] using Nat.mul_dvd_of_dvd_div hpd hqdiv⟩
  have hpqD : (p : ℝ)^2 * q < P.D := by
    have hpar : (p : ℝ) ≤ a := by exact_mod_cast hpa
    calc
      (p : ℝ)^2 * q ≤ (a : ℝ)^2 * b := by gcongr
      _ < P.D := hc
  have hpqc := (P.lt_cut_iff h hpz hqp.pos).mpr ⟨hpq, hpqD⟩
  have hprod := Nat.mul_dvd_of_dvd_div hpd hqdiv
  have hpquot : p ∣ m/q := Nat.dvd_div_of_mul_dvd (by simpa [Nat.mul_comm q p] using hprod)
  have hvpos : 0 < m/q := Nat.div_pos (Nat.le_of_dvd hm hqd) hqp.pos
  have hpinner : p ∈ factorsBetween (m/q) P.z (P.cut q) := Finset.mem_filter.mpr
    ⟨(Nat.prime_of_mem_primeFactors hpf).mem_primeFactors hpquot hvpos.ne', hpz, hpqc⟩
  have hrinner : Rough ((m/q)/p) q := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    exact quotient_rough_at_min hqdiv
  have hpterm : P.w p ≤ ∑ r ∈ factorsBetween (m/q) P.z (P.cut q), P.w r * I ((m/q)/r) q := by
    simpa [I, hrinner] using Finset.single_le_sum
      (s := factorsBetween (m/q) P.z (P.cut q)) (f := fun r => P.w r * I ((m/q)/r) q)
      (fun r hr => mul_nonneg (P.w_nonneg h (Finset.mem_filter.mp hr).2.1)
        (by unfold I; split <;> norm_num)) hpinner
  have hqcharge : P.w p ≤ P.charge (m/q) q :=
    hpterm.trans (le_add_of_nonneg_left (mul_nonneg (P.C_nonneg q)
      (by unfold I; split <;> norm_num)))
  have hpcharge : P.C p ≤ P.charge (m/p) p := min_single P h hpz
  have hrest := Finset.single_le_sum
    (s := (factorsBetween m P.z P.y).erase p) (f := fun r => P.charge (m/r) r)
    (fun r _ => charge_nonneg P h _ _) (Finset.mem_erase.mpr ⟨hpq.ne', hqmark⟩)
  have heq := Finset.add_sum_erase (factorsBetween m P.z P.y)
    (fun r => P.charge (m/r) r) hpmark
  simp only [Params.H, I, ite_eq_left hs, mul_one]
  unfold Params.C at hpcharge
  linarith

theorem hcorr_le (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m)
    (hend : (m : ℝ) < P.D ^ P.g) (hs : Rough m P.z) :
    P.Hcorr m ≤ P.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0) := by
  classical
  by_cases hb : P.bad m
  · apply (bad_nonpos P h hm hs hb).trans
    split <;> simp [(P.W_pos h).le]
  simp only [Params.Hcorr, Params.penalty, hb, and_false, ite_false, sub_zero]
  by_cases homega : ArithmeticFunction.cardFactors m ≤ 2
  · simp only [ite_eq_left homega, mul_one, Params.H, I, ite_eq_left hs, sub_le_self_iff]
    exact Finset.sum_nonneg fun q _ => charge_nonneg P h _ _
  · simp only [ite_eq_right homega, mul_zero]
    by_cases hall : ∀ q ∈ factorsBetween m P.z P.y, Rough (m/q) (P.cut q)
    · exact all_singles_nonpos P h hm hend hs hb (by omega) hall
    · push Not at hall
      obtain ⟨b, hbm, hmiss⟩ := hall
      exact missing_single_nonpos P h hm hs hb hbm hmiss

#print axioms hcorr_le
#print axioms hcorr_nonpos_of_not_rough

end
end Legendre.P2.Greaves
