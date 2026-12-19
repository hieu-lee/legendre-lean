-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G13/G2a.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Gram.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds

/-! G2a, S1 SINGLETON §(1). A finite Euler sieve acting on the strictly
truncated harmonic sum. Its constant and error require only finite products. -/
noncomputable section
open Finset Real Legendre.P2.Gram
namespace Legendre.P2.Gram

def kernel (p : ℕ) : ℝ := ((p : ℝ) * (p - 1))⁻¹

def center (s : Finset ℕ) : ℝ :=
  eulerMascheroniConstant + ∑ p ∈ s, kernel p * log p

def moment (s : Finset ℕ) : ℝ :=
  (3 / exp 1) * ∏ p ∈ s, (1 + kernel p *
    ((p : ℝ) ^ (1/3 : ℝ) + ((p : ℝ)^2) ^ (1/3 : ℝ)))

/-- The center after sieving by every prime through N, inclusive. -/
def eulerCenter (N : ℕ) : ℝ := center (Nat.primesLE N)

/-- The absolute-error multiplier after the same finite sieve. -/
def eulerError (N : ℕ) : ℝ := moment (Nat.primesLE N)

def primeWeight (p n : ℕ) : ℝ :=
  if p*p ∣ n then 0 else if p ∣ n then (1 - (p : ℝ)⁻¹)⁻¹ else 1

def coeff (s : Finset ℕ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∏ p ∈ s, primeWeight p n

def mass (s : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ range ⌈x⌉₊, coeff s n

theorem empty_mass (m : ℕ) (x : ℝ) (hm : ⌈x⌉₊ = m+1) :
    mass ∅ x = (harmonic m : ℝ) := by
  simp [mass, hm, sum_range_succ', coeff, harmonic]

private theorem harmonic_error (x : ℝ) (hx : 0 < x) :
    |mass ∅ x - log x - eulerMascheroniConstant| ≤
      (3 / exp 1) * x ^ (-(1/3 : ℝ)) := by
  have hthree : 1 ≤ 3 / exp 1 := (le_div_iff₀ (exp_pos _)).2 (by linarith [exp_one_lt_three])
  have hg := one_half_lt_eulerMascheroniConstant
  have hg' := eulerMascheroniConstant_lt_two_thirds
  by_cases hx1 : x ≤ 1
  · have he : ⌈x⌉₊ = 1 := le_antisymm (Nat.ceil_le.mpr (by simpa using hx1))
        (Nat.ceil_pos.mpr hx)
    rw [empty_mass 0 x he, harmonic_zero, Rat.cast_zero, zero_sub,
      rpow_def_of_pos hx]
    set v := -log x
    have hv : 0 ≤ v := neg_nonneg.mpr (log_nonpos hx.le hx1)
    have hid : log x * -(1 / 3 : ℝ) = v/3 := by dsimp [v]; ring
    rw [hid]
    have ht := add_one_le_exp (v / 3 - 1)
    rw [exp_sub] at ht
    have hbig : v ≤ (3 / exp 1) * exp (v / 3) := calc
      v ≤ 3 * (exp (v/3) / exp 1) := by linarith only [ht]
      _ = _ := by ring
    have hsmall : 1 ≤ (3 / exp 1) * exp (v/3) :=
      one_le_mul_of_one_le_of_one_le hthree ((one_le_exp_iff).2 (by positivity))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hx1' := lt_of_not_ge hx1
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hx).ne'
    have hm0 : m ≠ 0 := by
      rintro rfl
      have hx' := Nat.le_ceil x
      rw [hm] at hx'
      norm_num at hx'
      linarith
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hmx : (m : ℝ) < x := Nat.lt_ceil.mp (by omega)
    have hxm : x ≤ (m : ℝ) + 1 := by simpa [hm] using Nat.le_ceil x
    have hγlo := eulerMascheroniSeq_lt_eulerMascheroniConstant m
    have hγhi := eulerMascheroniConstant_lt_eulerMascheroniSeq' m
    simp only [eulerMascheroniSeq, eulerMascheroniSeq', ite_eq_right hm0] at hγlo hγhi
    have hh : |mass ∅ x - log x - eulerMascheroniConstant| ≤ log (1 + (m : ℝ)⁻¹) := by
      rw [empty_mass m x hm]
      have heq : 1 + (m : ℝ)⁻¹ = ((m : ℝ) + 1) / m := by field_simp
      rw [heq, log_div (by positivity) hmpos.ne']
      exact abs_le.mpr ⟨by linarith [log_le_log hx hxm],
        by linarith [log_le_log hmpos hmx.le]⟩
    suffices hb : log (1 + (m : ℝ)⁻¹) * x ^ (1/3 : ℝ) ≤ 1 by
      rw [rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hx _)]
      exact (mul_le_mul_of_nonneg_right hh (rpow_nonneg hx.le _)).trans (hb.trans hthree)
    by_cases hm1 : m = 1
    · subst m
      norm_num at hxm ⊢
      have ht : x ^ (1/3 : ℝ) ≤ 4/3 := by
        calc
          _ ≤ ((4/3 : ℝ)^3) ^ (1/3 : ℝ) := rpow_le_rpow hx.le (by linarith) (by norm_num)
          _ = _ := by rw [← rpow_natCast, ← rpow_mul (by norm_num : (0:ℝ) ≤ 4/3)]; norm_num
      have := mul_le_mul_of_nonneg_right (show log 2 ≤ 3/4 by linarith [log_two_lt_d9])
          (rpow_nonneg hx.le (1/3 : ℝ))
      linarith
    · have hm2 : 2 ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
      have ht : x ^ (1/3 : ℝ) ≤ m := by
        calc
          _ ≤ ((m : ℝ)^3) ^ (1/3 : ℝ) := rpow_le_rpow hx.le
            (by nlinarith [sq_nonneg ((m : ℝ) - 1), mul_nonneg (sq_nonneg (m : ℝ)) (sub_nonneg.mpr hm2)]) (by norm_num)
          _ = _ := by rw [← rpow_natCast, ← rpow_mul hmpos.le]; norm_num
      calc
        _ ≤ (m : ℝ)⁻¹ * x ^ (1/3 : ℝ) := mul_le_mul_of_nonneg_right
          (by linarith [log_le_sub_one_of_pos (show 0 < 1 + (m : ℝ)⁻¹ by positivity)])
          (rpow_nonneg hx.le _)
        _ ≤ (m : ℝ)⁻¹ * m := mul_le_mul_of_nonneg_left ht (by positivity)
        _ = _ := inv_mul_cancel₀ hmpos.ne'

private theorem coeff_mul {s : Finset ℕ} {k : ℕ}
    (h : ∀ q ∈ s, Nat.Coprime q k) (n : ℕ) :
    coeff s (k*n) = (k : ℝ)⁻¹ * coeff s n := by
  have hprod : (∏ q ∈ s, primeWeight q (k*n)) = ∏ q ∈ s, primeWeight q n := by
    apply prod_congr rfl
    intro q hq
    have hc := h q hq
    have hc2 : Nat.Coprime (q*q) k := by simpa [pow_two] using hc.pow_left 2
    simp only [primeWeight, hc.dvd_mul_left, hc2.dvd_mul_left]
  simp only [coeff, Nat.cast_mul, mul_inv_rev, hprod]
  ring

private theorem sum_multiples {s : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (h : ∀ q ∈ s, Nat.Coprime q k) (x : ℝ) :
    ∑ n ∈ (range ⌈x⌉₊).filter (k ∣ ·), coeff s n = (k : ℝ)⁻¹ * mass s (x/k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hmem (n : ℕ) : k*n < ⌈x⌉₊ ↔ n < ⌈x/k⌉₊ := by
    rw [Nat.lt_ceil, Nat.lt_ceil, lt_div_iff₀ hk', Nat.cast_mul, mul_comm]
  unfold mass
  rw [mul_sum]
  symm
  apply sum_nbij' (k * ·) (· / k)
  · intro n hn
    exact mem_filter.mpr ⟨mem_range.mpr ((hmem _).mpr (mem_range.mp hn)), dvd_mul_right _ _⟩
  · intro n hn
    obtain ⟨hn, m, rfl⟩ := mem_filter.mp hn
    rw [Nat.mul_div_cancel_left _ hk]
    exact mem_range.mpr ((hmem _).mp (mem_range.mp hn))
  · intro n _
    exact Nat.mul_div_cancel_left _ hk
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · exact fun n _ => (coeff_mul h n).symm

theorem mass_insert {s : Finset ℕ} {p : ℕ} (hs : ∀ q ∈ s, Nat.Prime q)
    (hp : p.Prime) (hps : p ∉ s) (x : ℝ) :
    mass (insert p s) x = mass s x +
      kernel p * (mass s (x/p) - mass s (x/((p:ℝ)^2))) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hm : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
  have hcp : ∀ q ∈ s, Nat.Coprime q p := fun q hq =>
    (Nat.coprime_primes (hs q hq) hp).mpr (fun he => hps (he ▸ hq))
  have hcp2 : ∀ q ∈ s, Nat.Coprime q (p*p) := fun q hq => by
    simpa [pow_two] using (hcp q hq).pow_right 2
  have hcoeff (n : ℕ) :
      coeff (insert p s) n = coeff s n +
        (p-1 : ℝ)⁻¹ * (if p ∣ n then coeff s n else 0) -
        (p/(p-1) : ℝ) * (if p*p ∣ n then coeff s n else 0) := by
    have he : coeff (insert p s) n = primeWeight p n * coeff s n := by
      simp only [coeff, prod_insert hps]
      ring
    rw [he]
    by_cases hpp : p*p ∣ n
    · have hd : p ∣ n := (dvd_mul_right p p).trans hpp
      simp only [primeWeight, ite_eq_left hpp, ite_eq_left hd, zero_mul]
      field_simp
      ring
    · by_cases hd : p ∣ n
      · simp only [primeWeight, ite_eq_right hpp, ite_eq_left hd, mul_zero, sub_zero]
        field_simp
        ring
      · simp [primeWeight, hpp, hd]
  change (∑ n ∈ range ⌈x⌉₊, coeff (insert p s) n) = _
  simp_rw [hcoeff]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← sum_filter, ← sum_filter, sum_multiples hp.pos hcp,
    sum_multiples (Nat.mul_pos hp.pos hp.pos) hcp2, Nat.cast_mul, ← pow_two]
  rw [show (∑ n ∈ range ⌈x⌉₊, coeff s n) = mass s x from rfl]
  unfold kernel
  field_simp
  ring

private theorem mass_error (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (x : ℝ) (hx : 0 < x) :
    |mass s x - log x - center s| ≤ moment s * x ^ (-(1/3 : ℝ)) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simpa [center, moment] using harmonic_error x hx
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self p s)
    have hs' := fun q hq => hs q (mem_insert_of_mem hq)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hk : 0 ≤ kernel p := inv_nonneg.mpr (mul_nonneg hp0.le (sub_nonneg.mpr hp1.le))
    let E (z : ℝ) := mass s z - log z - center s
    have hrec : mass (insert p s) x - log x - center (insert p s) =
        E x + kernel p * (E (x/p) - E (x/((p:ℝ)^2))) := by
      rw [mass_insert hs' hp hps, show center (insert p s) = center s + kernel p * log p by
        simp [center, sum_insert, hps, add_left_comm, add_comm]]
      simp only [E, log_div hx.ne' hp0.ne', log_div hx.ne' (pow_pos hp0 2).ne', log_pow]
      push_cast
      ring
    have hscale (v : ℝ) (hv : 0 < v) :
        (x/v) ^ (-(1/3 : ℝ)) = x ^ (-(1/3 : ℝ)) * v ^ (1/3 : ℝ) := by
      rw [div_rpow hx.le hv.le, rpow_neg hv.le, div_inv_eq_mul]
    rw [hrec]
    calc
      _ ≤ |E x| + kernel p * (|E (x/p)| + |E (x/((p:ℝ)^2))|) := by
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_of_nonneg hk]
        gcongr
        exact abs_sub _ _
      _ ≤ moment s * x ^ (-(1/3 : ℝ)) + kernel p * (
          moment s * (x/p) ^ (-(1/3 : ℝ)) +
          moment s * (x/((p:ℝ)^2)) ^ (-(1/3 : ℝ))) := by
        exact add_le_add (ih hs' x hx) (mul_le_mul_of_nonneg_left
          (add_le_add (ih hs' _ (div_pos hx hp0)) (ih hs' _ (div_pos hx (pow_pos hp0 2)))) hk)
      _ = _ := by
        rw [hscale _ hp0, hscale _ (pow_pos hp0 2)]
        simp only [moment, prod_insert hps]
        ring

theorem mass_full (R : ℝ) (N : ℕ) (hN : R ≤ N) :
    mass (Nat.primesLE N) R = gram (gramSupport R R) := by
  classical
  simp only [mass, gram, gramSupport, sum_filter]
  apply sum_congr rfl
  intro n hn
  have hlt := Nat.lt_ceil.mp (mem_range.mp hn)
  have hnN : n ≤ N := by exact_mod_cast hlt.le.trans hN
  have hsub : n.primeFactors ⊆ Nat.primesLE N := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hnN, Nat.prime_of_mem_primeFactors hp⟩
  have hR (p : ℕ) (hp : p ∈ n.primeFactors) : (p : ℝ) < R :=
    lt_of_le_of_lt (by exact_mod_cast Nat.le_of_mem_primeFactors hp) hlt
  by_cases hn0 : n = 0
  · simp [hn0, coeff]
  by_cases hsq : Squarefree n
  · rw [ite_eq_left ⟨Nat.pos_of_ne_zero hn0, hsq, hR⟩]
    have hw (p : ℕ) (hp : p ∈ Nat.primesLE N) :
        primeWeight p n = if p ∈ n.primeFactors then (1 - (p : ℝ)⁻¹)⁻¹ else 1 := by
      have hp' := Nat.prime_of_mem_primesLE hp
      simp [primeWeight, Nat.squarefree_iff_prime_squarefree.mp hsq p hp',
        Nat.mem_primeFactors, hp', hn0]
    have ht : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      simpa using congrArg (fun z : ℚ => (z : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    rw [ht, mul_inv_rev, mul_comm]
    unfold coeff
    congr 1
    rw [← prod_inv_distrib]
    calc
      _ = ∏ p ∈ Nat.primesLE N, (if p ∈ n.primeFactors then (1 - (p : ℝ)⁻¹)⁻¹ else 1) :=
        prod_congr rfl hw
      _ = _ := by
        rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
  · rw [ite_eq_right (fun h => hsq h.2.1)]
    obtain ⟨p, hp, hd⟩ : ∃ p : ℕ, p.Prime ∧ p*p ∣ n := by
      simpa [Nat.squarefree_iff_prime_squarefree] using hsq
    have hpd : p ∣ n := (dvd_mul_right p p).trans hd
    have hpm : p ∈ Nat.primesLE N := hsub (Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0⟩)
    unfold coeff
    apply mul_eq_zero_of_right
    exact prod_eq_zero hpm (by simp [primeWeight, hd])

/-- The finite Euler sieve through any prime bound covering the strict
radius, with its exact center and its absolute error moment. -/
theorem full_gram_euler (R : ℝ) (h : 1 ≤ R) (N : ℕ) (hN : R ≤ N) :
    |gram (gramSupport R R) - Real.log R - eulerCenter N| ≤
      eulerError N * R ^ (-(1/3 : ℝ)) := by
  rw [← mass_full R N hN]
  exact mass_error _ (fun _ => Nat.prime_of_mem_primesLE) R (zero_lt_one.trans_le h)

end Legendre.P2.Gram
