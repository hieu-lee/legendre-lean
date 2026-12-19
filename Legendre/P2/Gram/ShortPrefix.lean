-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G13/ShortPrefix.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Gram.G2a
import Mathlib.NumberTheory.Harmonic.Bounds

/-! S1 SINGLETON (1), a shorter finite totient certificate. Sieve the
harmonic sum by the primes through 5 with an O(1/x) remainder. On a
larger prime use the upper bound at the strictly smaller cofactor radius.
The correction through 64 is rational; the rest telescopes. -/
noncomputable section
open Finset Real Legendre.P2.Gram
namespace Legendre.P2.Gram

private theorem mass_mono_radius (n : ℕ) : Monotone (mass (Nat.primesLE n)) := by
  intro x y hxy
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.ceil_mono hxy))
  intro i _ _
  apply mul_nonneg (by positivity) (prod_nonneg ?_)
  intro p hp
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
  have hi : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
  unfold primeWeight
  split_ifs <;> positivity

private theorem mass_mono_primes (x : ℝ) (hx : 0 < x) :
    Monotone (fun n => mass (Nat.primesLE n) x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Nat.primesLE_succ]
  split_ifs with hp
  · rw [mass_insert (fun _ => Nat.prime_of_mem_primesLE) hp (Nat.notMem_primesLE _)]
    have hp1 : (1 : ℝ) < (n+1 : ℕ) := by exact_mod_cast hp.one_lt
    have hden : (↑(n+1 : ℕ) : ℝ) ≤ (↑(n+1 : ℕ) : ℝ)^2 := by
      nlinarith only [hp1, sq_nonneg ((↑(n+1 : ℕ) : ℝ)-1)]
    have hrad := mass_mono_radius n (div_le_div_of_nonneg_left hx.le (by positivity) hden)
    exact le_add_of_nonneg_right (mul_nonneg (by unfold kernel; positivity) (sub_nonneg.mpr hrad))
  · rfl

private theorem empty_index (x : ℝ) (hx : 0 < x) :
    ∃ m : ℕ, ⌈x⌉₊ = m+1 ∧ (m : ℝ) < x ∧ x ≤ (m : ℝ) + 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hx).ne'
  exact ⟨m, hm, Nat.lt_ceil.mp (by omega), by simpa [hm] using Nat.le_ceil x⟩

private theorem mass_log_le (n : ℕ) (x : ℝ) (hx : 0 < x) :
    log x ≤ mass (Nat.primesLE n) x := by
  obtain ⟨m,hm,_,hxm⟩ := empty_index x hx
  apply le_trans _ (mass_mono_primes x hx (Nat.zero_le n))
  change log x ≤ mass (Nat.primesLE 0) x
  rw [Nat.primesLE_zero, empty_mass m x hm]
  exact (log_le_log hx hxm).trans (by simpa using log_add_one_le_harmonic m)

private theorem empty_recip_error (x : ℝ) (hx : 0 < x) :
    |mass ∅ x - log x - eulerMascheroniConstant| ≤ 2 / x := by
  obtain ⟨m, hm, hmx, hxm⟩ := empty_index x hx
  rw [empty_mass m x hm]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp at hxm ⊢
    have hlog := log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [log_inv] at hlog
    have hx1 := (one_le_inv₀ hx).2 hxm
    rw [div_eq_mul_inv]
    exact abs_le.mpr ⟨by linarith [log_nonpos hx.le hxm, eulerMascheroniConstant_lt_two_thirds],
      by linarith [one_half_lt_eulerMascheroniConstant]⟩
  · have hm' : 0 < (m : ℝ) := by exact_mod_cast hm0
    have hγl := eulerMascheroniSeq_lt_eulerMascheroniConstant m
    have hγu := eulerMascheroniConstant_lt_eulerMascheroniSeq' m
    simp only [eulerMascheroniSeq, eulerMascheroniSeq', ite_eq_right hm0.ne'] at hγl hγu
    have hl := log_le_sub_one_of_pos (div_pos (show 0 < (m : ℝ)+1 by positivity) hm')
    rw [log_div (by positivity) hm'.ne'] at hl
    have hr : ((m : ℝ)+1)/m - 1 = 1/m := by field_simp; ring
    rw [hr] at hl
    have h1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm0
    have h2 : (1 : ℝ)/m ≤ 2/x := (div_le_div_iff₀ hm' hx).2 (by linarith)
    exact abs_le.mpr ⟨by linarith [log_le_log hx hxm], by linarith [log_le_log hm' hmx.le]⟩

private def recipMoment (s : Finset ℕ) : ℝ :=
  2 * ∏ p ∈ s, (1 + kernel p * ((p : ℝ)+(p : ℝ)^2))

private theorem mass_recip_error (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (x : ℝ) (hx : 0 < x) :
    |mass s x - log x - center s| ≤ recipMoment s / x := by
  induction s using Finset.induction_on generalizing x with
  | empty => simpa [center, recipMoment] using empty_recip_error x hx
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self p s)
    have hs' := fun q hq => hs q (mem_insert_of_mem hq)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hk : 0 ≤ kernel p := by unfold kernel; positivity
    let E (u : ℝ) := mass s u - log u - center s
    have heq : mass (insert p s) x - log x - center (insert p s) =
        E x + kernel p * (E (x/p) - E (x/((p:ℝ)^2))) := by
      rw [mass_insert hs' hp hps, show center (insert p s) = center s + kernel p * log p by
        simp [center, sum_insert, hps, add_left_comm, add_comm]]
      simp only [E, log_div hx.ne' hp0.ne', log_div hx.ne' (pow_pos hp0 2).ne', log_pow]
      push_cast
      ring
    rw [heq]
    calc
      _ ≤ |E x| + kernel p * (|E (x/p)| + |E (x/((p:ℝ)^2))|) := by
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_of_nonneg hk]
        gcongr
        exact abs_sub _ _
      _ ≤ recipMoment s / x + kernel p * (recipMoment s / (x/p) +
            recipMoment s / (x/((p:ℝ)^2))) :=
        add_le_add (ih hs' x hx) (mul_le_mul_of_nonneg_left
          (add_le_add (ih hs' _ (div_pos hx hp0)) (ih hs' _ (div_pos hx (pow_pos hp0 2)))) hk)
      _ = _ := by
        simp only [recipMoment, prod_insert hps]
        field_simp

private theorem small_prime_moment : recipMoment (Nat.primesLE 5) ≤ 60 := by
  have h : Nat.primesLE 5 = {2,3,5} := by decide
  rw [h]
  norm_num [recipMoment, kernel]

private def correction (n : ℕ) := ∑ p ∈ n.primesLE, if 5 < p then kernel p else 0

private theorem correction_step (n : ℕ) (hn : 5 ≤ n) :
    correction (n+1) = correction n + (if (n+1).Prime then kernel (n+1) else 0) := by
  simp only [correction, Nat.primesLE_succ]
  split_ifs with hp
  · rw [sum_insert (Nat.notMem_primesLE _), ite_eq_left (by omega)]
    exact add_comm _ _
  · simp

private theorem correction_bound (n : ℕ) (hn : 64 ≤ n) : correction n ≤ 0.07 := by
  have hb : correction 64 + 1/64 ≤ 0.07 := by
    have hp : Nat.primesLE 64 = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} := by decide
    unfold correction
    rw [hp]
    norm_num [kernel]
  have H : correction n + 1/(n:ℝ) ≤ 0.07 := by
    induction n, hn using Nat.le_induction with
    | base => exact hb
    | succ n hn ih =>
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hκ : kernel (n+1) = 1/(n:ℝ) - 1/((n:ℝ)+1) := by
        simp only [kernel, Nat.cast_add_one, add_sub_cancel_right]
        field_simp
        ring
      have hκ0 : 0 ≤ kernel (n+1) := by
        rw [kernel, Nat.cast_add_one, add_sub_cancel_right]
        positivity
      rw [correction_step n (by omega), Nat.cast_add_one]
      split_ifs <;> linarith only [ih, hκ, hκ0]
  linarith [show (0:ℝ) ≤ 1/n by positivity]

private theorem mass_small_radius (n : ℕ) (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    mass (Nat.primesLE n) x = 0 := by
  have hm : ⌈x⌉₊ = 1 := le_antisymm (Nat.ceil_le.mpr (by simpa using hx1)) (Nat.ceil_pos.mpr hx)
  simp [mass, hm, coeff]

private theorem upper_all_sieves {R : ℝ} (hR : 0 < R)
    (prev : ∀ p : ℕ, p.Prime → 1 < R/p → ∀ n : ℕ,
      mass (Nat.primesLE n) (R/p) ≤ log (R/p) + 1.48) (n : ℕ) (hn : 5 ≤ n) :
    mass (Nat.primesLE n) R ≤ log R + center (Nat.primesLE n) +
      60/R + 1.48 * correction n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := (abs_le.mp (mass_recip_error (Nat.primesLE 5)
      (fun _ => Nat.prime_of_mem_primesLE) R hR)).2
    have hb := div_le_div_of_nonneg_right small_prime_moment hR.le
    have hz : correction 5 = 0 := by
      unfold correction
      exact sum_eq_zero fun p hp => ite_eq_right (not_lt.mpr (Nat.le_of_mem_primesLE hp))
    rw [hz]
    linarith
  | succ n hn ih =>
    let z : ℝ := n+1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hz : 0 < z := by dsimp [z]; positivity
    have hk : 0 ≤ kernel (n+1) := by
      rw [kernel, Nat.cast_add_one, add_sub_cancel_right]
      positivity
    rw [Nat.primesLE_succ, correction_step n hn]
    split_ifs with hp
    · rw [mass_insert (fun _ => Nat.prime_of_mem_primesLE) hp (Nat.notMem_primesLE _),
        show center (insert (n+1) (Nat.primesLE n)) =
          center (Nat.primesLE n) + kernel (n+1) * log z by
            simp [center,z,sum_insert,Nat.notMem_primesLE,add_comm,add_left_comm]]
      have hb : mass (Nat.primesLE n) (R/z) - mass (Nat.primesLE n) (R/z^2) ≤ log z+1.48 := by
        by_cases h : 1 < R/z
        · have hu := prev (n+1) hp (by simpa [z] using h) n
          have hl := mass_log_le n (R/z^2) (div_pos hR (sq_pos_of_pos hz))
          push_cast at hu
          change mass (Nat.primesLE n) (R/z) ≤ log (R/z)+1.48 at hu
          rw [log_div hR.ne' hz.ne'] at hu
          rw [log_div hR.ne' (sq_pos_of_pos hz).ne', log_pow] at hl
          push_cast at hl
          linarith
        · have hz1 : 1 ≤ z := by dsimp [z]; linarith
          rw [mass_small_radius _ _ (div_pos hR hz) (le_of_not_gt h),
            mass_small_radius _ _ (div_pos hR (sq_pos_of_pos hz))
              ((div_le_div_of_nonneg_left hR.le hz (by nlinarith)).trans (le_of_not_gt h))]
          linarith [log_nonneg hz1]
      have hb' := mul_le_mul_of_nonneg_left hb hk
      push_cast
      change mass (Nat.primesLE n) R + kernel (n+1) *
        (mass (Nat.primesLE n) (R/z) - mass (Nat.primesLE n) (R/z^2)) ≤
        log R + (center (Nat.primesLE n) + kernel (n+1)*log z) +
          60/R + 1.48 * (correction n + kernel (n+1))
      linarith only [ih,hb']
    · simpa using ih

/-- A finite upper certificate through 2048 suffices for every radius.
The finite-center bound is used at a cutoff covering both R and 8000. -/
theorem extend_gram_prefix
    (hc : ∀ N : ℕ, 8000 ≤ N → eulerCenter N ≤ 1.334)
    (hsmall : ∀ R : ℝ, 1 ≤ R → R ≤ 2048 → gram (gramSupport R R) ≤ log R + 1.48)
    (R : ℝ) (h : 1 ≤ R) : gram (gramSupport R R) ≤ log R + 1.48 := by
  suffices H : ∀ k : ℕ, ∀ x : ℝ, 1 ≤ x → ⌈x⌉₊ ≤ k →
      ∀ n : ℕ, mass (Nat.primesLE n) x ≤ log x+1.48 by
    rw [← mass_full R ⌈R⌉₊ (Nat.le_ceil R)]
    exact H _ _ h le_rfl _
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx hxk n
    have hx0 := zero_lt_one.trans_le hx
    let N := max (max 8000 ⌈x⌉₊) n
    have hn : n ≤ N := le_max_right _ _
    have hN : 8000 ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hxN : x ≤ (N : ℝ) :=
      (Nat.le_ceil x).trans (by exact_mod_cast (le_max_right 8000 ⌈x⌉₊).trans (le_max_left _ n))
    apply (mass_mono_primes x hx0 hn).trans
    change mass (Nat.primesLE N) x ≤ log x + 1.48
    by_cases hxs : x ≤ 2048
    · rw [mass_full x N hxN]
      exact hsmall x hx hxs
    · have hab : 2048 < x := lt_of_not_ge hxs
      have H := upper_all_sieves hx0 (fun p hp hpx m => ?_) N (by omega)
      · have hcost : 60/x ≤ 60/2048 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hab.le
        have hcenter := hc N hN
        change center (Nat.primesLE N) ≤ 1.334 at hcenter
        have hpay := correction_bound N (by omega)
        linarith only [H,hcost,hcenter,hpay]
      · have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hk : 2 ≤ k := by
          have := (Nat.le_ceil x).trans (show (⌈x⌉₊ : ℝ) ≤ k by exact_mod_cast hxk)
          exact_mod_cast (show (2:ℝ) ≤ k by linarith)
        have hxk' : x ≤ (k : ℝ) :=
          (Nat.le_ceil x).trans (by exact_mod_cast hxk)
        have hj : ⌈x / p⌉₊ ≤ k-1 := Nat.ceil_le.mpr (by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          apply (div_le_iff₀ (by positivity)).mpr
          have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith [mul_nonneg (by linarith : 0 ≤ (k:ℝ)-1) (sub_nonneg.mpr hp2)])
        exact ih (k-1) (by omega) (x/p) hpx.le hj m

end Legendre.P2.Gram
