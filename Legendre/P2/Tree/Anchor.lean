import Legendre.P2.Tree.AnchorCertificate
import Legendre.P2.Tree.Euler
import Legendre.ExplicitMertens

/-!
# Odd-prime Euler product bounds for the tree sieve

The lower estimate starts from the integer prefix through `2^20`. The
upper estimate uses finite cells through `2^22`, where the reverse Mertens
error is small enough to continue with Schoenfeld's bound. The strict real
cutoff is represented by the integer `⌈z⌉₊ - 1`, including when `z` is prime.
-/

namespace Legendre.P2.Tree
open Finset Real
open Legendre.ExplicitMertens

private theorem strict_index {z : ℝ} (hz : 0 < z) :
    ∃ n : ℕ, (n : ℝ) < z ∧ z ≤ (n : ℝ) + 1 := by
  have hc : 1 ≤ ⌈z⌉₊ := Nat.lt_ceil.mpr (by simpa using hz)
  refine ⟨⌈z⌉₊ - 1, Nat.lt_ceil.mp (by omega), ?_⟩
  have e : ((⌈z⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈z⌉₊ : ℝ) := by
    rw [Nat.cast_sub hc]
    push_cast
    ring
  rw [e]
  exact Nat.le_ceil z

private theorem prefix_split {y x : ℕ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    Anchor.prefixProduct x = Anchor.prefixProduct y *
      (Legendre.Rough.density ((Legendre.Rough.through x).filter (y < ·)) : ℝ) := by
  unfold Anchor.prefixProduct Legendre.Rough.density
  push_cast
  let S := (range (x + 1)).filter fun p => p.Prime ∧ 3 ≤ p
  change ∏ p ∈ S, (1 - 1 / (p : ℝ)) = _
  rw [← prod_filter_not_mul_prod_filter S (y < ·)]
  congr 1
  · congr 1
    ext p
    simp only [S, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨by omega, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by omega, h2, h3⟩, by omega⟩
  · congr 1
    ext p
    simp only [S, Legendre.Rough.through, mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨⟨by omega, by omega⟩, h2⟩, h4⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨by omega, h3, by omega⟩, h4⟩

private theorem error_lower : err (2^20 : ℝ) + 1 / (2^20 : ℝ) ≤ 0.001852 := by
  have hs : √(2^20 : ℝ) = 1024 := by
    rw [show (2^20 : ℝ) = 1024^2 by norm_num, sqrt_sq (by norm_num)]
  have hπ : 3.14 < π := pi_gt_d2
  unfold err
  rw [hs, log_pow]
  have h : (3 * ((20 : ℝ) * log 2) + 6) / (8 * π * 1024) ≤ 0.001851 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [log_two_lt_d9]
  norm_num at h ⊢
  linarith

private theorem error_upper : err₂ (2^22 : ℝ) ≤ 0.00314 := by
  have hs : √(2^22 : ℝ) = 2048 := by
    rw [show (2^22 : ℝ) = 2048^2 by norm_num, sqrt_sq (by norm_num)]
  have hπ : 3.14 < π := pi_gt_d2
  unfold err₂ err
  rw [hs, log_pow]
  have h : (3 * ((22 : ℝ) * log 2) + 6) / (8 * π * 2048) ≤ 0.001007 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [log_two_lt_d9]
  norm_num at h ⊢
  linarith

private theorem lower_integer (hS : SchoenfeldPsi) {n : ℕ} (hn : 2^20 ≤ n) :
    1.12077 ≤ log (n : ℝ) * Anchor.prefixProduct n := by
  have hn' : (2^20 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < log (n : ℝ) := log_pos (by linarith only [hn', show 1 < (2^20 : ℝ) by norm_num])
  have h := density_lower hS (y := 2^20) (x := n) (by decide) hn
  have hnorm :
      log (2^20 : ℝ) * (1 - err (2^20 : ℝ) - 1 / (2^20 : ℝ)) ≤
        log (n : ℝ) * (Legendre.Rough.density ((Legendre.Rough.through n).filter (2^20 < ·)) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    have he := mul_le_mul_of_nonneg_left h hl.le
    have key : log (n : ℝ) * (log (2^20 : ℝ) / log (n : ℝ) *
        (1 - err (2^20 : ℝ) - 1 / (2^20 : ℝ))) =
        log (2^20 : ℝ) * (1 - err (2^20 : ℝ) - 1 / (2^20 : ℝ)) := by
      field_simp
    rwa [key] at he
  have hlog : 13.862943606 ≤ log (2^20 : ℝ) := by
    rw [log_pow]
    norm_num
    linarith [log_two_gt_d9]
  have hnorm' : 13.862943606 * (1 - 0.001852) ≤
        log (n : ℝ) * (Legendre.Rough.density ((Legendre.Rough.through n).filter (2^20 < ·)) : ℝ) :=
    (mul_le_mul hlog (by linarith only [error_lower]) (by norm_num)
      ((by norm_num : (0 : ℝ) ≤ 13.862943606).trans hlog)).trans hnorm
  calc
    (1.12077 : ℝ) ≤ 0.0809969 * (13.862943606 * (1 - 0.001852)) := by norm_num
    _ ≤ Anchor.prefixProduct (2^20) *
        (log (n : ℝ) * (Legendre.Rough.density ((Legendre.Rough.through n).filter (2^20 < ·)) : ℝ)) :=
      mul_le_mul Anchor.lower_seed hnorm' (by norm_num) (Anchor.prefix_pos _).le
    _ = _ := by rw [prefix_split (by decide : 2 ≤ 2^20) hn]; ring

private theorem upper_real (hS : SchoenfeldPsi) {z : ℝ} (hz : (2 : ℝ)^22 < z) :
    log z * oddDensity z ≤ 1.1266 := by
  obtain ⟨n, hn, hzn⟩ := strict_index (by linarith only [hz, show (0 : ℝ) < 2^22 by norm_num])
  have hn' : (2^22 : ℕ) ≤ n := by
    by_contra h
    have h' : (n : ℝ) + 1 ≤ (2^22 : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge h))
    linarith only [hz, hzn, h']
  have hnR : (2^22 : ℝ) ≤ n := by exact_mod_cast hn'
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast ((by decide : 0 < (2^22 : ℕ)).trans_le hn')
  have hlog2 : 15 ≤ log (2^22 : ℝ) := by rw [log_pow]; norm_num; linarith [log_two_gt_d9]
  have hlogn : 1 ≤ log (n : ℝ) := by linarith [log_le_log (by positivity) hnR]
  have hlogn0 : 0 < log (n : ℝ) := by linarith
  have hd := density_upper hS (y := 2^22) (x := n) (by decide) hn'
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hd
  have hrel : log z ≤ (1 + 1 / (2^22 : ℝ)) * log (n : ℝ) := by
    have hz0 : 0 < z := hn0.trans hn
    have h := log_le_sub_one_of_pos (div_pos hz0 hn0)
    rw [log_div hz0.ne' hn0.ne'] at h
    have hdiv : z / (n : ℝ) - 1 ≤ 1 / (n : ℝ) := by
      have e : z / (n : ℝ) - 1 = (z - n) / n := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hn0.le
    have hdiv' := one_div_le_one_div_of_le (by positivity) hnR
    have hm := mul_le_mul_of_nonneg_left hlogn (show 0 ≤ 1 / (2^22 : ℝ) by positivity)
    linarith
  have herr : 0 ≤ err₂ (2^22 : ℝ) := by
    unfold err₂ err
    have h : 0 ≤ log (2^22 : ℝ) := by linarith
    positivity
  have he : exp (err₂ (2^22 : ℝ)) ≤ 1 / (1 - 0.00314) :=
    (exp_bound_div_one_sub_of_interval herr (error_upper.trans_lt (by norm_num))).trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith only [error_upper]))
  have hlogU : log (2^22 : ℝ) ≤ 15.249238 := by rw [log_pow]; norm_num; linarith [log_two_lt_d9]
  let T : ℝ := (Legendre.Rough.density ((Legendre.Rough.through n).filter (2^22 < ·)) : ℝ)
  have hT0 : 0 ≤ T := by
    unfold T
    exact_mod_cast (Legendre.Rough.density_pos (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2)).le
  have hnT : log (n : ℝ) * T ≤ 15.249238 * (1 / (1 - 0.00314)) := by
    calc
      _ ≤ log (2^22 : ℝ) * exp (err₂ (2^22 : ℝ)) := by
        have he' := mul_le_mul_of_nonneg_left hd hlogn0.le
        have key : log (n : ℝ) * (log (2^22 : ℝ) / log (n : ℝ) * exp (err₂ (2^22 : ℝ))) =
            log (2^22 : ℝ) * exp (err₂ (2^22 : ℝ)) := by
          field_simp
        exact he'.trans (le_of_eq key)
      _ ≤ _ := mul_le_mul hlogU he (exp_pos _).le (by norm_num)
  have hzT : log z * T ≤ (1 + 1 / (2^22 : ℝ)) * (15.249238 * (1 / (1 - 0.00314))) :=
    (mul_le_mul_of_nonneg_right hrel hT0).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hnT (by positivity))
  have hz1 : 1 ≤ z := by linarith only [hz, show (1 : ℝ) ≤ 2^22 by norm_num]
  rw [Anchor.oddDensity_eq_prefix hn hzn, prefix_split (by decide : 2 ≤ 2^22) hn']
  change log z * (Anchor.prefixProduct (2^22) * T) ≤ _
  calc
    _ = Anchor.prefixProduct (2^22) * (log z * T) := by ring
    _ ≤ 0.07363536 * ((1 + 1 / (2^22 : ℝ)) * (15.249238 * (1 / (1 - 0.00314)))) :=
      mul_le_mul Anchor.upper_seed hzT (mul_nonneg (log_nonneg hz1) hT0) (by norm_num)
    _ ≤ _ := by norm_num

private theorem oddDensity_upper (hS : SchoenfeldPsi) {z : ℝ} (hz : 2 < z) :
    log z * oddDensity z ≤ 1.1266 := by
  rcases le_or_gt z ((2 : ℝ)^22) with hf | ht
  · exact Anchor.finite_upper hz hf
  · exact upper_real hS ht

/-- Upper anchor at every odd prime, with the prime itself excluded. -/
theorem oddDensity_prime_upper (hS : SchoenfeldPsi) (p : ℕ) (_ : p.Prime) (hp : 3 ≤ p) :
    log (p : ℝ) * oddDensity p ≤ 1.1266 :=
  oddDensity_upper hS (by exact_mod_cast (show 2 < p by omega))

/-- The two-sided odd-prime Euler product anchor above log cutoff 14. -/
theorem oddDensity_bounds (hS : SchoenfeldPsi) (z : ℝ) (hz : 0 < z) (hl : 14 ≤ log z) :
    1.12077 ≤ log z * oddDensity z ∧ log z * oddDensity z ≤ 1.1266 := by
  have hzbig : (2^20 : ℝ) < z := by
    by_contra! h
    have := log_le_log hz h
    rw [log_pow] at this
    norm_num at this
    linarith [log_two_lt_d9]
  obtain ⟨n, hn, hzn⟩ := strict_index hz
  have hN : 2^20 ≤ n := by
    by_contra h
    have h' : (n : ℝ) + 1 ≤ (2^20 : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge h))
    linarith only [hzbig, hzn, h']
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast ((by decide : 0 < (2^20 : ℕ)).trans_le hN)
  refine ⟨?_, oddDensity_upper hS (by linarith only [hzbig, show 2 < (2^20 : ℝ) by norm_num])⟩
  rw [Anchor.oddDensity_eq_prefix hn hzn]
  exact (lower_integer hS hN).trans
    (mul_le_mul_of_nonneg_right (log_le_log hn0 hn.le) (Anchor.prefix_pos _).le)

/-- The list Euler product agrees with the strict odd-prime product in any order. -/
theorem density_eq_oddDensity {ps : List ℕ} {z : ℝ} (hnd : ps.Nodup)
    (hps : ps.toFinset = (Greaves.primesBelow z).filter (fun p => 3 ≤ p)) :
    density ps = oddDensity z := by
  have h (qs : List ℕ) : density qs = (qs.map (fun p : ℕ => 1 - 1 / (p : ℝ))).prod := by
    induction qs with
    | nil => rfl
    | cons p qs ih => simp only [density_cons, List.map_cons, List.prod_cons, ih]
  rw [h, ← List.prod_toFinset _ hnd, hps, oddDensity]

/-- The density hypotheses for both certified prices at the sieve cutoff. -/
theorem ledger_density_bounds (hS : SchoenfeldPsi) {ps : List ℕ} {c ℓ : ℝ}
    (hnd : ps.Nodup) (hps : ps.toFinset = (Greaves.primesBelow (exp (c * ℓ))).filter
      (fun p => 3 ≤ p)) (hcℓ : 14 ≤ c * ℓ) :
    1.12077 ≤ c * ℓ * density ps ∧ c * ℓ * density ps ≤ 1.1266 := by
  rw [density_eq_oddDensity hnd hps]
  simpa only [log_exp] using oddDensity_bounds hS (exp (c * ℓ)) (exp_pos _)
    (by rwa [log_exp])

end Legendre.P2.Tree
