import Legendre.P2.Tree.AnchorMertensLimit
import Legendre.P2.Primes.IntervalMertens
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic reciprocal bounds at the exact product center

Adapt the Tail lane's partial summation estimates by replacing its abstract
limit with the Euler-product center identified in AnchorMertensLimit.
-/

namespace Legendre.P2.Tree

open Finset Filter Real
open Legendre.ExplicitMertens (SchoenfeldPsi)
open Legendre.P2.Primes (IntegratedPsiBound)
open scoped Topology
noncomputable section

private def centeredPrefix (n : ℕ) : ℝ :=
  (∑ p ∈ Ledger.primesBetween 0 n, 1/(p : ℝ)) - log (log n)

private def bulkError (t : ℝ) : ℝ :=
  (0.042*t + 3.6/t) * exp (-t/2)

private def epsilon (t : ℝ) : ℝ := bulkError t + 3 * exp (-t)

private theorem prefix_sub {y x : ℕ} (h : y ≤ x) :
    centeredPrefix x - centeredPrefix y =
      (∑ p ∈ Ledger.primesBetween y x, 1/(p : ℝ)) - (log (log x) - log (log y)) := by
  have he : Ledger.primesBetween 0 x =
      Ledger.primesBetween 0 y ∪ Ledger.primesBetween y x := by
    ext p
    simp only [Ledger.primesBetween, Rough.through, mem_filter, mem_Ioc, mem_union]
    constructor
    · rintro ⟨⟨⟨h0,hx⟩,hp⟩,_⟩
      rcases le_or_gt p y with hy | hy
      · exact Or.inl ⟨⟨⟨h0,hy⟩,hp⟩,h0⟩
      · exact Or.inr ⟨⟨⟨h0,hx⟩,hp⟩,hy⟩
    · rintro (⟨⟨⟨h0,hy⟩,hp⟩,_⟩ | ⟨⟨⟨h0,hx⟩,hp⟩,_⟩)
      · exact ⟨⟨⟨h0,hy.trans h⟩,hp⟩,h0⟩
      · exact ⟨⟨⟨h0,hx⟩,hp⟩,h0⟩
  have hd : Disjoint (Ledger.primesBetween 0 y) (Ledger.primesBetween y x) := by
    rw [disjoint_left]
    intro p h₁ h₂
    simp only [Ledger.primesBetween, Rough.through, mem_filter, mem_Ioc] at h₁ h₂
    exact h₂.2.not_ge h₁.1.1.2
  have hh := sum_union (f := fun p : ℕ => 1/(p : ℝ)) hd
  rw [← he] at hh
  unfold centeredPrefix
  linarith only [hh]

private theorem bulkError_bounds {x : ℝ} (hx : 1 < x) :
    Primes.IntervalMertens.B x + 3/(√x * log x) ≤ bulkError (log x) := by
  have hx₀ := zero_lt_one.trans hx
  have hlog := log_pos hx
  have hπ : (0 : ℝ) < π := pi_pos
  have hpi : (1 : ℝ)/(8*π) ≤ 0.042 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [pi_gt_three]
  have hden : exp (-(log x)/2) = (√x)⁻¹ := by
    rw [show -(log x)/2 = -(log x / 2) by ring, exp_neg,
      ← log_sqrt hx₀.le, exp_log (sqrt_pos.mpr hx₀)]
  have hm : log x / (8*π) ≤ 0.042 * log x := by
    rw [div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_right hpi hlog.le
  have hn : (3.31 : ℝ)/log x ≤ 3.6/log x := by gcongr; norm_num
  unfold Primes.IntervalMertens.B bulkError
  rw [hden]
  have eq : (log x ^ 2 / (8*π) + 0.31)/(√x * log x) + 3/(√x * log x) =
      (log x/(8*π) + 3.31/log x) * (√x)⁻¹ := by
    field_simp [hlog.ne', hπ.ne', (sqrt_pos.mpr hx₀).ne']
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_right (add_le_add hm hn) (by positivity)

private theorem prefix_diff_bound (hS : SchoenfeldPsi) (hR : IntegratedPsiBound) {y x : ℕ}
    (hy : 2^25 ≤ y) (hyx : y ≤ x) :
    |centeredPrefix x - centeredPrefix y| ≤ bulkError (log y) + bulkError (log x) := by
  have hy' : (1 : ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hx' : (1 : ℝ) < x := hy'.trans_le (by exact_mod_cast hyx)
  have h₁ := Primes.IntervalMertens.recip_lower hS hR hy hyx
  have h₂ := Primes.IntervalMertens.recip_upper hS hR hy hyx
  have e₁ := bulkError_bounds hy'
  have e₂ := bulkError_bounds hx'
  have e₃ : 0 ≤ 3/(√(y : ℝ)*log y) :=
    div_nonneg (by norm_num) (mul_nonneg (sqrt_nonneg _) (log_pos hy').le)
  have e₄ : 0 ≤ 3/(√(x : ℝ)*log x) :=
    div_nonneg (by norm_num) (mul_nonneg (sqrt_nonneg _) (log_pos hx').le)
  rw [prefix_sub hyx, abs_le]
  constructor <;> linarith

private theorem bulkError_tendsto : Tendsto bulkError atTop (𝓝 0) := by
  have hhalf : Tendsto (fun t : ℝ => t/2) atTop atTop := by
    simpa only [div_eq_inv_mul, id_eq] using
      (tendsto_const_mul_atTop_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)).mpr tendsto_id
  have h₁ := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hhalf).const_mul (0.084 : ℝ)
  have h₂ := (tendsto_inv_atTop_zero.const_mul (3.6 : ℝ)).mul (tendsto_exp_neg_atTop_nhds_zero.comp hhalf)
  convert h₁.add h₂ using 1
  · funext t
    simp only [bulkError, Function.comp_apply, pow_one, div_eq_mul_inv]
    ring_nf
  · simp

private theorem centeredPrefix_tendsto : Tendsto centeredPrefix atTop (𝓝 mertensCenter) := by
  have h := inclusiveReciprocal_tendsto.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr
  intro n
  change (∑ p ∈ (Ioc 0 ⌊(n : ℝ)⌋₊).filter Nat.Prime, 1 / (p : ℝ)) -
    log (log (n : ℝ)) = centeredPrefix n
  rw [Nat.floor_natCast, centeredPrefix, Ledger.primesBetween, Legendre.Rough.through]
  have he : ((Ioc 0 n).filter Nat.Prime).filter (0 < ·) = (Ioc 0 n).filter Nat.Prime :=
    filter_true_of_mem fun _ hp => (mem_Ioc.mp (mem_filter.mp hp).1).1
  rw [he]

private theorem closedReciprocal_bound (hS : SchoenfeldPsi) (hR : IntegratedPsiBound)
    {n : ℕ} (hn : 2^25 ≤ n) :
    |centeredPrefix n - mertensCenter| ≤ bulkError (log n) := by
  have hz : Tendsto (fun n : ℕ => bulkError (log n)) atTop (𝓝 0) :=
    bulkError_tendsto.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hh := (centeredPrefix_tendsto.sub_const (centeredPrefix n)).abs.sub hz
  have hev : ∀ᶠ x in atTop, |centeredPrefix x - centeredPrefix n| - bulkError (log x) ≤
      bulkError (log n) := by
    filter_upwards [eventually_ge_atTop n] with x hx
    linarith [prefix_diff_bound hS hR hn hx]
  have hb := le_of_tendsto hh hev
  simpa only [sub_zero, abs_sub_comm] using hb

private theorem bulkError_round {s t : ℝ} (hs : 17 ≤ s) (ht : s ≤ t) :
    bulkError s ≤ bulkError t + (t-s) := by
  have hs₀ : 0 < s := by linarith
  have ht₀ := hs₀.trans_le ht
  have hexp : 0 ≤ exp (-s/2) := (exp_pos _).le
  have hle : exp (-s/2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hsExp : s * exp (-s/2) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (s/2)) hexp
    rw [← exp_add, show s/2 + -s/2 = 0 by ring, exp_zero] at h
    nlinarith only [h, hexp]
  have hi : 3.6/s ≤ (3.6 : ℝ)/17 := by gcongr
  have hb : bulkError s ≤ 1 := by
    unfold bulkError
    have hm := mul_le_mul hle (le_refl (3.6/s)) (by positivity) (by norm_num : (0:ℝ) ≤ 1)
    nlinarith only [hm, hi, hsExp]
  have htExp : exp (-t/2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hCoeff : (3.6 : ℝ)/(s*t) ≤ 1/2 := by
    apply (div_le_iff₀ (mul_pos hs₀ ht₀)).mpr
    have hst := mul_le_mul (show (17 : ℝ) ≤ t by linarith) hs (by norm_num) ht₀.le
    nlinarith only [hst]
  have hgap : 0 ≤ t-s := sub_nonneg.mpr ht
  have hd : 1 - exp (-(t-s)/2) ≤ (t-s)/2 := by
    linarith [add_one_le_exp (-(t-s)/2)]
  have hde : 0 ≤ 1 - exp (-(t-s)/2) := by
    have := exp_le_one_iff.mpr (show -(t-s)/2 ≤ 0 by linarith)
    linarith
  have hcore := (mul_le_mul_of_nonneg_left hd
    (show 0 ≤ bulkError s by unfold bulkError; positivity)).trans
      (mul_le_mul_of_nonneg_right hb (by positivity))
  have hmul : 0 ≤ 3.6/(s*t)*(t-s) := by positivity
  have h' := (mul_le_mul_of_nonneg_left htExp hmul).trans_eq (mul_one _)
  have h'' := mul_le_mul_of_nonneg_right hCoeff hgap
  have hdif : (0.042*s+3.6/s) - (0.042*t+3.6/t) ≤ 3.6/(s*t)*(t-s) := by
    have he : (3.6 : ℝ)/s - 3.6/t = 3.6/(s*t)*(t-s) := by field_simp
    linarith only [he, ht]
  have hv : bulkError s - bulkError t =
      bulkError s * (1 - exp (-(t-s)/2)) +
      ((0.042*s+3.6/s)-(0.042*t+3.6/t))*exp (-t/2) := by
    unfold bulkError
    have he : exp (-s/2) * exp (-(t-s)/2) = exp (-t/2) := by
      rw [← exp_add]
      congr 1
      ring
    linear_combination (0.042*s+3.6/s) * he
  have hm := mul_le_mul_of_nonneg_right hdif (exp_pos (-t/2)).le
  linarith only [hv, hcore, hm, h', h'']

private theorem strict_error (hS : SchoenfeldPsi) (hR : IntegratedPsiBound)
    {x : ℝ} (hbig : (2 : ℝ)^25 + 1 ≤ x) :
    |centeredReciprocal x| ≤ epsilon (log x) := by
  have hx₀ : 0 < x := (by norm_num : (0 : ℝ) < 2^25 + 1).trans_le hbig
  let n := ⌈x⌉₊-1
  have hc : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h
    have := Nat.le_ceil x
    rw [h, Nat.cast_zero] at this
    linarith)
  have hn₁ : (x-1 : ℝ) ≤ n := by
    dsimp [n]
    rw [Nat.cast_sub hc, Nat.cast_one]
    exact sub_le_sub_right (Nat.le_ceil x) 1
  have hn₂ : (n : ℝ) < x := by
    apply Nat.lt_ceil.mp
    dsimp [n]
    omega
  have hn : 2^25 ≤ n := by
    exact_mod_cast (show (2 : ℝ)^25 ≤ (n : ℝ) by linarith only [hn₁, hbig])
  have hnx : x/2 ≤ (n : ℝ) := by linarith only [hn₁, hbig, show 2 ≤ (2 : ℝ)^25 + 1 by norm_num]
  have hn₀ := (half_pos hx₀).trans_le hnx
  have hnR : (2 : ℝ)^25 ≤ n := by exact_mod_cast hn
  have hlog₀ : 17 ≤ log (n : ℝ) := by
    have h := log_le_log (by positivity : (0 : ℝ) < 2^25) hnR
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_gt_d9]
  have hlog₁ := log_le_log hn₀ hn₂.le
  have hgap : log x - log n ≤ 2/x := by
    have ht := log_le_sub_one_of_pos (div_pos hx₀ hn₀)
    rw [log_div hx₀.ne' hn₀.ne'] at ht
    calc
      _ ≤ x/(n : ℝ)-1 := ht
      _ = (x-n)/n := by field_simp
      _ ≤ 1/(n : ℝ) := by apply div_le_div_of_nonneg_right _ hn₀.le; linarith
      _ ≤ 2/x := by
        rw [div_le_div_iff₀ hn₀ hx₀]
        linarith only [hnx]
  have hslog : 0 < log (n : ℝ) := by linarith
  have htlog : 0 < log x := by linarith
  have hdlog₁ : log (log x) - log (log n) ≤ 1/x := by
    have ht := log_le_sub_one_of_pos (div_pos htlog hslog)
    rw [log_div htlog.ne' hslog.ne'] at ht
    calc
      _ ≤ log x/log n-1 := ht
      _ = (log x-log n)/log n := by field_simp
      _ ≤ (2/x) / log n := div_le_div_of_nonneg_right hgap hslog.le
      _ ≤ 1/x := by
        rw [div_le_div_iff₀ hslog hx₀, div_mul_cancel₀ _ hx₀.ne']
        linarith only [hlog₀]
  have hdlog₀ : 0 ≤ log (log x) - log (log n) :=
    sub_nonneg.mpr (log_le_log hslog hlog₁)
  have he : Greaves.primesBelow x = Ledger.primesBetween 0 n := by
    ext p
    rw [Greaves.primesBelow, Greaves.mem_primesIn]
    simp only [Ledger.primesBetween, Rough.through, mem_filter, mem_Ioc, Nat.cast_nonneg, true_and]
    have hpn : p ≤ n ↔ (p : ℝ) < x := by
      rw [← Nat.lt_ceil]
      dsimp [n]
      omega
    rw [hpn]
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨⟨⟨hp.pos, h⟩, hp⟩, hp.pos⟩
    · rintro ⟨⟨⟨_, h⟩, hp⟩, _⟩
      exact ⟨hp, h⟩
  unfold centeredReciprocal
  simp only [← one_div]
  rw [he]
  have hre : (∑ p ∈ Ledger.primesBetween 0 n, 1/(p : ℝ)) - log (log x) - mertensCenter =
      (centeredPrefix n - mertensCenter) - (log (log x) - log (log n)) := by unfold centeredPrefix; ring
  rw [hre]
  have hb := bulkError_round hlog₀ hlog₁
  calc
    _ ≤ |centeredPrefix n - mertensCenter| + |log (log x)-log (log n)| := abs_sub _ _
    _ ≤ bulkError (log n) + 1/x := add_le_add (closedReciprocal_bound hS hR hn) (by rwa [abs_of_nonneg hdlog₀])
    _ ≤ epsilon (log x) := by
      unfold epsilon
      rw [exp_neg, exp_log hx₀]
      unfold bulkError at hb ⊢
      simp only [div_eq_mul_inv] at hb hgap ⊢
      linarith only [hb, hgap]

end

private theorem power_mul_exp_le {s t c : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (j : ℕ) (hj : (j : ℝ) ≤ c * s) :
    t ^ j * exp (-c * t) ≤ s ^ j * exp (-c * s) := by
  have ht := hs.trans_le hst
  have h := log_le_sub_one_of_pos (div_pos ht hs)
  rw [log_div ht.ne' hs.ne'] at h
  have h' : log t - log s ≤ (t - s) / s := by
    convert h using 1
    field_simp
  have hj' : (j : ℝ) / s ≤ c := (div_le_iff₀ hs).mpr hj
  have hgap : 0 ≤ t - s := sub_nonneg.mpr hst
  have h₁ := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) j)
  have h₂ := mul_le_mul_of_nonneg_right hj' hgap
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by positivity) (exp_pos _).ne',
    log_pow, log_pow, log_exp, log_exp]
  have he : (j : ℝ) * ((t - s) / s) = ((j : ℝ) / s) * (t - s) := by ring
  rw [he] at h₁
  linarith only [h₁, h₂]

private theorem epsilon_scale (t : ℝ) (ht : 0 < t) :
    t^3 * epsilon t =
      0.042 * (t^4 * exp (-t/2)) + 3.6 * (t^2 * exp (-t/2)) + 3 * (t^3 * exp (-t)) := by
  unfold epsilon bulkError
  field_simp [ht.ne']

private theorem epsilon_antitone_scaled {s t : ℝ} (hs : 8 ≤ s) (hst : s ≤ t) :
    t^3 * epsilon t ≤ s^3 * epsilon s := by
  have hs0 : 0 < s := by linarith
  have h₄ := power_mul_exp_le hs0 hst 4 (c := 1/2) (by linarith)
  have h₂ := power_mul_exp_le hs0 hst 2 (c := 1/2) (by linarith)
  have h₃ := power_mul_exp_le hs0 hst 3 (c := 1) (by norm_num; linarith)
  rw [epsilon_scale t (hs0.trans_le hst), epsilon_scale s hs0]
  rw [show -(1/2 : ℝ) * t = -t/2 by ring, show -(1/2 : ℝ) * s = -s/2 by ring] at h₄ h₂
  simp only [neg_one_mul] at h₃
  linarith only [h₄, h₂, h₃]

private theorem epsilon_at {s K C : ℝ} (hs : 0 < s) (hK : 0 < K)
    (he : K ≤ exp (s/2)) (hC : (0.042*s^4 + 3.6*s^2) / K + 3*s^3 / K^2 ≤ C) :
    s^3 * epsilon s ≤ C := by
  have h₁ : exp (-s/2) ≤ 1/K := by
    rw [show -s/2 = -(s/2) by ring, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hK he
  have h₂ : exp (-s) ≤ 1/K^2 := by
    rw [exp_neg, ← one_div]
    have he' : K^2 ≤ exp s := by
      rw [show s = s/2 + s/2 by ring, exp_add, ← pow_two]
      exact pow_le_pow_left₀ hK.le he 2
    exact one_div_le_one_div_of_le (by positivity) he'
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 0.042*s^4 + 3.6*s^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 3*s^3 by positivity)
  rw [epsilon_scale s hs]
  rw [div_eq_mul_one_div (0.042*s^4 + 3.6*s^2), div_eq_mul_one_div (3*s^3)] at hC
  linarith only [h₃, h₄, hC]

private theorem exp_half_lower (m : ℕ) (r : ℝ) (hr : 0 ≤ 1 + r) :
    (2.718 : ℝ)^m * (1+r) ≤ exp ((m : ℝ) + r) := by
  rw [exp_add, show exp (m : ℝ) = exp 1 ^ m by rw [← exp_nat_mul, mul_one]]
  have h : 1 + r ≤ exp r := by linarith [add_one_le_exp r]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
    h hr (by positivity)

/-- Analytic 1/log³ tier, starting at the upper endpoint of the finite bridge. -/
theorem centeredReciprocal_analytic_one (hS : SchoenfeldPsi) (hR : IntegratedPsiBound)
    {z : ℝ} (hz : (2 : ℝ)^25 + 1 ≤ z) :
    |centeredReciprocal z| ≤ 1 / (log z)^3 := by
  have ht : (17.25 : ℝ) ≤ log z := by
    have h := log_le_log (by positivity : (0 : ℝ) < 2^25)
      ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans hz)
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_gt_d9]
  have he : (4800 : ℝ) ≤ exp (17.25 / 2) := by
    have h := exp_half_lower 8 0.625 (by norm_num)
    norm_num at h ⊢
    linarith
  have ha := epsilon_at (s := 17.25) (K := 4800) (C := 1)
    (by norm_num) (by norm_num) he (by norm_num)
  apply (strict_error hS hR hz).trans
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < log z) _)).mpr
  rw [mul_comm]
  exact (epsilon_antitone_scaled (by norm_num) ht).trans ha

/-- The strict 0.21/log³ tier at the common Mertens center. -/
theorem centeredReciprocal_analytic_twentyThree (hS : SchoenfeldPsi) (hR : IntegratedPsiBound)
    {z : ℝ} (hz₀ : 0 < z) (hz : 23 ≤ log z) :
    |centeredReciprocal z| ≤ 0.21 / (log z)^3 := by
  have hzbig : (2 : ℝ)^25 + 1 ≤ z := calc
    _ ≤ (2.718 : ℝ)^23 := by norm_num
    _ ≤ exp 23 := by
      rw [show exp 23 = exp 1 ^ 23 by rw [← exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ ≤ z := (le_log_iff_exp_le hz₀).mp hz
  have he : (89000 : ℝ) ≤ exp (23 / 2) := by
    have h := exp_half_lower 11 0.5 (by norm_num)
    norm_num at h ⊢
    linarith
  have ha := epsilon_at (s := 23) (K := 89000) (C := 0.21)
    (by norm_num) (by norm_num) he (by norm_num)
  apply (strict_error hS hR hzbig).trans
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < log z) _)).mpr
  rw [mul_comm]
  exact (epsilon_antitone_scaled (by norm_num) hz).trans ha

end Legendre.P2.Tree
