import Legendre.FiveSieve

/-!
# Calibrating the weighted sieve

A row records proof parameters for a whole dyadic range of indices.
Only rational inequalities and the prime products through 128 are
evaluated; the number of cases does not depend on the input index.
-/
namespace Legendre.Five
open Finset Rough Repeated WeightedLabels

/-- The ratio bound is v/10, and the charge of a six-factor integer
is at least (q/100)·b. -/
private abbrev calibration (v q : ℕ) (c V L U B : ℚ) : Prop :=
  0 < (v:ℚ)/10 ∧ c ≤ 1 ∧ 0 ≤ L ∧ L ≤ 1 - 1/256 ∧
  25 ≤ 32*V*(1-1/256-L) ∧ 1 ≤ U ∧ U*B < L*((q:ℚ)/100) ∧
  0 ≤ B+c*(1-1/((v:ℚ)/10)) ∧
  (v:ℚ)/10 ≤ ∑ t ∈ range 12, (B+c*(1-1/((v:ℚ)/10)))^t / (Nat.factorial t : ℚ)

private abbrev fit (t k b v q : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ b ∧ 4 + 3*k ≤ t ∧ 10*b ≤ v*k ∧ q*b + 200*(t+1) ≤ 600*b

private theorem apply_row {n t k b v q : ℕ} {c V L U B : ℚ}
    (hn : 2^t ≤ n) (hu : n < 2^(t+1))
    (hf : fit t k b v q) (hc : c*(k:ℚ) ≤ k-3)
    (hV : V ≤ (2:ℚ)^k * density (through (2^k)))
    (ha : calibration v q c V L U B)
    (hp : (1-1/256)*main n k ≤ (pool n k).card)
    (hch : upperOK n k b U) : good n k := by
  obtain ⟨hk,hkb,ht,hv,hq⟩ := hf
  obtain ⟨hv0,hc0,hl0,hl,hg,hu0,hprofit,hd,hh⟩ := ha
  have hn0 := lt_of_lt_of_le (by positivity : 0 < 2^t) hn
  have hsize : 16*(2^k)^3 ≤ n := by
    refine le_trans ?_ ((Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans hn)
    rw [pow_add, mul_comm 3, pow_mul]
    exact le_rfl
  have hclean := to_clean hk hsize hV hp hl hg
  have hb : (b:ℚ) ≤ (v:ℚ)/10*k := by
    have h : 10*(b:ℚ) ≤ (v:ℚ)*k := by exact_mod_cast hv
    linarith
  have hbudget := budget_cap hk hkb hb hc0 hc hv0 hd hh
  have hr : (n+1)^2 ≤ 2^(2*(t+1)) := by
    rw [mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left hu 2
  have hq' : (q:ℚ)/100*b ≤ 6*b - ((2*(t+1):ℕ):ℚ) := by
    have h : (q:ℚ)*b + 200*((t:ℚ)+1) ≤ 600*b := by exact_mod_cast hq
    push_cast
    linarith
  have hp0 : 0 < (b:ℚ) := by exact_mod_cast hk.trans hkb
  exact select hn0 hr hclean hch (zero_le_one.trans hu0) hbudget (by omega)
    ((mul_lt_mul_of_pos_right hprofit hp0).trans_le
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq' hl0))

private abbrev crude_calibration (k r d e v q : ℕ) (c V L U B : ℚ) : Prop :=
  calibration v q c V L U B ∧ c*(k:ℚ) ≤ k-3 ∧
  (2:ℚ)^r * 2^k ≤ 1/256*2^d*V ∧ (2:ℚ)^r * 2^k ≤ (U-1)*2^e*V

private theorem small {n t k b r d e v q : ℕ} {c V L U B : ℚ}
    (hn : 2^t ≤ n) (hu : n < 2^(t+1))
    (hs : (through (2^k)).card ≤ r ∧ V ≤ (2:ℚ)^k * density (through (2^k)))
    (hf : fit t k b v q ∧ d ≤ t+1 ∧ e+b ≤ t+1)
    (ha : crude_calibration k r d e v q c V L U B) : good n k := by
  obtain ⟨hc,hl,h1,h2⟩ := ha
  have hp := crude hs.1 hs.2 (by norm_num : (0:ℚ) ≤ 1/256) h1
  have he := crude hs.1 hs.2 (sub_nonneg.mpr hc.2.2.2.2.2.1) h2
  exact apply_row hn hu hf.1 hl hs.2 hc (parent hn hf.2.1 hp) (children hn hf.2.2 he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem large {n t : ℕ} (hn : 2^t ≤ n) (hu : n < 2^(t+1)) (ht : 150 ≤ t) :
    good n (t/25+1) := by
  -- b stays below 14k while leaving at least 11k−10 binary digits for the cofactors.
  let k := t/25+1
  let b := min (14*k) (t+11-11*k)
  have hk : 7 ≤ k := by unfold k; omega
  have hh : (29:ℚ)/2 ≤ 128 * density (through 128) := by decide +kernel
  have hV : (29:ℚ)/2 ≤ 2^k * density (through (2^k)) := by
    have h := density_growth (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    push_cast at h
    exact hh.trans h
  have hp := geometric (k := k) (t := 8) (d := 15*k-10) (η := 1/256)
    (by omega) (by omega) (by decide +kernel)
  have he := geometric (k := k) (t := 4) (d := 11*k-10) (η := 5359/5000-1)
    (by omega) (by omega) (by decide +kernel)
  have hf : fit t k b 140 240 := by unfold fit k b; omega
  have hc : (4:ℚ)/7*k ≤ k-3 := by
    have hh : (7:ℚ) ≤ k := by exact_mod_cast hk
    linarith
  have ha : calibration 140 240 (4/7) (29/2) (471/500) (5359/5000) (2109/1000) := by decide +kernel
  exact apply_row hn hu hf hc hV ha (parent hn (by unfold k; omega) hp)
    (children hn (by unfold k b; omega) he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem all_ranges {n t : ℕ} (ht : 16 ≤ t) (hn : 2^t ≤ n) (hu : n < 2^(t+1)) :
    ∃ k : ℕ, t < 25*k ∧ good n k := by
  have w4 : (through (2^4)).card ≤ 6 ∧ (3:ℚ) ≤ 2^4 * density (through (2^4)) := by
    decide +kernel
  have w5 : (through (2^5)).card ≤ 11 ∧ (24:ℚ)/5 ≤ 2^5 * density (through (2^5)) := by
    decide +kernel
  have w6 : (through (2^6)).card ≤ 18 ∧ (8:ℚ) ≤ 2^6 * density (through (2^6)) := by
    decide +kernel
  by_cases h17 : t ≤ 17
  · have h : crude_calibration 4 6 17 9 20 150 (1/4) (3) (73/100) (5/3) (58/100) := by
      decide +kernel
    exact ⟨4,by omega,small (b := 8) hn hu w4 (by unfold fit; omega) h⟩
  by_cases h19 : t ≤ 19
  · have h : crude_calibration 4 6 17 9 25 200 (1/4) (3) (73/100) (5/3) (80/100) := by
      decide +kernel
    exact ⟨4,by omega,small (b := 10) hn hu w4 (by unfold fit; omega) h⟩
  by_cases h27 : t ≤ 27
  · have h : crude_calibration 4 6 17 10 35 200 (1/4) (3) (73/100) (4/3) (109/100) := by
      decide +kernel
    exact ⟨4,by omega,small (b := (t/2+1)) hn hu w4 (by unfold fit; omega) h⟩
  by_cases h28 : t ≤ 28
  · have h : crude_calibration 5 11 29 14 30 200 (2/5) (24/5) (83/100) (11/6) (86/100) := by
      decide +kernel
    exact ⟨5,by omega,small (b := 15) hn hu w5 (by unfold fit; omega) h⟩
  by_cases h33 : t ≤ 33
  · have h : crude_calibration 5 11 29 15 34 200 (2/5) (24/5) (83/100) (17/12) (1) := by
      decide +kernel
    exact ⟨5,by omega,small (b := (t/2+1)) hn hu w5 (by unfold fit; omega) h⟩
  by_cases h51 : t ≤ 51
  · have h : crude_calibration 5 11 29 17 52 200 (2/5) (24/5) (83/100) (9/8) (14/10) := by
      decide +kernel
    exact ⟨5,by omega,small (b := (t/2+1)) hn hu w5 (by unfold fit; omega) h⟩
  by_cases h95 : t ≤ 95
  · have h : crude_calibration 6 18 53 26 80 200 (1/2) (8) (89/100) (33/32) (165/100) := by
      decide +kernel
    exact ⟨6,by omega,small (b := (t/2+1)) hn hu w6 (by unfold fit; omega) h⟩
  by_cases h149 : t ≤ 149
  · have h : crude_calibration 6 18 53 32 220 300 (1/2) (8) (89/100) (129/128) (263/100) := by
      decide +kernel
    exact ⟨6,by omega,small (b := ((2*(t+1)+2)/3)) hn hu w6 (by unfold fit; omega) h⟩
  exact ⟨t/25+1,by omega,large hn hu (by omega)⟩

/-- An unconditional squarefree five-almost-prime, with an explicit
lower bound on every prime factor, in each open square interval. -/
theorem squarefree_P5 (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ Squarefree m ∧ n < m.minFac^25 ∧
      m.primeFactorsList.length ≤ 5 := by
  by_cases h : n ≤ 65536
  · obtain ⟨p,hp,lo,hi⟩ := Legendre.holdsAt_up_to_65536 n hn h
    refine ⟨p,lo,hi,?_,?_,?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList hp.ne_zero,
        Nat.primeFactorsList_prime hp]
      simp
    · rw [hp.minFac_eq]
      exact ((Nat.le_self_pow (by decide : 2 ≠ 0) n).trans_lt lo).trans_le
        (Nat.le_pow (by decide))
    · rw [Nat.primeFactorsList_prime hp]
      simp
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^16 ≤ n)
  have hlo := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  obtain ⟨k,hk,m,hm,hf⟩ := all_ranges ht hlo hhi
  obtain ⟨hs,hsq⟩ := mem_filter.mp hm
  obtain ⟨hi,havoid⟩ := mem_filter.mp hs
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hi
  have hp := Nat.minFac_prime (by nlinarith : m ≠ 1)
  have hl : 2^k < m.minFac := by
    by_contra! hle
    exact havoid m.minFac (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hle⟩,hp⟩) (Nat.minFac_dvd m)
  have hsize : n < (2^k)^25 := by
    rw [← pow_mul, mul_comm k]
    exact hhi.trans_le (Nat.pow_le_pow_right (by decide) hk)
  exact ⟨m,lo,by nlinarith,hsq,hsize.trans_le (Nat.pow_le_pow_left hl.le _),hf⟩

end Legendre.Five
