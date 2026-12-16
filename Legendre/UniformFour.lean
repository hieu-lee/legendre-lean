import Legendre.FourLadder

/-!
# Calibration of the explicit four-factor sieve

For an index of t+1 binary digits, the row fixes an initial cutoff
and a terminal cutoff. All entries concern entire ranges of t, not
candidate integers in a square interval.
-/
namespace Legendre.Four
open Finset Rough Repeated WeightedLabels WeightedShell

private structure Row where
  start : ℕ
  stop : ℕ
  k : ℕ
  b : ℕ
  upper : ℚ
  quote : ℚ

private def rows : ℕ → Row
  | 0 => ⟨16, 17, 4, 9, 7/3, 0⟩
  | 1 => ⟨18, 19, 4, 10, 5/3, 0⟩
  | 2 => ⟨20, 22, 4, 12, 5/3, 0⟩
  | 3 => ⟨23, 26, 4, 14, 4/3, 1542/10000⟩
  | 4 => ⟨27, 30, 4, 17, 7/6, 3484/10000⟩
  | 5 => ⟨31, 35, 4, 20, 13/12, 5109/10000⟩
  | 6 => ⟨36, 40, 4, 25, 13/12, 7340/10000⟩
  | 7 => ⟨41, 45, 5, 25, 53/48, 7340/10000⟩
  | 8 => ⟨46, 51, 5, 30, 53/48, 9163/10000⟩
  | 9 => ⟨52, 58, 5, 35, 101/96, 10705/10000⟩
  | 10 => ⟨59, 65, 5, 42, 101/96, 12528/10000⟩
  | 11 => ⟨66, 72, 5, 48, 197/192, 13863/10000⟩
  | 12 => ⟨73, 79, 6, 48, 33/32, 13863/10000⟩
  | 13 => ⟨80, 86, 6, 55, 33/32, 15225/10000⟩
  | _ => ⟨87, 90, 6, 62, 33/32, 16423/10000⟩

private def V (k : ℕ) : ℚ := if k = 4 then 3 else if k = 5 then 24/5 else 8
private def L (k : ℕ) : ℚ := if k = 4 then 73/100 else if k = 5 then 83/100 else 89/100

private abbrev validRow (r : Row) : Prop :=
  4 ≤ r.k ∧ r.k ≤ 6 ∧ r.stop < 21*r.k ∧ 4 + 3*r.k ≤ r.start ∧ r.b ≤ r.start+1 ∧
  2*(r.stop+1) ≤ 5*r.b ∧ V r.k ≤ (2:ℚ)^r.k * density (through (2^r.k)) ∧
  L r.k ≤ 1 - 1/256 ∧ 0 ≤ L r.k ∧ 25 ≤ 32*V r.k*(1-1/256-L r.k) ∧
  1 ≤ r.upper ∧ quoteOK ((r.b:ℚ)/12) r.quote ∧
  (2:ℚ)^(through (2^r.k)).card * 2^r.k ≤ 1/256*2^(r.start+1)*V r.k ∧
  (2:ℚ)^(through (2^r.k)).card * 2^r.k ≤ (r.upper-1)*2^(r.start+1-r.b)*V r.k ∧
  r.upper*earlyBill r.k r.b r.quote < L r.k*(5*(r.b:ℚ)-2*(r.stop+1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem rows_valid : ∀ i : Fin 15, validRow (rows i.val) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem rows_cover : ∀ t : Fin 91, 16 ≤ t.val →
    ∃ i : Fin 15, (rows i.val).start ≤ t.val ∧ t.val ≤ (rows i.val).stop := by
  decide +kernel

private theorem early {n t : ℕ} (ht : 16 ≤ t) (ht' : t ≤ 90)
    (hn : 2^t ≤ n) (hu : n < 2^(t+1)) :
    ∃ k : ℕ, t < 21*k ∧ good n k := by
  obtain ⟨i,hi⟩ := rows_cover ⟨t,by omega⟩ ht
  let r := rows i.val
  change r.start ≤ t ∧ t ≤ r.stop at hi
  have hh : validRow r := rows_valid i
  obtain ⟨hk,hk',hst,hd,he,hr,hV,hl,hl0,hg,hu1,hq,h1,h2,hprofit⟩ := hh
  have hroot := crude le_rfl hV (by norm_num : (0:ℚ) ≤ 1/256) h1
  have hchild := crude le_rfl hV (sub_nonneg.mpr hu1) h2
  have hp := parent hn (by omega : r.start+1 ≤ t+1) hroot
  have hc := children (b := r.b) hn (by omega : r.start+1-r.b+r.b ≤ t+1) hchild
  have hb := early_bill hk (by omega) hq
  have hpos := main_pos (lt_of_lt_of_le (by positivity : 0 < 2^t) hn) r.k
  have hfee : feeOK n r.k r.b (r.upper*earlyBill r.k r.b r.quote) := by
    refine (total_fee hc).trans ?_
    have h := mul_le_mul_of_nonneg_left hb
      (mul_nonneg (zero_le_one.trans hu1) hpos.le)
    linarith only [h]
  refine ⟨r.k,by omega,finish hn hu (by omega) (by omega) hV hl hg hp hfee (by omega) ?_⟩
  have ht0 : (t:ℚ) ≤ r.stop := by exact_mod_cast hi.2
  exact hprofit.trans_le (mul_le_mul_of_nonneg_left (by linarith only [ht0]) hl0)


private theorem lift {i : ℕ} (hi : 7 ≤ i) (hi' : i ≤ 9) :
    17/10*((2:ℚ)^i*density (through (2^i))) ≤
      (2:ℚ)^(i+1)*density (through (2^(i+1))) := by
  let S := through (2^i)
  let T := through (2^(i+1))
  have hs : S ⊆ T := by
    intro p hp
    obtain ⟨hu,hp⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hu
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ i))⟩,hp⟩
  have hp : primes (T \ S) := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have hlim : Sharp.limit i ≤ 15/100 := by
    have h : i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases h with rfl|rfl|rfl <;> decide +kernel
  have hm := Sharp.shell_mass (j := i) (by omega) hp (by
    intro p h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    obtain ⟨hu,hp⟩ := mem_filter.mp h1
    refine ⟨?_,(mem_Ioc.mp hu).2⟩
    exact lt_of_not_ge (fun he => h2 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,he⟩,hp⟩)))
  have ht : 85/100 ≤ density (T \ S) := by linarith only [union_bound hp,hm,hlim]
  have he : density (T \ S) * density S = density T := prod_sdiff hs
  have hh : 0 < (2:ℚ)^i * density S :=
    mul_pos (by positivity) (density_pos (fun _ h => (mem_filter.mp h).2))
  change 17/10*((2:ℚ)^i*density S) ≤ (2:ℚ)^(i+1)*density T
  rw [← he,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right ht hh.le]

private theorem at_eight : (24:ℚ) ≤ 2^8*density (through (2^8)) := by
  have h : (29:ℚ)/2 ≤ 2^7*density (through (2^7)) := by decide +kernel
  exact le_trans (by decide +kernel : (24:ℚ) ≤ 17/10*(29/2))
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 17/10)).trans
      (lift (by decide : 7 ≤ 7) (by decide)))

private theorem at_ten : (50:ℚ) ≤ 2^10*density (through (2^10)) := by
  have h : (40:ℚ) ≤ 2^9*density (through (2^9)) :=
    le_trans (by norm_num : (40:ℚ) ≤ 17/10*24)
      ((mul_le_mul_of_nonneg_left at_eight (by norm_num : (0:ℚ) ≤ 17/10)).trans
        (lift (by decide : 7 ≤ 8) (by decide)))
  exact le_trans (by norm_num : (50:ℚ) ≤ 17/10*40)
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 17/10)).trans
      (lift (by decide : 7 ≤ 9) (by decide)))

private theorem spread {a k : ℕ} (h : a ≤ k) :
    (2:ℚ)^a * density (through (2^a)) ≤ 2^k * density (through (2^k)) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    density_growth (Nat.pow_le_pow_right (by decide : 0 < 2) h)

private def midK (t : ℕ) := if t ≤ 146 then 8 else 9
private def midU (t : ℕ) := if t ≤ 146 then (t-27)/8 else min 14 ((t-32)/9)

private abbrev midFits (t k u : ℕ) : Prop :=
  8 ≤ k ∧ t < 21*k ∧ 4+3*k ≤ t ∧ 8 ≤ u ∧ u ≤ 14 ∧ Sharp.budget k + u*k ≤ t+1 ∧
  2*(t+1) ≤ 5*(u*k) ∧ price u k < (96/100:ℚ)*(5*((u*k:ℕ):ℚ)-2*(t+1))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem mid_valid : ∀ t : Fin 169, 91 ≤ t.val → midFits t.val (midK t.val) (midU t.val) := by
  decide +kernel

private theorem middle {n t : ℕ} (ht : 91 ≤ t) (ht' : t ≤ 168)
    (hn : 2^t ≤ n) (hu : n < 2^(t+1)) :
    ∃ k : ℕ, t < 21*k ∧ good n k := by
  have hf : midFits t (midK t) (midU t) := mid_valid ⟨t,by omega⟩ ht
  obtain ⟨hk,hk',hd,hu0,hu1,hw,hr,hprofit⟩ := hf
  obtain ⟨hp,hfee⟩ := ladder hn (by omega) hu0 hu1 hw
  exact ⟨midK t,hk',finish hn hu (by omega) hd (at_eight.trans (spread hk))
    (by norm_num : (96:ℚ)/100 ≤ 1-1/256) (by norm_num) hp hfee hr hprofit⟩

private theorem large {n t : ℕ} (ht : 169 ≤ t)
    (hn : 2^t ≤ n) (hu : n < 2^(t+1)) :
    ∃ k : ℕ, t < 21*k ∧ good n k := by
  let k := (t+41)/21
  have hk : 10 ≤ k := by unfold k; omega
  have hk1 : t+1 ≤ 21*k-20 := by unfold k; omega
  have hk2 : 21*k ≤ t+41 := by unfold k; omega
  have hw : Sharp.budget k + 13*k ≤ t+1 := by
    unfold Sharp.budget
    split_ifs <;> omega
  obtain ⟨hp,hfee⟩ := ladder hn (by omega) (by decide : 8 ≤ 13) (by decide) hw
  refine ⟨k,by omega,finish hn hu (by omega) (by omega) (at_ten.trans (spread hk))
    (by norm_num : (98:ℚ)/100 ≤ 1-1/256) (by norm_num) hp hfee (by omega) ?_⟩
  have ht0 : (t:ℚ)+21 ≤ 21*k := by exact_mod_cast (show t+21 ≤ 21*k by omega)
  push_cast
  linarith only [price_thirteen k,ht0]

private theorem all_ranges {n t : ℕ} (ht : 16 ≤ t)
    (hn : 2^t ≤ n) (hu : n < 2^(t+1)) :
    ∃ k : ℕ, t < 21*k ∧ good n k := by
  by_cases h : t ≤ 90
  · exact early ht h hn hu
  by_cases hh : t ≤ 168
  · exact middle (by omega) hh hn hu
  exact large (by omega) hn hu

/-- An unconditional squarefree four-almost-prime, with an explicit
lower bound on every prime factor, in each open square interval. -/
theorem squarefree_P4 (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ Squarefree m ∧ n < m.minFac^21 ∧
      m.primeFactorsList.length ≤ 4 := by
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
  have hsize : n < (2^k)^21 := by
    rw [← pow_mul, mul_comm k]
    exact hhi.trans_le (Nat.pow_le_pow_right (by decide) hk)
  exact ⟨m,lo,by nlinarith,hsq,hsize.trans_le (Nat.pow_le_pow_left hl.le _),hf⟩

end Legendre.Four
