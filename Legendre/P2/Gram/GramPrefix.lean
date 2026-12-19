-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G13/GramPrefix.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Gram.Defs
import Mathlib.Analysis.Complex.ExponentialBounds

/-! G2a, S1 SINGLETON (1). An integer checker for the finite totient
prefix. Its logarithm increments are rounded down and its Gram increments
are rounded up. Every integral endpoint is included in the check. -/
namespace Legendre.P2.Gram
open Finset Legendre.P2.Gram

namespace GramPrefix

private def scale : ℕ := 1000000000
private def cap : ℤ := 1480000000

/-- Fuel makes odd trial division directly reducible by the kernel.
The sentinel 1 sends an exhausted search to a conservative denominator. -/
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | len+1, k =>
    if n < k*k then n else if k ∣ n then k else trial n len (k+2)

private theorem trial_spec (n len k : ℕ) :
    trial n len k = 1 ∨ trial n len k = n.minFacAux k := by
  induction len generalizing k with
  | zero => exact Or.inl rfl
  | succ len ih =>
    rw [trial, Nat.minFacAux]
    split_ifs <;> first | exact Or.inr rfl | apply ih

private def factor (n : ℕ) : ℕ :=
  if 2 ∣ n then 2 else trial n 24 3

private theorem factor_spec (n : ℕ) : factor n = 1 ∨ factor n = n.minFac := by
  rw [factor, Nat.minFac]
  split_ifs
  · exact Or.inr rfl
  · apply trial_spec

/-- A zero denominator removes an integer divisible by a prime square.
At exhausted fuel, 1 safely underestimates every positive totient. -/
private def denom : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel+1, n =>
    if n = 1 then 1
    else
      let p := factor n
      if p = 1 then 1 else
        let m := n/p
        if p ∣ m then 0 else (p-1) * denom fuel m

private theorem denom_sound (k n : ℕ) (hs : Squarefree n) :
    0 < denom k n ∧ denom k n ≤ n.totient := by
  have hn0 := Nat.pos_of_ne_zero hs.ne_zero
  induction k generalizing n with
  | zero => exact ⟨Nat.zero_lt_one, Nat.totient_pos.mpr hn0⟩
  | succ k ih =>
    simp only [denom]
    split_ifs with one missing square
    · subst n
      simp
    · exact ⟨Nat.zero_lt_one, Nat.totient_pos.mpr hn0⟩
    · have hf := (factor_spec n).resolve_left missing
      rw [hf] at square
      have hp := Nat.minFac_prime one
      have hid := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hcop := (Nat.squarefree_mul_iff.mp (hid ▸ hs)).1
      exact False.elim ((hp.coprime_iff_not_dvd.mp hcop) square)
    · have hf := (factor_spec n).resolve_left missing
      rw [hf]
      have hp := Nat.minFac_prime one
      have hid := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hsplit := Nat.squarefree_mul_iff.mp (hid ▸ hs)
      have hm := ih (n/n.minFac) hsplit.2.2 (Nat.pos_of_ne_zero hsplit.2.2.ne_zero)
      refine ⟨Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) hm.1, ?_⟩
      calc
        _ ≤ (n.minFac-1) * (n/n.minFac).totient := Nat.mul_le_mul_left _ hm.2
        _ = _ := by rw [← Nat.totient_prime hp, ← Nat.totient_mul hsplit.1, hid]

private def charge (n : ℕ) : ℕ :=
  let d := denom 8 n
  if d = 0 then 0 else scale / d + 1

private noncomputable def term (n : ℕ) : ℝ :=
  if Squarefree n then (n.totient : ℝ)⁻¹ else 0

private theorem charge_sound (n : ℕ) :
    (scale : ℝ) * term n ≤ charge n := by
  by_cases hs : Squarefree n
  · obtain ⟨hpos, hle⟩ := denom_sound 8 n hs
    rw [term, ite_eq_left hs, charge, ite_eq_right hpos.ne', Nat.cast_add_one, ← div_eq_mul_inv]
    have hd : (0 : ℝ) < denom 8 n := by exact_mod_cast hpos
    apply (div_le_div_of_nonneg_left (by positivity) hd (by exact_mod_cast hle)).trans
    rw [div_le_iff₀ hd]
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ scale hpos).le : scale ≤ (scale / denom 8 n + 1) * denom 8 n)
  · simp [term, hs]

/-- Scaled lower bound for log n - log (n-1), with log 0 = 0. -/
private def credit (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else if n = 2 then 693147000 else 2*scale/(2*n-1)

private theorem credit_sound (n : ℕ) :
    (credit (n+1) : ℝ) ≤ scale * (Real.log (n+1 : ℕ) - Real.log n) := by
  rcases n with _ | n
  · simp [credit]
  rcases n with _ | n
  · norm_num [credit, scale]
    linarith [Real.log_two_gt_d9]
  let m := n+2
  have hm : (0 : ℝ) < m := by dsimp [m]; positivity
  have hm' : 0 < 2*(m+1)-1 := by omega
  have hm'' : (0 : ℝ) < (2*(m+1)-1 : ℕ) := by exact_mod_cast hm'
  change (credit (m+1) : ℝ) ≤ scale * (Real.log (m+1 : ℕ) - Real.log m)
  have hlog := Real.le_log_one_add_of_nonneg (show 0 ≤ (m : ℝ)⁻¹ by positivity)
  have hfrac : (1 : ℝ) + (m : ℝ)⁻¹ = (m+1)/m := by field_simp
  rw [hfrac, Real.log_div (by positivity) hm.ne'] at hlog
  rw [credit, ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_add_one]
  calc
    _ ≤ (2*scale : ℝ) / (2*(m+1)-1 : ℕ) := by
      rw [le_div_iff₀ hm'']
      exact_mod_cast Nat.div_mul_le_self (2*scale) (2*(m+1)-1)
    _ = (scale : ℝ) * (2*(m : ℝ)⁻¹ / ((m : ℝ)⁻¹+2)) := by
      push_cast [Nat.cast_sub (show 1 ≤ 2*(m+1) by omega)]
      have he : 2*(m:ℝ)⁻¹ / ((m:ℝ)⁻¹+2) = 2/(2*m+1) := by
        apply (div_eq_div_iff (by positivity) (by positivity)).mpr
        field_simp
        ring
      rw [he, ← mul_div_assoc]
      congr 1 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

private noncomputable def through (n : ℕ) : ℝ := ∑ i ∈ range (n+1), term i

private def Good (a : ℕ) (v : ℤ) : Prop :=
  (∀ k ≤ a, through k ≤ Real.log k + 1.48) ∧
    (scale : ℝ) * (through a - Real.log a) ≤ v

private theorem start : Good 0 0 := by
  simp [Good, through, term, not_squarefree_zero]
  norm_num

private def scan : ℕ → ℕ → ℤ → Option ℤ
  | 0, _, v => some v
  | k+1, a, v =>
    let w := v + (charge (a+1) : ℤ) - (credit (a+1) : ℤ)
    if w ≤ cap then scan k (a+1) w else none

private theorem scan_sound (k a : ℕ) (v w : ℤ)
    (hin : Good a v) (hrun : scan k a v = some w) : Good (a+k) w := by
  induction k generalizing a v with
  | zero =>
    simp only [scan, Option.some.injEq] at hrun
    simpa [hrun] using hin
  | succ k ih =>
    rw [scan] at hrun
    split_ifs at hrun with hcap
    have ha := charge_sound (a+1)
    have hl := credit_sound a
    have ht : through (a+1) = through a + term (a+1) := by
      exact sum_range_succ _ _
    have hv := hin.2
    have hb : (scale : ℝ) * (through (a+1) - Real.log (a+1 : ℕ)) ≤
        ((v + charge (a+1) - credit (a+1) : ℤ) : ℝ) := by
      rw [ht]
      push_cast at hl ⊢
      linarith only [ha, hl, hv]
    have hg : Good (a+1) (v + charge (a+1) - credit (a+1)) := by
      refine ⟨fun j hj => ?_, hb⟩
      rcases Nat.lt_or_eq_of_le hj with h | rfl
      · exact hin.1 j (by omega)
      · have hh : ((v + charge (a+1) - credit (a+1) : ℤ) : ℝ) ≤ cap := by exact_mod_cast hcap
        norm_num [scale, cap] at hh hb ⊢
        linarith
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (a+1) _ hg hrun

private theorem gram_le_through (R : ℝ) (n : ℕ) (hn : ⌈R⌉₊ ≤ n+1) :
    gram (gramSupport R R) ≤ through n := by
  classical
  change (∑ d ∈ gramSupport R R, _) ≤ _
  calc
    _ = ∑ d ∈ gramSupport R R, term d := by
      apply sum_congr rfl
      intro d hd
      simp [term, (mem_filter.mp hd).2.2.1]
    _ ≤ through n := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun d hd => mem_range.mpr <| (mem_range.mp (mem_filter.mp hd).1).trans_le hn
      · intro i _ _
        by_cases hi : Squarefree i <;> simp [term, hi]

private theorem real_bound {N : ℕ} {v : ℤ} (hg : Good N v) (R : ℝ)
    (h : 1 ≤ R) (hr : R ≤ N) : gram (gramSupport R R) ≤ Real.log R + 1.48 := by
  let n := ⌈R⌉₊ - 1
  have hc : 0 < ⌈R⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hn : n+1 = ⌈R⌉₊ := Nat.sub_add_cancel hc
  have hnn : n ≤ N := by have := Nat.ceil_le.mpr hr; omega
  apply (gram_le_through R n hn.ge).trans
  apply (hg.1 n hnn).trans
  by_cases h0 : n = 0
  · simp [h0, Real.log_nonneg h]
  · exact add_le_add_left (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
      (Nat.lt_ceil.mp (show n < ⌈R⌉₊ by omega)).le) _

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem checkpoint128 : Good 128 1330052429 :=
  scan_sound 128 0 0 _ start (by decide +kernel)

private theorem checkpoint256 : Good 256 1343523407 :=
  scan_sound 128 128 1330052429 _ checkpoint128 (by decide +kernel)

private theorem checkpoint384 : Good 384 1326575613 :=
  scan_sound 128 256 1343523407 _ checkpoint256 (by decide +kernel)

private theorem checkpoint512 : Good 512 1349345357 :=
  scan_sound 128 384 1326575613 _ checkpoint384 (by decide +kernel)

private theorem checkpoint640 : Good 640 1341979412 :=
  scan_sound 128 512 1349345357 _ checkpoint512 (by decide +kernel)

private theorem checkpoint768 : Good 768 1340445515 :=
  scan_sound 128 640 1341979412 _ checkpoint640 (by decide +kernel)

private theorem checkpoint896 : Good 896 1339906058 :=
  scan_sound 128 768 1340445515 _ checkpoint768 (by decide +kernel)

private theorem checkpoint1024 : Good 1024 1344386236 :=
  scan_sound 128 896 1339906058 _ checkpoint896 (by decide +kernel)

private theorem checkpoint1152 : Good 1152 1338940046 :=
  scan_sound 128 1024 1344386236 _ checkpoint1024 (by decide +kernel)

private theorem checkpoint1280 : Good 1280 1339065700 :=
  scan_sound 128 1152 1338940046 _ checkpoint1152 (by decide +kernel)

private theorem checkpoint1408 : Good 1408 1346434949 :=
  scan_sound 128 1280 1339065700 _ checkpoint1280 (by decide +kernel)

private theorem checkpoint1536 : Good 1536 1345649540 :=
  scan_sound 128 1408 1346434949 _ checkpoint1408 (by decide +kernel)

private theorem checkpoint1664 : Good 1664 1347721239 :=
  scan_sound 128 1536 1345649540 _ checkpoint1536 (by decide +kernel)

private theorem checkpoint1792 : Good 1792 1340601411 :=
  scan_sound 128 1664 1347721239 _ checkpoint1664 (by decide +kernel)

private theorem checkpoint1920 : Good 1920 1340178990 :=
  scan_sound 128 1792 1340601411 _ checkpoint1792 (by decide +kernel)

private theorem checkpoint2048 : Good 2048 1341208405 :=
  scan_sound 128 1920 1340178990 _ checkpoint1920 (by decide +kernel)

theorem gram_upper_2048 (R : ℝ) (h : 1 ≤ R) (hr : R ≤ 2048) :
    gram (gramSupport R R) ≤ Real.log R + 1.48 := real_bound checkpoint2048 R h hr

end GramPrefix
end Legendre.P2.Gram
