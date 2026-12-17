import Legendre.SliceCost
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A finite budget for dyadic logarithmic weights

Use the simultaneous factorial charge from Legendre.FactorShell with the
actual binary log at each prime, before summation by parts. This bounds
the Richert deficit for any retained subset of a prime shell. The formula
uses no asymptotic prime-number estimate. The real log occurs only in a
bound for a rational harmonic sum, not in the weights themselves.
-/

namespace Legendre.WeightedShell
open Finset FactorShell
open LinearSieve (sliceRate)

/-- Integral deficit for one prime in the dyadic Richert weight. -/
def fee (b p : ℕ) := b - Nat.log 2 p

/-- Total logarithmic weight against the local densities 1/p. -/
def budget (P : Finset ℕ) (b : ℕ) : ℚ :=
  ∑ p ∈ P, (fee b p : ℚ) / p

private theorem step {l b : ℕ} (hlb : l ≤ b) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ l < p) :
    (b:ℚ) * budget P (b+1) ≤ (b+1:ℚ) * budget P b + ((b:ℚ)-l+12/5) := by
  have h : (b:ℚ) * budget P (b+1) = (b+1:ℚ) * budget P b +
      ∑ p ∈ P.filter (fun p => Nat.log 2 p ≤ b), (Nat.log 2 p : ℚ) / p := by
    unfold budget
    rw [mul_sum,mul_sum,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hw : Nat.log 2 p ≤ b
    · rw [if_pos hw,fee,fee,Nat.cast_sub (hw.trans (Nat.le_succ b)),Nat.cast_sub hw]
      push_cast
      ring
    · rw [if_neg hw, fee, fee, Nat.sub_eq_zero_of_le (by omega : b+1 ≤ Nat.log 2 p),
        Nat.sub_eq_zero_of_le (by omega : b ≤ Nat.log 2 p)]
      simp
  rw [h]
  apply add_le_add_right
  have he : (b:ℚ)-l+12/5 = ((b+1:ℕ):ℚ)-l+7/5 := by push_cast; ring
  rw [he]
  refine log_mass (by omega : l ≤ b+1) ?_
  intro p h
  obtain ⟨hP,hb⟩ := mem_filter.mp h
  exact ⟨(hp p hP).1,(hp p hP).2, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hb))⟩

private theorem real_step {l b : ℝ} (hl : 0 < l) (hb : 0 < b) :
    (b+1) * (b * Real.log (b/l) - (l-12/5) * (b/l-1)) + (b-l+12/5) ≤
    b * ((b+1) * Real.log ((b+1)/l) - (l-12/5) * ((b+1)/l-1)) := by
  have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < (b+1)/b)
  rw [Real.log_div (by positivity) hb.ne',inv_div] at h
  rw [Real.log_div hb.ne' hl.ne',Real.log_div (by positivity) hl.ne']
  have hv : b ≤ b*(b+1)*(Real.log (b+1)-Real.log b) := by
    have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ b*(b+1))
    have ht : b*(b+1)*(1-b/(b+1)) = b := by field_simp; ring
    exact ht.symm.trans_le hh
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hv hl.le]

/-- Summation by parts with only one endpoint rounding constant. -/
theorem budget_bound {l b : ℕ} (hl : 0 < l) (hlb : l ≤ b) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ l < p) :
    (budget P b : ℝ) ≤ b * Real.log ((b:ℝ)/l) - ((l:ℝ)-12/5) * ((b:ℝ)/l-1) := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  induction b,hlb using Nat.le_induction with
  | base =>
    have hz : budget P l = 0 := by
      refine sum_eq_zero fun p h => ?_
      have hs := Nat.le_log_of_pow_le (by decide : 1 < 2) (hp p h).2.le
      simp only [fee,Nat.sub_eq_zero_of_le hs,Nat.cast_zero,zero_div]
    simp [hz,hl'.ne']
  | succ b hb ih =>
    have h : (b:ℝ) * (budget P (b+1) : ℝ) ≤ (b+1:ℝ) * (budget P b : ℝ) + ((b:ℝ)-l+12/5) := by
      have hu := (Rat.cast_le (K:=ℝ)).mpr (step hb hp)
      push_cast at hu
      exact hu
    have hb' : 0 < (b:ℝ) := by exact_mod_cast hl.trans_le hb
    rw [Nat.cast_add_one]
    apply le_of_mul_le_mul_left _ hb'
    exact h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (b:ℝ)+1)) _).trans
      (real_step hl' hb'))

/-- A rational lower certificate for exp gives an upper bound for log. -/
theorem exp_quote {v d : ℚ} (hv : 0 < v) (hd : 0 ≤ d)
    (hh : v ≤ ∑ t ∈ range 12, d^t / (Nat.factorial t : ℚ)) :
    Real.log v ≤ (d:ℝ) := by
  have hp : (0:ℝ) < v := by exact_mod_cast hv
  apply (Real.log_le_iff_le_exp hp).mpr
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by exact_mod_cast hd : (0:ℝ) ≤ d) 12)
  exact_mod_cast hh

/-- A rational upper certificate for a scaled logarithmic shell.
The truncated positive exponential series certifies the logarithm,
and the small final term pays the binary rounding cost. -/
theorem budget_quote {k b l : ℕ} (hk : 100000 ≤ k) (hl : 4 ≤ l) (hlb : l ≤ b)
    {q : ℚ} (hq : 0 ≤ q)
    (ht : (b:ℚ)/l ≤ ∑ t ∈ range 12, q ^ t / (Nat.factorial t : ℚ))
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ (l*k) < p) :
    budget P (b*k) ≤ (b:ℚ)*k*(q - 1 + (l:ℚ)/b + 1/100000) := by
  have hl' : (4:ℝ) ≤ l := by exact_mod_cast hl
  have hb' : (l:ℝ) ≤ b := by exact_mod_cast hlb
  have hk' : (100000:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hl0 : 0 < (l:ℝ) := by linarith
  have hb0 : 0 < (b:ℝ) := by linarith
  have hlog : Real.log ((b:ℝ)/l) ≤ q := by
    have hv : 0 < (b:ℚ)/l := by
      exact div_pos (by exact_mod_cast (show 0 < b by omega)) (by exact_mod_cast (show 0 < l by omega))
    have hc := exp_quote hv hq ht
    push_cast at hc
    exact hc
  have h := budget_bound (Nat.mul_pos (by omega) (by omega)) (Nat.mul_le_mul_right k hlb) hp
  have hr : ((b*k:ℕ):ℝ)/(l*k:ℕ) = (b:ℝ)/l := by push_cast; field_simp
  rw [hr] at h
  have hy : (budget P (b*k) : ℝ) ≤ (b:ℝ)*k*((q:ℝ) - 1 + (l:ℝ)/b + 1/100000) := by
    refine h.trans ((sub_le_sub_right (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)) _).trans ?_)
    push_cast
    field_simp
    have hc := mul_le_mul hl' hk' (by norm_num) hl0.le
    nlinarith only [mul_le_mul_of_nonneg_left hc hb0.le, hb0, hl0]
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact hy

/-- The jth nested shell has lower cutoff 2^((190−5j)k) and common
top 2^(195k). These rational upper bounds on log(39/(38−j)) are proved
using the first twelve terms of the positive exponential series. -/
private def quote (j : ℕ) : ℚ :=
  (([2599,5266,8006,10823,13722,16707,19784,22959,26238,29628,33137,
     36774,40548,44470,48552,52808,57253,61905,66784,71914,77320,83036,
     89099,95553,102452,109863,117867,126568,136099,146635,158414] : List ℕ).getD j 0 : ℚ) / 100000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem quote_test :
    ∀ j : Fin 31, 0 ≤ quote j ∧
      195 / ((190-5*j.val:ℕ) : ℚ) ≤ ∑ t ∈ range 12, quote j ^ t / (Nat.factorial t : ℚ) := by
  decide +kernel

/-- The arithmetic cutoff for shell j, in binary units. -/
def cutoff (k j : ℕ) := (190-5*j)*k

private def toll (j : ℕ) :=
  quote j - 1 + ((190-5*j:ℕ) : ℚ)/195 + 1/100000

private theorem component {k j : ℕ} (hk : 100000 ≤ k) (hj : j ≤ 30)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ cutoff k j < p) :
    budget P (195*k) ≤ (195:ℚ)*k*toll j := by
  obtain ⟨hl,hu⟩ := quote_test ⟨j,by omega⟩
  exact budget_quote hk (l:=190-5*j) (b:=195) (by omega) (by omega) hl hu hp

private def delta (j : ℕ) : ℚ := sliceRate j - sliceRate (j+1)

private theorem delta_nonneg {j : ℕ} (hj : j < 30) : 0 ≤ delta j := by
  have hh : ∀ i : Fin 30, 0 ≤ delta i := by decide +kernel
  exact hh ⟨j,hj⟩

private def rate (k p j : ℕ) : ℚ :=
  sliceRate j + ∑ i ∈ range j, if 2 ^ cutoff k i < p then delta i else 0

private theorem afford {k p : ℕ} {u : ℚ}
    (h : ∀ j : ℕ, j ≤ 30 → p ≤ 2 ^ ((195-5*j)*k) → u ≤ sliceRate j)
    (hp : p ≤ 2 ^ (195*k)) (j : ℕ) (hj : j ≤ 30) :
    u ≤ rate k p j := by
  induction j with
  | zero => simpa [rate] using h 0 (by decide) hp
  | succ j ih =>
    by_cases hw : 2 ^ cutoff k j < p
    · have he : rate k p (j+1) = rate k p j := by
        unfold rate
        rw [sum_range_succ, if_pos hw, delta]
        ring
      rw [he]
      exact ih (by omega)
    · apply (h _ hj (by
        rw [show 195-5*(j+1)=190-5*j by omega]
        exact le_of_not_gt hw)).trans
      exact le_add_of_nonneg_right (sum_nonneg fun i hi => by
        split
        · exact delta_nonneg ((mem_range.mp hi).trans_le hj)
        · exact le_rfl)

private theorem total_rate {P : Finset ℕ} (k : ℕ) :
    (∑ p ∈ P, rate k p 30 * ((fee (195*k) p : ℚ) / p)) =
    sliceRate 30*budget P (195*k) +
      ∑ i ∈ range 30, delta i * budget (P.filter (fun p => 2^cutoff k i < p)) (195*k) := by
  simp only [rate,add_mul,sum_mul,sum_add_distrib, budget, mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_filter]
  exact sum_congr rfl fun p _ => by split <;> simp

private theorem total_toll :
    sliceRate 30*toll 30 + ∑ i ∈ range 30, delta i * toll i ≤ (4441/4000:ℚ) := by
  decide +kernel

/-- The total dyadic Richert budget with step-dependent precision. -/
theorem weighted_budget {k : ℕ} (hk : 100000 ≤ k)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2^(40*k) < p ∧ p ≤ 2^(195*k))
    {u : ℕ → ℚ} (h : ∀ p ∈ P, ∀ j : ℕ, j ≤ 30 → p ≤ 2 ^ ((195-5*j)*k) →
      u p ≤ sliceRate j) :
    (∑ p ∈ P, u p * ((fee (195*k) p : ℚ) / p)) ≤ (195:ℚ)*k*(4441/4000) := by
  calc
    _ ≤ ∑ p ∈ P, rate k p 30 * ((fee (195*k) p : ℚ) / p) := by
      exact sum_le_sum fun p hh => mul_le_mul_of_nonneg_right
        (afford (h p hh) (hp p hh).2.2 _ le_rfl) (by positivity)
    _ = _ := total_rate k
    _ ≤ sliceRate 30*((195:ℚ)*k*toll 30) +
        ∑ i ∈ range 30, delta i * ((195:ℚ)*k*toll i) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by decide +kernel)
        exact component hk le_rfl (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩)
      · apply sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (delta_nonneg (mem_range.mp hi))
        apply component hk (Nat.le_of_lt (mem_range.mp hi))
        intro p h
        obtain ⟨hP,hcut⟩ := mem_filter.mp h
        exact ⟨(hp p hP).1,hcut⟩
    _ = (195:ℚ)*k*(sliceRate 30*toll 30 + ∑ i ∈ range 30, delta i * toll i) := by
      rw [mul_add,mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left total_toll (by positivity)

end Legendre.WeightedShell
