import Legendre.FactorShell
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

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

private theorem floor_log_mass {l k : ℕ} (hlk : l ≤ k) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ l < p) :
    (∑ p ∈ P, Nat.log 2 p * (2 ^ k / p)) ≤ (k-l) * 2 ^ k := by
  have he : 2 ^ (k-l) * 2 ^ l = (2 : ℕ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hlk]
  have low : 2 ^ (∑ p ∈ P, Nat.log 2 p * (2 ^ k / p)) ≤ ∏ p ∈ P, p ^ (2 ^ k / p) := by
    rw [← prod_pow_eq_pow_sum]
    refine prod_le_prod (fun p _ => Nat.zero_le _) ?_
    intro p h
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (hp p h).1.ne_zero) _
  have hc := joint_charge (2 ^ (k-l)) hp
  have hu := unpack (2 ^ l) (k-l)
  rw [he] at hc hu
  have h := Nat.le_of_mul_le_mul_right ((Nat.le_of_dvd (Nat.factorial_pos _) hc).trans hu)
    (pow_pos (Nat.factorial_pos _) _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (low.trans h)

private theorem round_log_mass {k : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ k) :
    (∑ p ∈ P, Nat.log 2 p) ≤ 2 * 2 ^ k := by
  have hc : P ⊆ (range (2^k + 1)).filter Nat.Prime :=
    fun p h => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (hp p h).2), (hp p h).1⟩
  have hd : (∏ p ∈ P, p) ∣ primorial (2^k) :=
    prod_dvd_prod_of_subset P _ id hc
  have hlo : (2 : ℕ) ^ (∑ p ∈ P, Nat.log 2 p) ≤ ∏ p ∈ P, p := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun p _ => Nat.zero_le _) (fun p h =>
      Nat.pow_log_le_self _ (hp p h).1.ne_zero)
  have he := hlo.trans ((Nat.le_of_dvd (primorial_pos _) hd).trans (primorial_le_4_pow _))
  rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

/-- A logarithmic Mertens upper bound on any prime subset. -/
theorem log_mass {l k : ℕ} (hlk : l ≤ k) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ l < p ∧ p ≤ 2 ^ k) :
    (∑ p ∈ P, (Nat.log 2 p : ℚ) / p) ≤ (k : ℚ) - l + 2 := by
  have hc : (∑ p ∈ P, Nat.log 2 p * (2 ^ k / p + 1)) ≤ (k-l+2) * 2 ^ k := by
    simp only [mul_add,mul_one,sum_add_distrib,add_mul]
    exact Nat.add_le_add (floor_log_mass hlk (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩))
      (round_log_mass (fun p h => ⟨(hp p h).1,(hp p h).2.2⟩))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℚ)^k)
  rw [sum_mul]
  calc
    _ ≤ ((∑ p ∈ P, Nat.log 2 p * (2 ^ k / p + 1) : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun p h => ?_
      rw [Nat.cast_mul,div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [div_le_iff₀ (by exact_mod_cast (hp p h).1.pos : 0 < (p:ℚ)),mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ (2^k) (hp p h).1.pos).le
    _ ≤ _ := by
      have hh := Nat.cast_le (α := ℚ) |>.mpr hc
      push_cast [Nat.cast_sub hlk] at hh ⊢
      exact hh

/-- Integral deficit for one prime in the dyadic Richert weight. -/
def fee (b p : ℕ) := b - Nat.log 2 p

/-- Total logarithmic weight against the local densities 1/p. -/
def budget (P : Finset ℕ) (b : ℕ) : ℚ :=
  ∑ p ∈ P, (fee b p : ℚ) / p

private theorem step {l b : ℕ} (hlb : l ≤ b) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ l < p) :
    (b:ℚ) * budget P (b+1) ≤ (b+1:ℚ) * budget P b + ((b:ℚ)-l+3) := by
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
  have he : (b:ℚ)-l+3 = ((b+1:ℕ):ℚ)-l+2 := by push_cast; ring
  rw [he]
  refine log_mass (by omega : l ≤ b+1) ?_
  intro p h
  obtain ⟨hP,hb⟩ := mem_filter.mp h
  exact ⟨(hp p hP).1,(hp p hP).2, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hb))⟩

private theorem real_step {l b : ℝ} (hl : 0 < l) (hb : 0 < b) :
    (b+1) * (b * Real.log (b/l) - (l-3) * (b/l-1)) + (b-l+3) ≤
    b * ((b+1) * Real.log ((b+1)/l) - (l-3) * ((b+1)/l-1)) := by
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
    (budget P b : ℝ) ≤ b * Real.log ((b:ℝ)/l) - ((l:ℝ)-3) * ((b:ℝ)/l-1) := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  induction b,hlb using Nat.le_induction with
  | base =>
    have hz : budget P l = 0 := by
      refine sum_eq_zero fun p h => ?_
      have hs := Nat.le_log_of_pow_le (by decide : 1 < 2) (hp p h).2.le
      simp only [fee,Nat.sub_eq_zero_of_le hs,Nat.cast_zero,zero_div]
    simp [hz,hl'.ne']
  | succ b hb ih =>
    have h : (b:ℝ) * (budget P (b+1) : ℝ) ≤ (b+1:ℝ) * (budget P b : ℝ) + ((b:ℝ)-l+3) := by
      exact_mod_cast step hb hp
    have hb' : 0 < (b:ℝ) := by exact_mod_cast hl.trans_le hb
    rw [Nat.cast_add_one]
    apply le_of_mul_le_mul_left _ hb'
    exact h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (b:ℝ)+1)) _).trans
      (real_step hl' hb'))



/-- Shell endpoints i=0,...,13 correspond to lower cutoffs
2^((75−5i)k), with common top 2^(80k). Each rational below upper bounds
log(16/(15−i)); these constants are proved using the first twelve terms of
the positive exponential series. -/
private def quote : ℕ → ℚ
  | 0 => 646/10000
  | 1 => 1336/10000
  | 2 => 2077/10000
  | 3 => 2878/10000
  | 4 => 3748/10000
  | 5 => 4701/10000
  | 6 => 5754/10000
  | 7 => 6932/10000
  | 8 => 8267/10000
  | 9 => 9809/10000
  | 10 => 11632/10000
  | 11 => 13864/10000
  | 12 => 16740/10000
  | 13 => 20795/10000
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem quote_test :
    ∀ j : Fin 14, 0 ≤ quote j ∧
      16 / ((15-j.val:ℕ) : ℚ) ≤ ∑ t ∈ range 12, quote j ^ t / (Nat.factorial t : ℚ) := by
  decide +kernel

private theorem log_quote {j : ℕ} (hj : j ≤ 13) :
    Real.log (16 / ((15-j:ℕ):ℝ)) ≤ quote j := by
  obtain ⟨hl,hu⟩ := quote_test ⟨j,by omega⟩
  have ht : 0 < ((15-j:ℕ):ℝ) := by exact_mod_cast (show 0 < 15-j by omega)
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by exact_mod_cast hl : (0:ℝ) ≤ quote j) 12)
  have hc : ((16/((15-j:ℕ):ℚ):ℚ):ℝ) ≤ ((∑ t ∈ range 12, quote j ^ t / (Nat.factorial t : ℚ) : ℚ) : ℝ) := by exact_mod_cast hu
  push_cast at hc
  exact hc



/-- The arithmetic cutoff for shell j, in binary units. -/
def cutoff (k j : ℕ) := (75-5*j)*k

private def toll (j : ℕ) :=
  quote j - 1 + ((15-j:ℕ) : ℚ)/16 + 1/100000

private theorem component {k j : ℕ} (hk : 100000 ≤ k) (hj : j ≤ 13)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ cutoff k j < p) :
    budget P (80*k) ≤ (80:ℚ)*k*toll j := by
  let l := cutoff k j
  let b := 80*k
  let i := 15-j
  have hi : 2 ≤ i := by dsimp [i]; omega
  have hl : 10*k ≤ l := Nat.mul_le_mul_right _ (by omega : 10 ≤ 75-5*j)
  have hlb : l ≤ b := Nat.mul_le_mul_right _ (by omega : 75-5*j ≤ 80)
  have he : l = 5*i*k := by
    dsimp [i,l,cutoff]
    rw [show 75-5*j=5*(15-j) by omega]
  have hi' : (2:ℝ) ≤ i := by exact_mod_cast hi
  have hk' : (100000:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hi0 : 0 < (i:ℝ) := by linarith
  have hr : (b:ℝ)/l = 16/(i:ℝ) := by rw [he]; dsimp [b]; push_cast; field_simp; ring
  have h := budget_bound (by omega : 0 < l) hlb hp
  rw [hr] at h
  have hlog := log_quote hj
  have hx : (b:ℝ) * Real.log (16/(i:ℝ)) ≤ b * (quote j : ℝ) :=
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
  have hy : (budget P (80*k) : ℝ) ≤ 80*(k:ℝ)*(toll j : ℝ) := by
    refine h.trans ((sub_le_sub_right hx _).trans ?_)
    rw [he]
    change ((80*k:ℕ):ℝ) * (quote j:ℝ) - (((5*i*k:ℕ):ℝ)-3) * (16/(i:ℝ)-1) ≤
      80*(k:ℝ) * (((quote j - 1 + (i:ℚ)/16 + 1/100000 : ℚ):ℝ))
    push_cast
    field_simp
    nlinarith only [hi',hk',mul_le_mul_of_nonneg_left hk' hi0.le]
  exact_mod_cast hy

private def slack (j : ℕ) : ℚ := 4 * (51/100:ℚ)^j
private def delta (j : ℕ) : ℚ := slack j - slack (j+1)

private theorem delta_nonneg (j : ℕ) : 0 ≤ delta j := by
  unfold delta slack
  rw [pow_succ]
  linarith only [show 0 ≤ (51/100:ℚ)^j by positivity]

private def rate (k p j : ℕ) : ℚ :=
  (1 + slack j) + ∑ i ∈ range j, if 2 ^ cutoff k i < p then delta i else 0

private theorem afford {k p : ℕ} {u : ℚ}
    (h : ∀ j : ℕ, j ≤ 13 → p ≤ 2 ^ ((80-5*j)*k) → u ≤ 1 + slack j)
    (hp : p ≤ 2 ^ (80*k)) (j : ℕ) (hj : j ≤ 13) :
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
        rw [show 80-5*(j+1)=75-5*j by omega]
        exact le_of_not_gt hw)).trans
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => by
        split
        · exact delta_nonneg i
        · exact le_rfl)

private theorem total_rate {P : Finset ℕ} (k : ℕ) :
    (∑ p ∈ P, rate k p 13 * ((fee (80*k) p : ℚ) / p)) =
    (1+slack 13)*budget P (80*k) +
      ∑ i ∈ range 13, delta i * budget (P.filter (fun p => 2^cutoff k i < p)) (80*k) := by
  simp only [rate,add_mul,sum_mul,sum_add_distrib, budget, mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_filter]
  exact sum_congr rfl fun p _ => by split <;> simp

private theorem total_toll :
    (1+slack 13)*toll 13 + ∑ i ∈ range 13, delta i * toll i ≤ (317/250:ℚ) := by
  decide +kernel

/-- The total dyadic Richert budget with step-dependent precision. -/
theorem weighted_budget {k : ℕ} (hk : 100000 ≤ k)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2^(10*k) < p ∧ p ≤ 2^(80*k))
    {u : ℕ → ℚ} (h : ∀ p ∈ P, ∀ j : ℕ, j ≤ 13 → p ≤ 2 ^ ((80-5*j)*k) →
      u p ≤ 1 + 4*(51/100:ℚ)^j) :
    (∑ p ∈ P, u p * ((fee (80*k) p : ℚ) / p)) ≤ (80:ℚ)*k*(317/250) := by
  calc
    _ ≤ ∑ p ∈ P, rate k p 13 * ((fee (80*k) p : ℚ) / p) := by
      exact sum_le_sum fun p hh => mul_le_mul_of_nonneg_right
        (afford (h p hh) (hp p hh).2.2 _ le_rfl) (by positivity)
    _ = _ := total_rate k
    _ ≤ (1+slack 13)*((80:ℚ)*k*toll 13) +
        ∑ i ∈ range 13, delta i * ((80:ℚ)*k*toll i) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by unfold slack; positivity)
        exact component hk le_rfl (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩)
      · apply sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (delta_nonneg _)
        apply component hk (Nat.le_of_lt (mem_range.mp hi))
        intro p h
        obtain ⟨hP,hcut⟩ := mem_filter.mp h
        exact ⟨(hp p hP).1,hcut⟩
    _ = (80:ℚ)*k*((1+slack 13)*toll 13 + ∑ i ∈ range 13, delta i * toll i) := by
      rw [mul_add,mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left total_toll (by positivity)

end Legendre.WeightedShell

