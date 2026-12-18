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
    · rw [ite_eq_left hw,fee,fee,Nat.cast_sub (hw.trans (Nat.le_succ b)),Nat.cast_sub hw]
      push_cast
      ring
    · rw [ite_eq_right hw, fee, fee, Nat.sub_eq_zero_of_le (by omega : b+1 ≤ Nat.log 2 p),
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

/-- A rational logarithm quote with an explicit rounding allowance.
Keep the width factor b−l in the correction for short terminal shells. -/
theorem budget_quote_at {k b l : ℕ} (hl : 0 < l) (hk : 0 < k) (hlb : l ≤ b)
    {ε q : ℚ} (he : 12 * ((b:ℚ)-l) ≤ 5 * ε * b * l * k) (hq : 0 ≤ q)
    (ht : (b:ℚ)/l ≤ ∑ t ∈ range 12, q ^ t / (Nat.factorial t : ℚ))
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ (l*k) < p) :
    budget P (b*k) ≤ (b:ℚ)*k*(q - 1 + (l:ℚ)/b + ε) := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hl0 : 0 < (l:ℝ) := by exact_mod_cast hl
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast hl.trans_le hlb
  have hlog : Real.log ((b:ℝ)/l) ≤ q := by
    have hv : 0 < (b:ℚ)/l := by
      exact div_pos (by exact_mod_cast (show 0 < b by omega)) (by exact_mod_cast (show 0 < l by omega))
    have hc := exp_quote hv hq ht
    push_cast at hc
    exact hc
  have h := budget_bound (Nat.mul_pos (by omega) (by omega)) (Nat.mul_le_mul_right k hlb) hp
  have hr : ((b*k:ℕ):ℝ)/(l*k:ℕ) = (b:ℝ)/l := by push_cast; field_simp
  rw [hr] at h
  have hy : (budget P (b*k) : ℝ) ≤ (b:ℝ)*k*((q:ℝ) - 1 + (l:ℝ)/b + (ε:ℝ)) := by
    refine h.trans ((sub_le_sub_right (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)) _).trans ?_)
    push_cast
    field_simp
    have hc : 12 * ((b:ℝ)-l) ≤ 5 * (ε:ℝ) * b * l * k := by exact_mod_cast he
    linarith only [hc]
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact hy

/-- A rational upper certificate for a scaled logarithmic shell.
The truncated positive exponential series certifies the logarithm,
and the small final term pays the binary rounding cost. -/
theorem budget_quote {k b l : ℕ} (hk : 100000 ≤ k) (hl : 4 ≤ l) (hlb : l ≤ b)
    {q : ℚ} (hq : 0 ≤ q)
    (ht : (b:ℚ)/l ≤ ∑ t ∈ range 12, q ^ t / (Nat.factorial t : ℚ))
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ (l*k) < p) :
    budget P (b*k) ≤ (b:ℚ)*k*(q - 1 + (l:ℚ)/b + 1/100000) := by
  refine budget_quote_at (by omega) (by omega) hlb ?_ hq ht hp
  have h₁ : (4:ℚ) ≤ l := by exact_mod_cast hl
  have h₂ : (100000:ℚ) ≤ k := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg (α:=ℚ) b),
    Nat.cast_nonneg (α:=ℚ) b,Nat.cast_nonneg (α:=ℚ) l]

/-- Summing the log-mass bound up to each intermediate exponent. -/
private theorem moment {l b : ℕ} (hlb : l ≤ b) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2^l < p) :
    (∑ p ∈ P, ((b - Nat.log 2 p : ℕ) : ℚ) * ((Nat.log 2 p : ℚ) / p)) ≤
      ((b:ℚ)-l) * ((b:ℚ)-l+5) / 2 := by
  induction b, hlb using Nat.le_induction with
  | base =>
    have hz : (∑ p ∈ P, ((l - Nat.log 2 p : ℕ) : ℚ) * ((Nat.log 2 p : ℚ) / p)) = 0 := by
      refine sum_eq_zero fun p h => ?_
      have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (hp p h).2.le
      simp only [Nat.sub_eq_zero_of_le hl,Nat.cast_zero,zero_mul]
    rw [hz,sub_self,zero_mul,zero_div]
  | succ b hb ih =>
    have hstep : (∑ p ∈ P, ((b+1 - Nat.log 2 p : ℕ) : ℚ) * ((Nat.log 2 p : ℚ) / p)) =
        (∑ p ∈ P, ((b - Nat.log 2 p : ℕ) : ℚ) * ((Nat.log 2 p : ℚ) / p)) +
          ∑ p ∈ P.filter (fun p => Nat.log 2 p ≤ b), (Nat.log 2 p : ℚ) / p := by
      rw [sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      split
      · rename_i h
        rw [show b+1-Nat.log 2 p = (b-Nat.log 2 p)+1 by omega,Nat.cast_add_one,add_mul,one_mul]
      · simp only [Nat.sub_eq_zero_of_le (by omega : b+1 ≤ Nat.log 2 p),
          Nat.sub_eq_zero_of_le (by omega : b ≤ Nat.log 2 p),Nat.cast_zero,zero_mul,add_zero]
    have hsub : ∀ p ∈ P.filter (fun p => Nat.log 2 p ≤ b),
        p.Prime ∧ 2^l < p ∧ p ≤ 2^(b+1) := by
      intro p h
      obtain ⟨hP,hb⟩ := mem_filter.mp h
      exact ⟨(hp p hP).1,(hp p hP).2,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le.trans
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hb))⟩
    rw [hstep]
    refine (add_le_add ih (FactorShell.log_mass (by omega : l ≤ b+1) hsub)).trans ?_
    push_cast
    linarith

/-- The chord through the endpoints majorizes A/t − B for L ≤ t ≤ U.
The difference after clearing denominators is A(t−L)(U−t). -/
private theorem trapezoid {l b : ℕ} (hlb : l ≤ b) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2^l < p ∧ p ≤ 2^b)
    {A B : ℚ} (ha : 0 ≤ A) (hu : B*b ≤ A) :
    (l:ℚ)*b*(∑ p ∈ P, (A-B*Nat.log 2 p)/(p:ℚ)) ≤
      l*(A-B*b)*((b:ℚ)-l+2) + A*((b:ℚ)-l)*((b:ℚ)-l+5)/2 := by
  have hm : (∑ p ∈ P, (Nat.log 2 p : ℚ) / p) ≤ (b:ℚ)-l+2 := by
    linarith only [FactorShell.log_mass hlb hp]
  rw [show A*((b:ℚ)-l)*((b:ℚ)-l+5)/2 = A*(((b:ℚ)-l)*((b:ℚ)-l+5)/2) by ring]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left hm (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu)))
    (mul_le_mul_of_nonneg_left
      (moment hlb (P := P) (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩)) ha))
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p h
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (hp p h).2.1.le
  have hb : Nat.log 2 p ≤ b :=
    (Nat.log_mono_right (hp p h).2.2).trans_eq (Nat.log_pow (by decide) _)
  rw [Nat.cast_sub hb,mul_div_assoc',mul_div_assoc',mul_div_assoc',mul_div_assoc',← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hlo : (l:ℚ) ≤ Nat.log 2 p := by exact_mod_cast hl
  have hhi : (Nat.log 2 p:ℚ) ≤ b := by exact_mod_cast hb
  linarith only [mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi))]

/-- Trapezoidal mass of the logarithmic band (i+40,i+41]. -/
def chord (i : ℕ) : ℚ := (2*(i:ℚ)+81)/(2*((i:ℚ)+40)*((i:ℚ)+41))

private theorem scale_pos {k : ℕ} {e : ℚ} (hk : 5 ≤ (e-1)*k) : (0:ℚ) < k := by
  exact_mod_cast (show 0 < k by
    by_contra! h
    rw [show k = 0 by omega] at hk
    norm_num at hk)

private theorem band_mass {i k : ℕ} {e : ℚ} (hk : 5 ≤ (e-1)*k) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2^((i+40)*k) < p ∧ p ≤ 2^((i+41)*k))
    {A B : ℚ} (ha : 0 ≤ A) (hu : B*((i:ℚ)+41) ≤ A) :
    (∑ p ∈ P, (A-B/k*Nat.log 2 p)/(p:ℚ)) ≤ (A*chord i-B)*e := by
  have hk0 := scale_pos hk
  have he := trapezoid (Nat.mul_le_mul_right _ (by omega : i+40 ≤ i+41)) hp ha
    (B:=B/k) (by push_cast; field_simp; linarith only [hu])
  push_cast at he
  rw [show B/(k:ℚ)*(((i:ℚ)+41)*k) = B*((i:ℚ)+41) by field_simp] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((i:ℚ)+40)*k*(((i:ℚ)+41)*k))
  refine he.trans ?_
  have hchord : ((i:ℚ)+40)*k*(((i:ℚ)+41)*k)*(A*chord i-B) =
      (((i:ℚ)+40)*(A-B*((i:ℚ)+41))+A/2)*k^2 := by
    unfold chord
    field_simp
    ring
  rw [← mul_assoc _ (_-_),hchord]
  have hv := mul_nonneg (by positivity : 0 ≤ (i:ℚ)+40) (sub_nonneg.mpr hu)
  have hf : 0 ≤ (e-1)*k - 5 := by linarith
  have hg : 0 ≤ (e-1)*k - 2 := by linarith
  linarith only [mul_nonneg (mul_nonneg hv hg) hk0.le, mul_nonneg (mul_nonneg ha hf) hk0.le]

/-- Dyadic charge of any prime incidences, for a nonnegative affine
weight in the integral logarithm. Taking A = 1, B = 0 counts incidences;
taking A = y, B = 1 counts the Richert deficit in units of k. -/
theorem weighted_budget {k i : ℕ} {e : ℚ} (hk : 5 ≤ (e-1)*k)
    {A B M : ℚ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : B*((i:ℚ)+40) ≤ A) (hm : 0 ≤ M)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^((i+40)*k))
    {W F : ℕ → ℚ} (hz : ∀ p ∈ P, p ≤ 2^(40*k) → W p = 0)
    (hf : ∀ j < i, 0 ≤ F j)
    (hc : ∀ j < i, ∀ p ∈ P, p ≤ 2^((j+41)*k) → W p ≤ F j*M/p) :
    (∑ p ∈ P, W p*(A-B/k*Nat.log 2 p)) ≤
      (∑ j ∈ range i, F j*(A*chord j-B))*e*M := by
  induction i generalizing P with
  | zero =>
    simp only [range_zero,sum_empty,zero_mul]
    exact le_of_eq (sum_eq_zero fun p h => by rw [hz p h (hp p h).2,zero_mul])
  | succ i ih =>
    let L := P.filter (· ≤ 2^((i+40)*k))
    have hsub : L ⊆ P := filter_subset _ _
    have hl := ih (le_trans (mul_le_mul_of_nonneg_left
      (by push_cast; linarith : (i:ℚ)+40 ≤ ((i+1:ℕ):ℚ)+40) hb) hu)
      (P:=L) (fun p h => ⟨(hp p (hsub h)).1,(mem_filter.mp h).2⟩)
      (fun p h => hz p (hsub h)) (fun j hj => hf j (by omega))
      (fun j hj p h => hc j (by omega) p (hsub h))
    have hr : ∀ p ∈ P \ L, p.Prime ∧ 2^((i+40)*k) < p ∧ p ≤ 2^((i+41)*k) := by
      intro p h
      obtain ⟨hp',hno⟩ := mem_sdiff.mp h
      exact ⟨(hp p hp').1,lt_of_not_ge (fun h => hno (mem_filter.mpr ⟨hp',h⟩)),
        (hp p hp').2⟩
    rw [← sum_sdiff hsub,sum_range_succ,add_comm]
    conv_rhs => rw [add_mul,add_mul]
    refine add_le_add hl ?_
    have hu' : B*((i:ℚ)+41) ≤ A := by push_cast at hu; linarith only [hu]
    have hpos : 0 ≤ F i*M := mul_nonneg (hf i (by omega)) hm
    calc
      _ ≤ ∑ p ∈ P \ L, F i*M*((A-B/k*Nat.log 2 p)/(p:ℚ)) := by
        apply sum_le_sum
        intro p h
        have hlog : Nat.log 2 p ≤ (i+41)*k :=
          (Nat.log_mono_right (hr p h).2.2).trans_eq (Nat.log_pow (by decide) _)
        have hsign : 0 ≤ A-B/k*Nat.log 2 p := by
          refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr hlog : (Nat.log 2 p:ℚ) ≤ (((i+41)*k:ℕ):ℚ))
            (div_nonneg hb (Nat.cast_nonneg _))).trans ?_)
          have hk0 := scale_pos hk
          push_cast
          field_simp
          linarith only [hu']
        rw [←mul_div_assoc,←div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right (hc i (by omega) p (mem_sdiff.mp h).1
          (hr p h).2.2) hsign
      _ ≤ F i*M*((A*chord i-B)*e) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (band_mass hk hr ha hu') hpos
      _ = _ := by ring

end Legendre.WeightedShell
