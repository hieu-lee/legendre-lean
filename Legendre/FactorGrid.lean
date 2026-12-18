import Legendre.Dyadic
import Legendre.AggregateError

/-!
# Error reserve for a product sieve

The signed dyadic estimate has room for many successive logarithmic losses.
Retain that room here, including when a channel starts with the unit label.
-/

open Finset
namespace Legendre.LinearSieve.Factor
open Legendre.Reciprocal Legendre.Rough

set_option exponentiation.threshold 40100 in
private theorem reserve {m t : ℕ} (hm : 1000000000 ≤ m) (ht : t ≤ 11000*m) :
    2049*(t+1)^4*t^40005 ≤ 2^(m/3-1) := by
  have grow (q : ℕ) (hq : 40 ≤ q) : 2000000000*(q+1) ≤ 2^q := by
    induction q,hq using Nat.le_induction with
    | base => norm_num
    | succ q _ ih => rw [pow_succ]; omega
  let q := (m/3-13)/40009
  have he : t+1 ≤ 2^q := by
    refine le_trans ?_ (grow q (by unfold q; omega))
    unfold q
    omega
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ t) 40005)) ?_
  rw [mul_assoc, ← pow_add]
  refine le_trans (Nat.mul_le_mul (by decide : 2049 ≤ 2^12)
    (Nat.pow_le_pow_left he (4+40005))) ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold q; omega)

private theorem active {u v n k r a x : ℕ} (hm : 1000000000 ≤ k) (seg : Segment k n a x r)
    (h : admissible (Nat.log 2 n) (k+r) u v)
    {P : Finset ℕ} (hp : ∀ p ∈ P, 1 < p ∧ p ≤ 2^u)
    {w : ℕ → ℚ} (hw : ∀ p ∈ P, |w p| ≤ 1) :
    (∑ d ∈ Icc 1 (2^v), |B a x P w d ∅ - X x P w/d|) ≤
      x / ((Nat.log 2 n:ℚ)^40005) := by
  let t := Nat.log 2 n
  let D := Icc 1 (2^v : ℕ)
  let R := ∑ d ∈ D, |B a x P w d ∅ - X x P w/d|
  have ht0 : 0 < t := by unfold t; have := seg.deep; omega
  have hn₁ : 2^t ≤ n := Nat.pow_log_le_self _ seg.pos.ne'
  have hn₂ : n+1 ≤ 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hlo : (2:ℝ)^(2*t-1) ≤ (a:ℝ)*((1:ℕ):ℝ) := by
    rw [Nat.cast_one,mul_one]
    suffices 2^(2*t-1) ≤ a by exact_mod_cast this
    refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le (2*t) 1)) ?_
    rw [mul_comm 2 t,pow_mul]
    exact (Nat.pow_le_pow_left hn₁ 2).trans seg.left
  have hhi : ((a:ℝ)+x)*((1:ℕ):ℝ) ≤ 2^(2*t+5) := by
    rw [Nat.cast_one,mul_one]
    suffices a+x ≤ 2^(2*t+5) by exact_mod_cast this
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : (t+1)*2 ≤ 2*t+5))
    rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left hn₂ 2)
    nlinarith only [seg.right]
  have hwid : (2:ℝ)^(t-r) ≤ (a:ℝ)+x-a := by
    rw [add_sub_cancel_left]
    suffices 2^(t-r) ≤ x by exact_mod_cast this
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2^r)
    rw [←pow_add,Nat.sub_add_cancel (by unfold admissible at h; unfold t; omega : r ≤ t)]
    exact hn₁.trans seg.width
  obtain ⟨β,hβ,hR⟩ := aggregate_discrepancy a x D P w
  have hw' : ∀ p ∈ P, |(w p:ℝ)| ≤ 1 := fun p hp => by exact_mod_cast hw p hp
  have hsum := dyadic_scaled (fun _ => 0) (by omega : 800 ≤ k) (reserve hm seg.top)
    (by decide : 0 < 1) (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) hlo hhi hwid h
    hp (Subset.refl D) hw' hβ
  simp only [add_sub_cancel_left,add_zero,Nat.cast_pow] at hsum
  have he : (R:ℝ) * (t:ℝ)^40005 ≤ x := by
    unfold R
    rw [hR,mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans hsum
  exact (le_div_iff₀ (by positivity : 0 < (t:ℚ)^40005)).mpr (by exact_mod_cast he)

set_option exponentiation.threshold 40100 in
private theorem unit {v n k r a x : ℕ} (hm : 1000000000 ≤ k) (seg : Segment k n a x r)
    (hv : v ≤ 9997*k) : (2:ℚ)^v ≤ x / ((Nat.log 2 n:ℚ)^40005) := by
  let t := Nat.log 2 n
  have ht0 : 0 < t := by unfold t; have := seg.deep; omega
  have hs : t^40005 ≤ 2^(k/3-1) := by
    refine le_trans ?_ (reserve hm seg.top)
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have he : 2^v*t^40005 ≤ x := by
    refine (Nat.mul_le_mul_left _ hs).trans (le_trans ?_ seg.wide)
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (le_div_iff₀ (by positivity : 0 < (t:ℚ)^40005)).mpr (by exact_mod_cast he)

private theorem with_unit {u v n k r a x : ℕ} (hm : 1000000000 ≤ k) (seg : Segment k n a x r)
    (h : admissible (Nat.log 2 n) (k+r) u v) (hv : v ≤ 9997*k)
    {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2^u)
    {w : ℕ → ℚ} (hw : ∀ p ∈ P, |w p| ≤ 1) :
    (∑ d ∈ Icc 1 (2^v), |B a x P w d ∅ - X x P w/d|) ≤
      2 * (x / ((Nat.log 2 n:ℚ)^40005)) := by
  let Q := P.erase 1
  have hq : ∀ p ∈ Q, 1 < p ∧ p ≤ 2^u := by
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_erase.mp h
    have := hp p h₂
    omega
  have ha := active hm seg h hq (w:=w) (fun p h => hw p (mem_erase.mp h).2)
  rw [two_mul]
  by_cases h₁ : 1 ∈ P
  · have hb : ∀ d ∈ Icc 1 (2^v), |B a x P w d ∅ - X x P w/d| ≤
        |B a x Q w d ∅ - X x Q w/d| + 1 := by
      intro d hd
      have hh := error_crude (S:=∅) (by simp [primes])
        (aligned_div (aligned_add a x) (mem_Icc.mp hd).1)
      simp only [error, card_empty, pow_zero, density, prod_empty, mul_one] at hh
      have he : B a x P w d ∅ - X x P w/d =
          B a x Q w d ∅ - X x Q w/d +
          w 1*((sift ∅ (a/d) ((a+x)/d)).card - (x:ℚ)/d) := by
        unfold B X Q
        rw [←sum_erase_add P _ h₁,←sum_erase_add P (fun p => w p/p) h₁]
        simp only [one_mul,Nat.cast_one,div_one]
        ring
      rw [he]
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul]
      exact ((mul_le_of_le_one_left (abs_nonneg _) (hw 1 h₁)).trans hh)
    refine (sum_le_sum hb).trans ?_
    rw [sum_add_distrib,sum_const,Nat.card_Icc,nsmul_eq_mul,mul_one]
    simp only [Nat.add_sub_cancel,Nat.cast_pow,Nat.cast_ofNat]
    exact add_le_add ha (unit hm seg hv)
  · rw [show Q = P from erase_eq_of_notMem h₁] at ha
    exact ha.trans (le_add_of_nonneg_right (by positivity))

theorem grid {u v n k r a x : ℕ} (hm : 1000000000 ≤ k) (seg : Segment k n a x r)
    (h : admissible (Nat.log 2 n) (k+r) u v) (hv : v ≤ 9997*k)
    {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2^u)
    {w : ℕ → ℚ} {T : ℚ} (hT : 0 < T) (hw : ∀ p ∈ P, |w p| ≤ T) :
    (∑ d ∈ Icc 1 (2^v), |B a x P w d ∅ - X x P w/d|) ≤
      T * (2 * (x / ((Nat.log 2 n:ℚ)^40005))) := by
  let g := fun p => w p/T
  have hg (p : ℕ) (h : p ∈ P) : |g p| ≤ 1 := by
    rw [show g p = w p / T from rfl,abs_div,abs_of_pos hT]
    exact (div_le_iff₀ hT).mpr (by simpa using hw p h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (with_unit hm seg h hv hp hg) hT.le)
  rw [mul_sum]
  refine sum_le_sum fun d _ => le_of_eq ?_
  rw [←abs_of_pos hT,←abs_mul]
  congr 1
  have he : T*B a x P g d ∅ = B a x P w d ∅ := by
    unfold B g
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by rw [←mul_assoc,mul_div_cancel₀ _ hT.ne']
  have hf : T*X x P g = X x P w := by
    unfold X g
    rw [mul_left_comm,mul_sum]
    exact congrArg ((x:ℚ)*·) (sum_congr rfl fun p _ => by
      rw [←mul_div_assoc,mul_div_cancel₀ _ hT.ne'])
  rw [mul_sub,he,←mul_div_assoc,hf]

end Legendre.LinearSieve.Factor
