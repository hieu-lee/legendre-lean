import Legendre.MaxShift.Grid
import Legendre.AggregateError
open Finset
namespace Legendre.SquareShift
open Legendre.LinearSieve Legendre.Rough
noncomputable section

/-- The order-independent enlarged Fourier box. -/
def Cap (k u v : ℕ) := (u ≤ 9997*k ∧ v ≤ 2620*k) ∨ (v ≤ 9997*k ∧ u ≤ 2620*k)

private lemma mask_grid {k t u v : ℕ} {X Y : ℝ} (a b : ℕ→ℝ) (hk : 1000000000 ≤ k)
    (ht₀ : 10000*k ≤ t) (ht₁ : t ≤ 11000*k) (hX : ((2:ℝ)^t)^2 ≤ X) (hY : Y ≤ 32*((2:ℝ)^t)^2)
    (hwidth : (2:ℝ)^t ≤ (Y-X)*(2:ℝ)^k) (hu : u ≤ 9997*k) (hv : v ≤ 2620*k)
    {P D : Finset ℕ} (hP : P ⊆ Icc 1 (2^u)) (hD : D ⊆ Icc 1 (2^v))
    (ha : ∀u∈P, |a u| ≤ 1) (hb : ∀v∈D, |b v| ≤ 1) :
    (t:ℝ)^40005 * |∑ p ∈ P, ∑ d ∈ D, delta X Y a b p d| ≤ Y-X := by
  let A (p : ℕ) := if p∈P then a p else 0
  let B (d : ℕ) := if d∈D then b d else 0
  have hA (p : ℕ) : |A p| ≤ 1 := by by_cases h : p∈P <;> simp [A,h,ha]
  have hB (d : ℕ) : |B d| ≤ 1 := by by_cases h : d∈D <;> simp [B,h,hb]
  have he : (∑ p ∈ P, ∑ d ∈ D, delta X Y a b p d) = ∑ p ∈ Icc 1 (2^u), ∑ d ∈ Icc 1 (2^v), delta X Y A B p d := by
    refine Eq.trans ?_ (sum_subset hP (fun p _ h => by simp [delta,A,h]))
    refine sum_congr rfl fun p hp => ?_
    refine Eq.trans ?_ (sum_subset hD fun d _ h => by simp [delta,B,h])
    exact sum_congr rfl fun d hd => by simp [delta,A,B,hp,hd]
  rw [he]; exact extended_signed A B hk ht₀ ht₁ hX hY hwidth hu hv hA hB

private lemma mask_switch {k t u v : ℕ} {X Y : ℝ} (a b : ℕ→ℝ) (hk : 1000000000 ≤ k)
    (ht₀ : 10000*k ≤ t) (ht₁ : t ≤ 11000*k) (hX : ((2:ℝ)^t)^2 ≤ X) (hY : Y ≤ 32*((2:ℝ)^t)^2)
    (hwidth : (2:ℝ)^t ≤ (Y-X)*(2:ℝ)^k) (hcap : Cap k u v)
    {P D : Finset ℕ} (hP : P ⊆ Icc 1 (2^u)) (hD : D ⊆ Icc 1 (2^v))
    (ha : ∀u∈P, |a u| ≤ 1) (hb : ∀v∈D, |b v| ≤ 1) :
    (t:ℝ)^40005 * |∑ p ∈ P, ∑ d ∈ D, delta X Y a b p d| ≤ Y-X := by
  rcases hcap with h|h
  · exact mask_grid a b hk ht₀ ht₁ hX hY hwidth h.1 h.2 hP hD ha hb
  · rw [sum_comm]
    have he (d p : ℕ) : delta X Y a b p d = delta X Y b a d p := by unfold delta; rw [mul_comm (a p),mul_comm (p:ℝ)]
    simp_rw [he]
    exact mask_grid b a hk ht₀ ht₁ hX hY hwidth h.1 h.2 hD hP hb ha

private theorem mixed_unit {k n a x r u v : ℕ} (hk : 1000000000 ≤ k) (seg : Segment k n a x r)
    (hwid : n ≤ x*2^k) (hcap : Cap k u v) {P D : Finset ℕ} (hP : P ⊆ Icc 1 (2^u))
    (hD : D ⊆ Icc 1 (2^v)) {w : ℕ → ℚ} (hw : ∀p∈P, |w p| ≤ 1) :
    ∑ d ∈ D, |B a x P w d ∅ - X x P w/d| ≤ x / (Nat.log 2 n:ℚ)^40005 := by
  let t := Nat.log 2 n
  have ht := seg.deep
  have ht0 : 0 < t := by unfold t; omega
  have hn := Nat.pow_log_le_self 2 seg.pos.ne'
  have h1 : n+1 ≤ 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hX : ((2:ℝ)^t)^2 ≤ a := by exact_mod_cast (Nat.pow_le_pow_left hn 2).trans seg.left
  have hY : (a:ℝ)+x ≤ 32*((2:ℝ)^t)^2 := by
    suffices a+x ≤ 32*(2^t)^2 by exact_mod_cast this
    rw [pow_succ] at h1
    have H := Nat.pow_le_pow_left h1 2
    nlinarith only [H,seg.right,Nat.zero_le ((2^t:ℕ)^2)]
  have hwidth : (2:ℝ)^t ≤ ((a:ℝ)+x-a)*2^k := by
    rw [add_sub_cancel_left]; exact_mod_cast hn.trans hwid
  obtain ⟨β,hβ,hR⟩ := aggregate_discrepancy a x D P w
  have H := mask_switch (fun p => (w p:ℝ)) β hk (by unfold t; omega : 10000*k ≤ t) seg.top hX hY hwidth hcap hP hD
    (fun p h => by dsimp only; exact_mod_cast hw p h) (fun d _ => hβ d)
  simp only [add_sub_cancel_left,delta] at H
  apply (le_div_iff₀ (by positivity : 0 < (t:ℚ)^40005)).mpr
  suffices (↑(∑ d ∈ D, |B a x P w d ∅ - X x P w/d|):ℝ) * (t:ℝ)^40005 ≤ x by exact_mod_cast this
  rw [hR,mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans H

/-- Signed divisor error, simultaneously for arbitrary outer masks and either orientation of the enlarged factorable level. -/
theorem mixed_grid {k n a x r u v : ℕ} (hk : 1000000000 ≤ k) (seg : Segment k n a x r)
    (hwid : n ≤ x*2^k) (hcap : Cap k u v) {P D : Finset ℕ} (hP : P ⊆ Icc 1 (2^u))
    (hD : D ⊆ Icc 1 (2^v)) {w : ℕ → ℚ} {T : ℚ} (hT : 0 < T) (hw : ∀p∈P, |w p| ≤ T) :
    ∑ d ∈ D, |B a x P w d ∅ - X x P w/d| ≤ T * (x / (Nat.log 2 n:ℚ)^40005) := by
  let g := fun p => w p/T
  have hg (p : ℕ) (h : p ∈ P) : |g p| ≤ 1 := by
    rw [show g p = w p / T from rfl,abs_div,abs_of_pos hT]
    exact (div_le_iff₀ hT).mpr (by simpa using hw p h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mixed_unit hk seg hwid hcap hP hD hg) hT.le)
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

end
end Legendre.SquareShift
