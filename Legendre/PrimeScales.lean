import Legendre.PrimeVariation

/-!
# Near-logarithmic run lengths on most scales

We choose the cofactor resolution, sieve precision and transport distance
independently. The resolution occupies all but a logarithmic factor of the
scale parameter t. The sparse transport bound pays for nearly that entire
resolution in the run length, with only powers of log₂ t lost.
-/

open Finset
namespace Legendre.Oscillation

private lemma exp_room {b : ℕ} (hb : 12 ≤ b) : 13*b+201 ≤ 2^b := by
  induction b,hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ 2 b]
    omega

private lemma small_terms {L b d s r : ℕ}
    (hL : L < 2^(b+1)) (hd : d+12*b+200 = L)
    (hs : s+10*b+153 = L) (hr : r+b+4 = L) :
    2*(29+6*(r:ℚ)) ≤ (1/2^s)*2^r ∧
    3981312000*((2:ℚ)^(b+5))^7 ≤ (1/2^s)^2*2^r*2^(d+1) ∧
    300000000*(L:ℚ)*(120*2^(b+5)/2^s + 50*2^(b+5)*(1/2^s))*2^(d+1) ≤ 1 := by
  have h₁ : 2*(29+6*r)*2^s ≤ 2^r := by
    have hh : 2*(29+6*r) ≤ 2^(b+8) := by
      rw [show b+8 = (b+1)+7 by omega,pow_add]
      omega
    refine (Nat.mul_le_mul_right _ hh).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 3981312000*((2:ℕ)^(b+5))^7 * (2^s)^2 ≤ 2^r*2^(d+1) := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 3981312000 ≤ (2:ℕ)^32))).trans ?_
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 102000000000*L*2^(b+5)*2^d ≤ 2^s := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by decide : 102000000000 ≤ (2:ℕ)^37) hL.le))).trans ?_
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,?_,?_⟩
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact_mod_cast h₁
  · rw [div_pow,one_pow,one_div,mul_assoc,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact_mod_cast h₂
  · have hh : 102000000000*(L:ℚ)*2^(b+5)*2^d ≤ 2^s := by exact_mod_cast h₃
    rw [pow_succ 2 d]
    field_simp
    linarith only [hh]

/-- At every large enough scale t, transport almost t rows, up to a
twelfth power of log₂ t. Across all dyadic bands in [t,2t) the total
loss is small enough to exclude only O(t/log₂ t) of the bands. -/
theorem calibrated_drop {t : ℕ} (ht : 4096 ≤ Nat.log 2 t) :
    ∃ D : ℕ, Nat.log 2 t ≤ D ∧ 10000*(2*D) ≤ 2^t ∧
      t ≤ 2^201*D*(Nat.log 2 t)^12 ∧
      ∀ g : ℕ, 0 < g → g ≤ D → 300000000*(Nat.log 2 t:ℚ)*
        (∑ j ∈ Ico t (2*t), ∑ n ∈ Ico (g*2^j) (g*2^(j+1)-2*D), drop g (2*D) n) ≤ 1 := by
  let L := Nat.log 2 t
  let b := Nat.log 2 L
  let d := L-(12*b+200)
  let s := L-(10*b+153)
  let r := L-(b+4)
  let A := (2:ℕ)^(b+5)
  let D := (2:ℕ)^d
  have h₀ : t ≠ 0 := by intro h; simp [h] at ht
  have hl : 4096 ≤ L := ht
  have ht₁ : 2^L ≤ t := Nat.pow_log_le_self _ h₀
  have ht₂ : t < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hb₁ : 2^b ≤ L := Nat.pow_log_le_self _ (by omega : L ≠ 0)
  have hb₂ : L < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hb : 12 ≤ b := Nat.le_log_of_pow_le (by decide : 1 < 2) hl
  have hh := (exp_room hb).trans hb₁
  have hd : d+12*b+200 = L := by unfold d; omega
  have hs : s+10*b+153 = L := by unfold s; omega
  have hr : r+b+4 = L := by unfold r; omega
  have hA : 2 ≤ A := (by decide : 2 ≤ 2^1).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hrA : r ≤ 2*A := by
    have h : 2^(b+1) ≤ A := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hT : (10+s)*2^r ≤ t := by
    have hc : 10+s ≤ 2^(b+4) := by
      rw [show b+4 = b+1+3 by omega,pow_add]
      omega
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← pow_add,show b+4+r=L by omega]
    exact ht₁
  have hT' : t ≤ A*2^r := by
    unfold A
    rw [← pow_add,show b+5+r = L+1 by omega]
    exact ht₂.le
  have hD : 0 < 2*D := by unfold D; positivity
  have hD' : 2*D ≤ 2^r := by
    unfold D
    rw [← pow_succ' 2 d]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨D,hb₂.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_,?_,?_⟩
  · refine (Nat.mul_le_mul_right _ (by decide : 10000 ≤ (2:ℕ)^14)).trans ?_
    unfold D
    have hh' : L ≤ t := Nat.log_le_self _ _
    rw [← pow_succ' 2 d,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine ht₂.le.trans ?_
    calc
      _ = 2^201*D*(2^b)^12 := by
        unfold D
        rw [← pow_mul,← pow_add,← pow_add,show 201+d+b*12=L+1 by omega]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb₁ _)
  · intro g hg hg'
    obtain ⟨hh₁,hh₂,hh₃⟩ := small_terms hb₂ hd hs hr
    have hε : 0 < (1:ℚ)/2^s := by positivity
    have ha : 3981312000*(A:ℚ)^7 ≤ (1/2^s)^2*2^r*↑(2*D:ℕ) := by
      unfold A D
      push_cast
      rw [← pow_succ' 2 d]
      exact hh₂
    have H := (dyadic_total t (2*D) g).trans
      (total_drop hg (by omega) hD hD' hA (by omega) hrA hT hT' hε hh₁ ha)
    refine (mul_le_mul_of_nonneg_left H (by positivity)).trans ?_
    unfold A D
    push_cast
    rw [← mul_assoc,← pow_succ' 2 d]
    exact hh₃

end Legendre.Oscillation
