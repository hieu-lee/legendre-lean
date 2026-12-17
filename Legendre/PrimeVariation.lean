import Legendre.PrimeMask
import Legendre.Research

/-!
# Total variation of the reciprocal prime mass

Use the discrete derivative of the signs of successive differences
as a row mask. Its partial sums telescope independently of the actual
primes, so the uniform prime-mask estimate applies to these signs too.
-/

open Finset
namespace Legendre.Oscillation

/-- Reciprocal mass of actual primes strictly between the two squares. -/
def primeMass (n : ℕ) := size (windowPrimes n)

/-- Absolute movement of the reciprocal prime mass from one row to the next. -/
def movement (n : ℕ) := |primeMass n - primeMass (n+1)|

private def slope (X Y n : ℕ) : ℚ :=
  if X < n ∧ n < Y then if primeMass n ≤ primeMass (n-1) then 1 else -1 else 0

private def signs (X Y n : ℕ) : ℚ := slope X Y (n+1) - slope X Y n

private lemma signs_balanced (X Y : ℕ) : Balanced (signs X Y) 2 := by
  have hh (n : ℕ) : |slope X Y n| ≤ 1 := by unfold slope; split_ifs <;> norm_num
  have hd (i j : ℕ) : |slope X Y i - slope X Y j| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (hh i) (hh j)).trans (by norm_num))
  refine ⟨by norm_num, fun n => hd _ _, fun N => ?_⟩
  unfold signs
  rw [sum_range_sub]
  exact hd _ _

private lemma signs_supported (X Y : ℕ) : Supported (signs X Y) X Y := by
  intro n hn
  rw [mem_Ico] at hn
  unfold signs slope
  rw [if_neg (show ¬(X < n+1 ∧ n+1 < Y) by omega),
    if_neg (show ¬(X < n ∧ n < Y) by omega),sub_zero]

private lemma signs_movement {X Y : ℕ} (h : X < Y) :
    (∑ n ∈ Ico X Y, signs X Y n * primeMass n) = ∑ n ∈ Ico X (Y-1), movement n := by
  let f (n : ℕ) := slope X Y n * primeMass n
  let g (n : ℕ) := slope X Y (n+1)*(primeMass n-primeMass (n+1))
  have he (n : ℕ) : signs X Y n * primeMass n = g n + (f (n+1)-f n) := by
    unfold signs g f
    ring
  have ha : f X = 0 := by simp [f,slope]
  have hb : f Y = 0 := by simp [f,slope]
  simp_rw [he,sum_add_distrib,sum_Ico_sub f h.le,ha,hb,sub_zero,add_zero]
  have hg : g (Y-1) = 0 := by simp [g,slope,Nat.sub_add_cancel (show 1 ≤ Y by omega)]
  conv_lhs =>
    rw [← Nat.sub_add_cancel (show 1 ≤ Y by omega),sum_Ico_succ_top (show X ≤ Y-1 by omega),hg,add_zero]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hc : X < n+1 ∧ n+1 < Y := by omega
  unfold g movement slope
  rw [if_pos hc,Nat.add_sub_cancel]
  split_ifs with hh
  · rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hh)]
  · rw [neg_one_mul,abs_of_neg (sub_neg.mpr (lt_of_not_ge hh))]

private lemma prime_rows {X Y k : ℕ} (hx : 2^k < X^2) :
    (∑ p ∈ Ioc (2^k) (Y^2) with p.Prime, label (signs X Y) p/p) =
      ∑ n ∈ Ico X Y, signs X Y n * primeMass n := by
  rw [by_rows (signs_supported X Y)]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have he : {m ∈ Ico (n^2) ((n+1)^2) | m ∈ (Ioc (2^k) (Y^2)).filter Nat.Prime} =
      windowPrimes n := by
    ext p
    rw [mem_filter,mem_Ico,mem_filter,mem_Ioc,mem_windowPrimes, Nat.eq_sqrt']
    constructor
    · exact fun h => ⟨h.2.2,h.1⟩
    · rintro ⟨hp,hc⟩
      exact ⟨hc,⟨hx.trans_le ((Nat.pow_le_pow_left hl _).trans hc.1),
        hc.2.le.trans (Nat.pow_le_pow_left hu _)⟩,hp⟩
  rw [he]; rfl

/-- An elementary finite estimate for the total movement of prime masses
over square intervals covering an exponentially broad band. -/
theorem total_movement {ε : ℚ} {L A s : ℕ}
    (hL : 32 ≤ L) (hA : 9+s ≤ A) (he : 0 < ε)
    (h₁ : 18 ≤ ε*L) (h₂ : 22000000*(A:ℚ)^4 ≤ ε^2*L^2) :
    (∑ n ∈ Ico (2^(A*L^4)) (2^(2*(A*L^4))-1), movement n)
      ≤ 84*A/2^s + 50*A*ε := by
  let t := A*L^4
  let X := (2:ℕ)^t
  let Y := (2:ℕ)^(2*t)
  have ht : L^4 < t := by
    unfold t
    have hh := Nat.mul_le_mul_right (L^4) (show 2 ≤ A by omega)
    have h₀ : 0 < L^4 := pow_pos (by omega) _
    omega
  have hxy : X < Y := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hx : 2^(L^4) < X^2 :=
    (Nat.pow_lt_pow_right (by decide : 1 < 2) ht).trans_le (Nat.le_self_pow (by decide) _)
  have hy : 4^(2*A*L^4) = Y^2 := by
    unfold Y t
    rw [← pow_mul,Nat.mul_comm (2*(A*L^4)) 2,pow_mul 2 2,← Nat.mul_assoc 2 A]
    norm_num
  have hh := prime_mask (signs_balanced X Y) hL hA he (by norm_num; exact h₁)
    (by norm_num; exact h₂) (signs_supported X Y)
  rw [hy,prime_rows hx,signs_movement hxy] at hh
  exact ((le_abs_self _).trans hh).trans_eq (by ring)

private lemma dyadic_total (t : ℕ) :
    (∑ j ∈ Ico t (2*t), ∑ n ∈ Ico (2^j) (2^(j+1)-1), movement n) ≤
      ∑ n ∈ Ico (2^t) (2^(2*t)-1), movement n := by
  let V (j : ℕ) := ∑ n ∈ Ico (2^t) (2^j-1), movement n
  have hv : V t = 0 := by
    unfold V
    rw [Ico_eq_empty_of_le (Nat.sub_le _ _),sum_empty]
  have hsub (j : ℕ) (hj : j ∈ Ico t (2*t)) :
      (∑ n ∈ Ico (2^j) (2^(j+1)-1), movement n) ≤ V (j+1)-V j := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (mem_Ico.mp hj).1
    have he : 2^j ≤ 2^(j+1)-1 := by
      have hh' := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self j)
      omega
    rw [le_sub_iff_add_le,add_comm]
    unfold V
    refine le_trans (add_le_add_left ?_ _) (sum_Ico_consecutive movement hh he).le
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => by obtain ⟨hl,hu⟩ := mem_Ico.mp hi; exact mem_Ico.mpr ⟨hl,by omega⟩)
      fun _ _ _ => abs_nonneg _
  refine (sum_le_sum hsub).trans_eq ?_
  rw [sum_Ico_sub V (by omega),hv,sub_zero]

/-- At one of the dyadic scales in the strip, normalized total movement
is at most three times the aggregate bound. -/
theorem select_scale {t : ℕ} (ht : 0 < t) (B : ℚ)
    (hb : B*(∑ n ∈ Ico (2^t) (2^(2*t)-1), movement n) ≤ 1) (hB : 0 < B) :
    ∃ j ∈ Ico t (2*t),
      B*((j:ℚ)+2)*(∑ n ∈ Ico (2^j) (2^(j+1)-1), movement n) ≤ 3 := by
  let F (j : ℕ) := ∑ n ∈ Ico (2^j) (2^(j+1)-1), movement n
  by_contra hneg
  push Not at hneg
  have hs : (∑ _ ∈ Ico t (2*t), (3:ℚ)) < ∑ j ∈ Ico t (2*t), (3*t*B)*F j := by
    refine sum_lt_sum_of_nonempty (nonempty_Ico.mpr (by omega)) fun j hj => ?_
    have hj' : (j:ℚ)+2 ≤ 3*t := by
      obtain ⟨hl,hu⟩ := mem_Ico.mp hj
      exact_mod_cast (show j+2 ≤ 3*t by omega)
    have h₀ : 0 ≤ F j := sum_nonneg fun _ _ => abs_nonneg _
    refine (hneg j hj).trans_le ?_
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hj' hB.le).trans_eq (by ring)) h₀
  have he := (mul_le_mul_of_nonneg_left (dyadic_total t) hB.le).trans hb
  rw [sum_const,Nat.card_Ico,show 2*t-t = t by omega,nsmul_eq_mul,← mul_sum,
    mul_assoc ((3:ℚ)*t) B] at hs
  have hh := mul_le_mul_of_nonneg_left he (show (0:ℚ) ≤ 3*t by positivity)
  unfold F at hs
  linarith only [hs,hh]

private lemma scale_growth {R : ℕ} (hR : 128 ≤ R) :
    10000000000000*R^4 ≤ 2^R := by
  induction R,hR using Nat.le_induction with
  | base => decide
  | succ R hR ih =>
    have hh := Nat.pow_le_pow_left (show 8*(R+1) ≤ 9*R by omega) 4
    rw [mul_pow,mul_pow] at hh
    rw [pow_succ 2 R]
    omega

private lemma scale_constants {R : ℕ} (hR : 128 ≤ R) {A : ℕ} (hA : A = 9+(R^2+R)) :
    18 ≤ 2^R ∧ 22000000*A^4 ≤ (2^R)^2 ∧ 134*100000000*A ≤ 2^R := by
  have hh := scale_growth hR
  have hl : 1 ≤ R^2 := Nat.one_le_pow _ _ (by omega)
  have hlo : R^2 ≤ R^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hu : A ≤ 2*R^2 := by nlinarith
  have h₂ : 5000*A^2 ≤ 2^R := by
    refine le_trans (Nat.mul_le_mul_left 5000 (Nat.pow_le_pow_left hu 2)) ?_
    rw [show 5000 * (2*R^2)^2 = 20000 * R^4 by ring]
    omega
  have h₃ := Nat.pow_le_pow_left h₂ 2
  rw [show (5000*A^2)^2 = 25000000*A^4 by ring] at h₃
  omega

private lemma scale_drop {R A s L : ℕ} (hR : 128 ≤ R)
    (hs : s = R^2+R) (hA : A = 9+s) (hL : L = 2^(s+R)) :
    100000000*(2:ℚ)^(R^2) *
      (∑ n ∈ Ico (2^(A*L^4)) (2^(2*(A*L^4))-1), movement n) ≤ 1 := by
  obtain ⟨hl,hu,hc⟩ := scale_constants hR (hA.trans (by rw [hs]))
  have hL' : 32 ≤ L := by
    rw [hL]
    exact (by decide : 32 ≤ 2^5).trans (Nat.pow_le_pow_right (by decide) (by omega))
  let ε : ℚ := 1/2^s
  have he : ε*(L:ℚ) = 2^R := by
    unfold ε
    rw [hL,pow_add]
    push_cast
    field_simp
  have h₁ : 18 ≤ ε*L := by rw [he]; exact_mod_cast hl
  have h₂ : 22000000*(A:ℚ)^4 ≤ ε^2*L^2 := by
    rw [← mul_pow,he]
    exact_mod_cast hu
  have h := total_movement hL' hA.ge (show 0 < ε by unfold ε; positivity) h₁ h₂
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have hd : (134:ℚ)*100000000*A ≤ 2^R := by exact_mod_cast hc
  unfold ε
  rw [hs,pow_add 2 (R^2) R]
  field_simp
  linarith only [hd]

/-- At arbitrarily high scales, a power of the logarithm times the usual
logarithmic normalization still leaves very small total movement. The
parameter d allows every exponent strictly below one quarter. -/
theorem quiet_band (d R : ℕ) (hR : 128 ≤ R) (hd : 9*d ≤ R) :
    ∃ j : ℕ, R ≤ j ∧ 4096 ≤ j ∧ 10000*2^(R^2) ≤ (2:ℕ)^j ∧
      (j+2)^d ≤ (2^(R^2))^(4*d+1) ∧
      100000000*(2:ℚ)^(R^2)*((j:ℚ)+2)*
        (∑ n ∈ Ico (2^j) (2^(j+1)-1), movement n) ≤ 3 := by
  let s := R^2+R
  let A := 9+s
  let L := (2:ℕ)^(s+R)
  let t := A*L^4
  have hA : 9 ≤ A := Nat.le_add_right _ _
  have ht : A ≤ t := Nat.le_mul_of_pos_right _ (by unfold L; positivity)
  have ht₀ : 0 < t := by omega
  obtain ⟨j,hj,hq⟩ := select_scale ht₀ _ (scale_drop hR (s:=s) (A:=A) (L:=L) rfl rfl rfl)
    (by positivity)
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have hs : R^2+R+9 = A := Nat.add_comm _ _
  have hh : 128^2 ≤ R^2 := Nat.pow_le_pow_left hR _
  refine ⟨j,by omega,by omega,?_,?_,hq⟩
  · exact (Nat.mul_le_mul_right _ (by decide : 10000 ≤ 2^14)).trans
      ((pow_add 2 14 (R^2)).ge.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · have hc : 3*A ≤ 2^R := by
      have h := (scale_constants hR (A:=A) rfl).2.2
      omega
    have he : j+2 ≤ 2^(4*R^2+9*R) := by
      calc
        _ ≤ 3*A*L^4 := by rw [Nat.mul_assoc]; change j+2 ≤ 3*t; omega
        _ ≤ 2^R*L^4 := Nat.mul_le_mul_right _ hc
        _ = _ := by
          unfold L s
          rw [← pow_mul,← pow_add]
          congr 1
          ring
    refine (Nat.pow_le_pow_left he d).trans ?_
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith only [Nat.mul_le_mul_right R hd]

end Legendre.Oscillation
