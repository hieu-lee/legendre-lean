import Legendre.P2.Moment.PrimeQuote
import Legendre.P2.Moment.CofactorRounding

/-! Rounding and threshold interfaces for the two restricted-cap deductions. -/

namespace Legendre.P2.Moment

open Finset Selberg Real

/-- The short block certificate rounds the inverse mass down and the mass up. -/
noncomputable def roundedShortBlockPrice (I : Finset ℕ) (ε Z s : ℝ) : ℝ :=
  max 0 ((1/(2*Z)-ε) * ((floorInverseMass (2^40) I : ℝ) / 2^40) -
    s^2/(2*Z) * ((ceilMass (2^16) I : ℝ) / 2^16))

theorem roundedShortBlockPrice_le (I : Finset ℕ) {ε Z s : ℝ}
    (hZ : 0 < Z) (hrate : 0 ≤ 1/(2*Z)-ε) (hI : ∀ i ∈ I, Squarefree i) :
    roundedShortBlockPrice I ε Z s ≤ shortBlockPrice I ε Z s := by
  have hInv : (floorInverseMass (2^40) I : ℝ)/2^40 ≤
      ∑ i ∈ I, ampProd 1 i / (i : ℝ)^2 := by
    apply (div_le_iff₀ (by norm_num : 0 < (2^40 : ℝ))).mpr
    rw [mul_comm]
    exact_mod_cast floorInverseMass_le (2^40) I hI
  have hMass : (∑ i ∈ I, ampProd 1 i) ≤ (ceilMass (2^16) I : ℝ)/2^16 := by
    apply (le_div_iff₀ (by norm_num : 0 < (2^16 : ℝ))).mpr
    rw [mul_comm]
    exact_mod_cast ceilMass_ge (2^16) I hI
  unfold roundedShortBlockPrice shortBlockPrice
  apply max_le_max le_rfl
  exact sub_le_sub (mul_le_mul_of_nonneg_left hInv hrate)
    (mul_le_mul_of_nonneg_left hMass (div_nonneg (sq_nonneg _) (by positivity)))

/-- Lower rounded prices can be accumulated over disjoint short blocks. -/
theorem rounded_short_removal_ge_blocks {ι : Type*} (J : Finset ι)
    (I : ι → Finset ℕ) (Z s : ι → ℝ) {Y C ε : ℝ} (N : ℕ)
    (hC : 1 < C) (hY : 0 < Y)
    (hdisj : Set.PairwiseDisjoint (J : Set ι) I)
    (hZ : ∀ j ∈ J, 0 < Z j) (hs : ∀ j ∈ J, C/Y ≤ s j)
    (hrate : ∀ j ∈ J, 0 ≤ 1/(2*Z j)-ε)
    (hI : ∀ j ∈ J, I j ⊆ (fullCofactors (Y/C)).filter (· ≤ N))
    (hlog : ∀ j ∈ J, ∀ i ∈ I j, log (Y/i) ≤ Z j)
    (hrec : ∀ j ∈ J, ∀ i ∈ I j, ReciprocalLower C (Y/i) ε) :
    (∑ j ∈ J, roundedShortBlockPrice (I j) ε (Z j) (s j)) ≤ removal Y C (· ≤ N) := by
  refine (sum_le_sum fun j hj => roundedShortBlockPrice_le (I j) (hZ j hj) (hrate j hj)
    (fun i hi => (mem_fullCofactors_iff.mp (mem_filter.mp (hI j hj hi)).1).2.1)).trans ?_
  exact short_removal_ge_blocks J I Z s N hC hY hdisj hZ hs hI hlog hrec

/-- Glue an integer lower-prefix certificate to the analytic tail. A strict
threshold uses the last integer strictly below the queried radius. -/
theorem lowerCofactorAtThreshold (Q b : ℕ) (hQ : 0 < Q) {A Y : ℝ}
    (hbY : (b : ℝ) < Y)
    (hfinite : ∀ n : ℕ, b ≤ n → n < 65536 →
      A ≤ (floorMass Q (cofactorPrefix n) : ℝ) / (Q : ℝ) / ((n : ℝ)+1)^2)
    (htail : A ≤ (3/7)*(8/35) - (106/35)*(257/65536)) :
    A ≤ classMass 1 210 Y / Y^2 := by
  rcases le_or_gt 65536 Y with hY | hsmall
  · exact htail.trans (classMass_lower_tail_at_cutoff hY)
  · let n := ⌈Y⌉₊ - 1
    have hbceil : b < ⌈Y⌉₊ := Nat.lt_ceil.mpr hbY
    have hceil : ⌈Y⌉₊ ≤ 65536 := Nat.ceil_le.mpr (by simpa only [Nat.cast_ofNat] using hsmall.le)
    have hnpos : 0 < ⌈Y⌉₊ := (Nat.zero_le b).trans_lt hbceil
    have hn : n+1 = ⌈Y⌉₊ := Nat.sub_add_cancel hnpos
    have hnR : (n : ℝ)+1 = ⌈Y⌉₊ := by exact_mod_cast hn
    have hY₀ : 0 < Y := (Nat.cast_nonneg b).trans_lt hbY
    have hnY : (n : ℝ) < Y := by
      have h := Nat.ceil_lt_add_one hY₀.le
      linarith only [h, hnR]
    have hYn : Y ≤ (n : ℝ)+1 := by
      rw [hnR]
      exact Nat.le_ceil Y
    have hb' : b ≤ n := by omega
    have hn' : n < 65536 := by omega
    exact (hfinite n hb' hn').trans (lowerCofactorPrefix Q n hQ hnY hYn)

/-- Freeze the lower bound for the residual tail at an upper cofactor threshold. -/
theorem lowerLongCofactorAtThreshold (Q N : ℕ) (hQ : 0 < Q) {Y b : ℝ}
    (hb : 65536 ≤ b) (hbY : b ≤ Y) :
    (3/7)*(8/35) - (106/35)*(257/65536) -
      ((ceilMass Q (cofactorPrefix N) : ℝ) / Q) / b^2 ≤
      (∑ k ∈ fullCofactors Y with N < k, ampProd 1 k) / Y^2 := by
  have hb₀ : 0 < b := by linarith
  have hnum : 0 ≤ ((ceilMass Q (cofactorPrefix N) : ℝ) / Q) := by positivity
  have hden := pow_le_pow_left₀ hb₀.le hbY 2
  exact (sub_le_sub_left (div_le_div_of_nonneg_left hnum (sq_pos_of_pos hb₀) hden) _).trans
    (lowerLongCofactorPrefix Q N hQ (hb.trans hbY))

/-- Normalized class envelope after the larger of the two valid deductions. -/
noncomputable def restrictedUpper (U all short long : ℕ → ℝ) (s : ℕ) : ℝ :=
  ampProd 1 s / (s : ℝ)^2 * (U s - max (all s) (short s + long s))

/-- Transfer per-class cofactor deductions to the signed error of the actual support. -/
theorem signed_discrepancy_le_restricted (D : Finset ℕ)
    {R C : ℝ} (hR : 0 < R) (hC : 7 < C) (hRC : R ≤ C^2)
    (hD : D ⊆ support R C) (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (N : ℕ) (U all short long : ℕ → ℝ)
    (hU : ∀ s : ℕ, s ∣ 210 → classMass 1 210 (R/s) / (R/s)^2 ≤ U s)
    (hall : ∀ s : ℕ, s ∣ 210 → all s ≤ removal (R/s) C (fun _ => True))
    (hshort : ∀ s : ℕ, s ∣ 210 → short s ≤ removal (R/s) C (· ≤ N))
    (hlong : ∀ s : ℕ, s ∣ 210 → long s ≤ removal (R/s) C (N < ·))
    (X A : ℝ) {B q : ℝ} (hB : 0 < B) (hq : 0 < q)
    (K : ℚ) (hK : signedClassForm (restrictedUpper U all short long) ≤ (K : ℝ)) :
    |∑ d ∈ D, ∑ e ∈ D, weight D d * weight D e * discrepancy X A B q (d.lcm e)| ≤
      q * R^4 * (K : ℝ) / (4*B*gram D^2) := by
  apply signed_discrepancy_le D hclosed (fun k hk => support_squarefree k (hD hk))
    X A hB hq R K
  have hF : ∀ s : ℕ, s ∣ 210 → supportClassMass D s ≤ R^2 * restrictedUpper U all short long s := by
    intro s hs
    calc
      _ ≤ R^2 * (ampProd 1 s / (s : ℝ)^2) * (U s - max (all s) (short s + long s)) :=
        restricted_class_cap_le D hR hC hRC hs (fun _ hk => hD hk) N
          (hU s hs) (hall s hs) (hshort s hs) (hlong s hs)
      _ = _ := by rw [restrictedUpper, mul_assoc]
  have hmono := signedClassForm_mono (f := supportClassMass D)
    (fun _ _ => sum_nonneg fun i _ => ampProd_nonneg 1 i) hF
  rw [signedClassForm_scale, ← pow_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left hK (by positivity))

end Legendre.P2.Moment
