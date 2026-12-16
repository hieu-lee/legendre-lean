import Legendre.Mertens
import Legendre.Repeated
import Mathlib.Data.Nat.ModEq

/-!
# Second-layer charges in a reduced arithmetic progression

For small base d the labels divisible by d² have spacing at least q d²:
the step q is coprime to every label of the prescribed reduced class.
For large d, project instead to the cofactor. This map is injective in a
square window, even without the congruence restriction.
-/

namespace Legendre.LinearSieve
open Finset Rough Repeated

private theorem fixed_square {a x q r : ℕ} (hq : 0 < q) (hr : Nat.Coprime r q)
    {B : Finset ℕ} (hB : ∀ m ∈ B, m ∈ Ioc a (a+x*q) ∧ m ≡ r [MOD q])
    {d : ℕ} (hd : 0 < d) :
    (B.filter (d^2 ∣ ·)).card ≤ x/d^2+1 := by
  let D := d^2*q
  let f (m : ℕ) := (m-a)/D
  have hD : 0 < D := by unfold D; positivity
  have hs : ∀ m ∈ B.filter (d^2 ∣ ·), ∀ u ∈ B.filter (d^2 ∣ ·), m < u → f m < f u := by
    intro m hm u hu hmu
    obtain ⟨hm,hmd⟩ := mem_filter.mp hm
    obtain ⟨hu,hud⟩ := mem_filter.mp hu
    obtain ⟨hmi,hmr⟩ := hB m hm
    obtain ⟨hui,hur⟩ := hB u hu
    have hc : Nat.Coprime (d^2) q := Nat.Coprime.of_dvd_left hmd
      (show Nat.Coprime m q from hmr.gcd_eq.trans hr.gcd_eq_one)
    have hdiv : D ∣ u-m := hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hud hmd)
      ((Nat.modEq_iff_dvd' hmu.le).mp (hmr.trans hur.symm))
    have hle : D ≤ u-m := Nat.le_of_dvd (by omega) hdiv
    have hma := (mem_Ioc.mp hmi).1
    have hf : f m * D ≤ m-a := Nat.div_mul_le_self _ _
    have hg : u-a < f u * D + D := Nat.lt_div_mul_add hD
    by_contra! h
    have := Nat.mul_le_mul_right D h
    omega
  rw [← card_range (x/d^2+1)]
  refine card_le_card_of_injOn f ?_ ?_
  · intro m hm
    have hu := (mem_Ioc.mp (hB m (mem_filter.mp hm).1).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_div_right (c := D)
      (by omega : m-a ≤ x*q)).trans (Nat.mul_div_mul_right x (d^2) hq).le))
  · intro m hm u hu he
    exact le_antisymm (le_of_not_gt fun h => (hs _ hu _ hm h).ne he.symm)
      (le_of_not_gt fun h => (hs _ hm _ hu h).ne he)

private theorem small_squares {a x q r z U : ℕ} (hq : 0 < q) (hr : Nat.Coprime r q)
    {B : Finset ℕ} (hB : ∀ m ∈ B, m ∈ Ioc a (a+x*q) ∧ m ≡ r [MOD q])
    (hz : 0 < z) (hu : z ≤ U) :
    ((Ioc z U).biUnion fun d => B.filter (d^2 ∣ ·)).card ≤ U + x/z := by
  apply card_biUnion_le.trans
  refine le_trans (sum_le_sum (g := fun d => x/d^2+1)
    (fun d hd => fixed_square hq hr hB (hz.trans (mem_Ioc.mp hd).1))) ?_
  apply le_trans (Nat.le_add_right _ (x/U))
  induction U,hu using Nat.le_induction with
  | base => simp
  | succ u hu ih =>
    dsimp only at ih
    rw [sum_Ioc_succ_top hu]
    have h1 : x/(u+1)^2*(u+1) ≤ x/(u+1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < u+1)).mpr
      rw [mul_assoc, ← pow_two]
      exact Nat.div_mul_le_self _ _
    have h2 : x/(u+1)^2 + x/(u+1) ≤ x/u := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr
      nlinarith only [h1,Nat.div_mul_le_self x (u+1),Nat.zero_le (x/(u+1)^2)]
    omega

private theorem large_squares {n k x : ℕ} (hn : n ≤ x*2^(76*k)) :
    (hits n (x/2^(6*k)) n).card ≤ 2^(164*k) := by
  rw [← card_range (2^(164*k))]
  refine card_le_card_of_injOn (fun a => a.2) ?_ ?_
  · rintro ⟨d,r⟩ h
    obtain ⟨hd,_,_,hhi⟩ := mem_hits.mp h
    have h₀ : n < d*2^(82*k) := by
      apply hn.trans_lt
      have hh := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(6*k))).mp hd
      rw [show 82*k = 6*k+76*k by omega,pow_add,← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hh (by positivity)
    have h₁ := Nat.pow_le_pow_left h₀ 2
    rw [mul_pow,← pow_mul,show 82*k*2 = 164*k by omega] at h₁
    apply mem_range.mpr
    change r < 2^(164*k)
    by_contra! hbad
    have hh := Nat.mul_le_mul_left (d^2) hbad
    change (n+1)^2 ≤ _ at h₁
    nlinarith only [hh,h₁,hhi]
  · rintro ⟨d,r⟩ hd ⟨e,s⟩ he h
    change r = s at h
    subst s
    obtain ⟨_,_,hd1,hd2⟩ := mem_hits.mp hd
    obtain ⟨_,_,he1,he2⟩ := mem_hits.mp he
    rw [le_antisymm (cofactor_unique he1 hd2) (cofactor_unique hd1 he2)]

private theorem reserve {k : ℕ} (hk : 8 ≤ k) :
    1668000*k ≤ 2^(6*k) := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [Nat.mul_succ 6,pow_add]; omega

/-- All repeated prime losses together cost at most one ten-thousandth
of the progression's base sieve mass. The modulus may grow with the scale. -/
theorem ap_squarefree_loss {k n a x q r : ℕ} (hk : 1000000000 ≤ k)
    (hx : 2^(202*k) ≤ x) (hlo : n^2 ≤ a) (hhi : a+x*q ≤ n^2+2*n)
    (hn : n ≤ x*2^(76*k)) (hq : 0 < q) (hr : Nat.Coprime r q)
    {B : Finset ℕ} (hB : ∀ m ∈ B, m ∈ Ioc a (a+x*q) ∧ m ≡ r [MOD q] ∧
      ∀ p ∈ through (2^(40*k)), ¬p ∣ m) :
    ((B.card:ℚ) - (B.filter Squarefree).card)*10000 ≤ (x:ℚ)*density (through (2^(40*k))) := by
  let U := x/2^(6*k)
  let z := 2^(40*k)
  let A := B.filter Squarefree
  let V := (Ioc z U).biUnion fun d => B.filter (d^2 ∣ ·)
  have hz : 0 < z := by unfold z; positivity
  have hzu : z ≤ U := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^(6*k))).mpr
    unfold z
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hx
  have hsub : B ⊆ A ∪ V ∪ (hits n U n).image reconstruct := by
    intro m hm
    obtain ⟨hi,_,hav⟩ := hB m hm
    obtain ⟨hm1,hm2⟩ := mem_Ioc.mp hi
    have hs : m ∈ sift (through z) (n^2) (n^2+2*n) :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo.trans_lt hm1,hm2.trans hhi⟩,hav⟩
    rcases mem_union.mp (lost_covered n z hs) with hc|hl
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hm,(mem_filter.mp hc).2⟩))
    obtain ⟨⟨d,c⟩,hh,he⟩ := mem_image.mp hl
    obtain ⟨hd,hdn,h1,h2⟩ := mem_hits.mp hh
    by_cases h : d ≤ U
    · have hdm : d^2 ∣ m := by rw [← he]; exact dvd_mul_left _ _
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨d,mem_Ioc.mpr ⟨hd,h⟩,mem_filter.mpr ⟨hm,hdm⟩⟩))
    exact mem_union_right _ (mem_image.mpr
      ⟨⟨d,c⟩,mem_hits.mpr ⟨lt_of_not_ge h,hdn,h1,h2⟩,he⟩)
  have hsm : V.card ≤ U+x/z := small_squares hq hr
    (fun m h => ⟨(hB m h).1,(hB m h).2.1⟩) hz hzu
  have hsmall : x/z ≤ U :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega : 6*k ≤ 40*k)) (by positivity)
  have hlarge : 2^(164*k) ≤ U := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^(6*k))).mpr
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hx
  have hcount : B.card ≤ A.card + 3*U := by
    have hh := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) card_image_le))
    have hh' : (hits n U n).card ≤ U := (large_squares hn).trans hlarge
    omega
  have hb : (B.card:ℚ) ≤ A.card + 3*(U:ℚ) := by exact_mod_cast hcount
  have hu : 1668000*k*U ≤ x :=
    (Nat.mul_le_mul_right U (reserve (by omega : 8 ≤ k))).trans (Nat.mul_div_le _ _)
  have hu' : (1668000:ℚ)*k*U ≤ x := by exact_mod_cast hu
  have he : 1 ≤ (278/5:ℚ)*k*density (through z) := by
    have hh := Mertens.euler_lower (k := 40*k) (by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat] at hh
    unfold z
    linarith only [hh]
  have hpos : 0 ≤ density (through z) :=
    (density_pos (S := through z) (fun _ hp => (mem_filter.mp hp).2)).le
  change ((B.card:ℚ)-A.card)*10000 ≤ (x:ℚ)*density (through z)
  linarith only [hb,mul_le_mul_of_nonneg_right hu' hpos,
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℚ) U)]

end Legendre.LinearSieve
