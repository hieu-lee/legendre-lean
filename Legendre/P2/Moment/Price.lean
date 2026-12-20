import Legendre.P2.Moment.WheelData
import Legendre.P2.Moment.Bilinear

/-!
# The signed square priced by the class masses

Class masses refer to the actual support of the optimal weights. Nonnegativity of
the kernel allows any upper envelope on these masses to be substituted.
-/

namespace Legendre.P2.Moment

open Finset Selberg
noncomputable section

private def numeratorRat (s : ℕ) : ℚ := ∏ p ∈ s.primeFactors, (1 + (p : ℚ)^2)

private theorem numeratorRat_cast (s : ℕ) : (numeratorRat s : ℝ) = numerator s := by
  unfold numeratorRat numerator
  push_cast
  all_goals rfl

private theorem numerator_pos (s : ℕ) : 0 < numerator s :=
  prod_pos fun _ _ => by positivity

private theorem numerator_coprime_mul {s u : ℕ} (hsu : s.Coprime u) :
    numerator (s * u) = numerator s * numerator u := by
  unfold numerator
  rw [Nat.Coprime.primeFactors_mul hsu, prod_union hsu.disjoint_primeFactors]

/-- The dimensionless 210-class kernel for the averaged square. -/
def signedKernel (s t : ℕ) : ℚ := 8 * wheelOsc s t / (numeratorRat s * numeratorRat t)

theorem signedKernel_nonneg {s t : ℕ} (hs : s ∣ 210) (ht : t ∣ 210) :
    0 ≤ signedKernel s t := by
  have hω := (abs_nonneg _).trans (abs_pairPrimitive_sub_le hs ht 0 0)
  have h : (0 : ℝ) ≤ (signedKernel s t : ℝ) := by
    simp only [signedKernel, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, numeratorRat_cast]
    exact div_nonneg (mul_nonneg (by norm_num) hω) (mul_nonneg
      (numerator_nonneg _) (numerator_nonneg _))
  exact_mod_cast h

/-- Unnormalized class mass of squarefree labels in `D`. -/
def supportClassMass (D : Finset ℕ) (s : ℕ) : ℝ :=
  ∑ k ∈ D with k.gcd 210 = s, ampProd 1 k

/-- Bilinear form in the masses, using the rational signed kernel. -/
def signedClassPair (left right : ℕ → ℝ) : ℝ :=
  ∑ s ∈ (210 : ℕ).divisors, ∑ t ∈ (210 : ℕ).divisors, (signedKernel s t : ℝ) * left s * right t

/-- Quadratic form in the masses, using the rational signed kernel. -/
def signedClassForm (mass : ℕ → ℝ) : ℝ := signedClassPair mass mass

theorem signedClassForm_scale (z : ℝ) (mass : ℕ → ℝ) :
    signedClassForm (fun s => z * mass s) = z^2 * signedClassForm mass := by
  unfold signedClassForm signedClassPair
  simp only [mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  ring

private theorem signedClassPair_scale (z w : ℝ) (mass : ℕ → ℝ) :
    signedClassPair (fun s => z * mass s) (fun t => w * mass t) =
      z*w * signedClassForm mass := by
  unfold signedClassForm signedClassPair
  simp only [mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  ring

theorem signedClassPair_mono {f₁ f₂ g₁ g₂ : ℕ → ℝ}
    (hf₁ : ∀ s : ℕ, s ∣ 210 → 0 ≤ f₁ s) (hf₂ : ∀ s : ℕ, s ∣ 210 → 0 ≤ f₂ s)
    (hfg₁ : ∀ s : ℕ, s ∣ 210 → f₁ s ≤ g₁ s) (hfg₂ : ∀ s : ℕ, s ∣ 210 → f₂ s ≤ g₂ s) :
    signedClassPair f₁ f₂ ≤ signedClassPair g₁ g₂ := by
  unfold signedClassPair
  refine sum_le_sum fun s hs => sum_le_sum fun t ht => ?_
  have hs' := Nat.dvd_of_mem_divisors hs
  have ht' := Nat.dvd_of_mem_divisors ht
  have hk : (0 : ℝ) ≤ (signedKernel s t : ℝ) := by
    exact_mod_cast signedKernel_nonneg hs' ht'
  have hprod := mul_le_mul (hfg₁ s hs') (hfg₂ t ht') (hf₂ t ht')
    ((hf₁ s hs').trans (hfg₁ s hs'))
  calc
    _ = (signedKernel s t : ℝ) * (f₁ s * f₂ t) := mul_assoc _ _ _
    _ ≤ (signedKernel s t : ℝ) * (g₁ s * g₂ t) := mul_le_mul_of_nonneg_left hprod hk
    _ = _ := (mul_assoc _ _ _).symm

theorem signedClassForm_mono {f g : ℕ → ℝ}
    (hf : ∀ s : ℕ, s ∣ 210 → 0 ≤ f s) (hfg : ∀ s : ℕ, s ∣ 210 → f s ≤ g s) :
    signedClassForm f ≤ signedClassForm g :=
  signedClassPair_mono hf hf hfg hfg

private theorem squarefree_cofactor_coprime {k : ℕ} (hk : Squarefree k) :
    (k / k.gcd 210).Coprime 210 := by
  have h := Nat.mul_div_cancel' (Nat.gcd_dvd_left k 210)
  apply Nat.coprime_of_dvd
  intro p hp hpu hp210
  have hpk : p ∣ k := (hpu.mul_left (k.gcd 210)).trans (dvd_of_eq h)
  have hpg : p ∣ k.gcd 210 := Nat.dvd_gcd hpk hp210
  have hs : p*p ∣ k := (Nat.mul_dvd_mul hpg hpu).trans (dvd_of_eq h)
  exact hp.ne_one (Nat.isUnit_iff.mp (hk p hs))

/-- Enlarge a support class by bounding the positive mass of its cofactors. -/
theorem supportClassMass_le_cofactor_sum (D U : Finset ℕ)
    (hsq : ∀ k ∈ D, Squarefree k) {s : ℕ} (hs : s ∣ 210)
    (hU : ∀ k ∈ D, k.gcd 210 = s → k/s ∈ U) :
    supportClassMass D s ≤ ampProd 1 s * ∑ u ∈ U, ampProd 1 u := by
  let S := D.filter (fun k => k.gcd 210 = s)
  have hmul (k : ℕ) (hk : k ∈ S) : s * (k / s) = k := by
    rw [← (mem_filter.mp hk).2]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left k 210)
  have hinj : Set.InjOn (fun k : ℕ => k / s) (S : Set ℕ) := by
    intro k hk j hj h
    exact (hmul k hk).symm.trans ((congrArg (s * ·) h).trans (hmul j hj))
  have hsub : S.image (fun k => k / s) ⊆ U := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hu
    exact hU k (mem_filter.mp hk).1 (mem_filter.mp hk).2
  calc
    supportClassMass D s = ∑ k ∈ S, ampProd 1 s * ampProd 1 (k/s) := by
      refine sum_congr rfl fun k hk => ?_
      have hcop := squarefree_cofactor_coprime (hsq k (mem_filter.mp hk).1)
      rw [(mem_filter.mp hk).2] at hcop
      have h := ampProd_mul 1 (hcop.symm.coprime_dvd_left hs)
      rwa [hmul k hk] at h
    _ = ∑ u ∈ S.image (fun k => k / s), ampProd 1 s * ampProd 1 u :=
      (sum_image (f := fun u => ampProd 1 s * ampProd 1 u) hinj).symm
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
        mul_nonneg (ampProd_nonneg _ _) (ampProd_nonneg _ _)

/-- The quotient belonging to any squarefree support label in the class is
coprime to the wheel and lies below the divided radius. -/
theorem cofactor_mem_of_class {k s : ℕ} {R z : ℝ}
    (hk : k ∈ support R z) (hclass : k.gcd 210 = s) :
    k/s ∈ (support (R/s) z).filter (·.Coprime 210) := by
  have hs : s ∣ 210 := hclass ▸ Nat.gcd_dvd_right _ _
  have hs₀ : (0 : ℝ) < s := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hs (by decide : 0 < 210)
  have hsk : s ∣ k := hclass ▸ Nat.gcd_dvd_left _ _
  have hmul := Nat.mul_div_cancel' hsk
  obtain ⟨hlt, hsq, hcap⟩ := mem_support.mp hk
  have hdu : k/s ∣ k := Nat.div_dvd_of_dvd hsk
  have huR : (k/s : ℕ) < R / (s : ℝ) := by
    rw [lt_div_iff₀ hs₀, mul_comm]
    have h : (s : ℝ)*(k/s : ℕ) = k := by exact_mod_cast hmul
    rwa [h]
  have hcop := squarefree_cofactor_coprime hsq
  rw [hclass] at hcop
  exact mem_filter.mpr ⟨mem_support.mpr ⟨huR, hsq.squarefree_of_dvd hdu, fun p hp =>
    hcap p (Nat.primeFactors_mono hdu hsq.ne_zero hp)⟩, hcop⟩

/-- Enlarge a support class to all squarefree labels below the radius. -/
theorem supportClassMass_le_full (D : Finset ℕ) (R : ℝ)
    (hD : ∀ k ∈ D, (k : ℝ) < R ∧ Squarefree k) {s : ℕ} (hs : s ∣ 210) :
    supportClassMass D s ≤ ampProd 1 s * classMass 1 210 (R/s) := by
  apply supportClassMass_le_cofactor_sum D _ (fun k hk => (hD k hk).2) hs
  intro k hk hclass
  obtain ⟨hkR, hsq⟩ := hD k hk
  have hmem : k ∈ support R R := by
    refine mem_support.mpr ⟨hkR, hsq, fun p hp => ?_⟩
    have hpk : p ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
    exact lt_of_le_of_lt (by exact_mod_cast hpk) hkR
  obtain ⟨hu, hc⟩ := mem_filter.mp (cofactor_mem_of_class hmem hclass)
  obtain ⟨hlt, hsq', _⟩ := mem_support.mp hu
  refine mem_filter.mpr ⟨mem_support.mpr ⟨hlt, hsq', fun p hp => ?_⟩, hc⟩
  have hpu : p ≤ k/s :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hsq'.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
  exact lt_of_le_of_lt (by exact_mod_cast hpu) hlt

private theorem totient_pos_real {k : ℕ} (hk : Squarefree k) : (0 : ℝ) < k.totient := by
  exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk.ne_zero))

private theorem pairSum_discrepancy_class_bound {k l : ℕ}
    (hk : Squarefree k) (hl : Squarefree l) (X A : ℝ) {B q : ℝ}
    (hB : 0 < B) (hq : 0 < q) :
    |pairSum k l (discrepancy X A B q)| / ((k.totient : ℝ)*l.totient) ≤
      q / (4*B) * ((signedKernel (k.gcd 210) (l.gcd 210) : ℝ) * ampProd 1 k * ampProd 1 l) := by
  let s := k.gcd 210
  let t := l.gcd 210
  let u := k / s
  let v := l / t
  have hs : s ∣ 210 := Nat.gcd_dvd_right _ _
  have ht : t ∣ 210 := Nat.gcd_dvd_right _ _
  have hku : s*u = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hlv : t*v = l := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hsu : s.Coprime u := (squarefree_cofactor_coprime hk).symm.coprime_dvd_left hs
  have htv : t.Coprime v := (squarefree_cofactor_coprime hl).symm.coprime_dvd_left ht
  have hn₁ : numerator k = numerator s * numerator u :=
    (congrArg numerator hku.symm).trans (numerator_coprime_mul hsu)
  have hn₂ : numerator l = numerator t * numerator v :=
    (congrArg numerator hlv.symm).trans (numerator_coprime_mul htv)
  have hφ₁ := totient_pos_real hk
  have hφ₂ := totient_pos_real hl
  have h := pairSum_discrepancy_le s t u v hs ht
    (squarefree_cofactor_coprime hk) (squarefree_cofactor_coprime hl)
    (hku.symm ▸ hk) (hlv.symm ▸ hl) (abs_pairPrimitive_sub_le hs ht) X A hB hq
  rw [hku, hlv] at h
  change _ ≤ q / (4*B) * ((signedKernel s t : ℝ) * ampProd 1 k * ampProd 1 l)
  refine (div_le_div_of_nonneg_right h (mul_pos hφ₁ hφ₂).le).trans_eq ?_
  rw [← numerator_div_totient hk, ← numerator_div_totient hl, hn₁, hn₂]
  simp only [signedKernel, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, numeratorRat_cast]
  field_simp [hB.ne', hφ₁.ne', hφ₂.ne', (numerator_pos s).ne', (numerator_pos t).ne']

private theorem sum_discrepancy_classes (D E : Finset ℕ) :
    (∑ k ∈ D, ∑ l ∈ E,
      (signedKernel (k.gcd 210) (l.gcd 210) : ℝ) * ampProd 1 k * ampProd 1 l) =
        signedClassPair (supportClassMass D) (supportClassMass E) := by
  have hm (S : Finset ℕ) : ∀ k ∈ S, k.gcd 210 ∈ (210 : ℕ).divisors :=
    fun k _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k 210, by decide⟩
  rw [← sum_fiberwise_of_maps_to (hm D)]
  unfold signedClassPair supportClassMass
  refine sum_congr rfl fun s _ => ?_
  calc
    _ = ∑ k ∈ D with k.gcd 210 = s,
          ∑ t ∈ (210 : ℕ).divisors, ∑ l ∈ E with l.gcd 210 = t,
            (signedKernel s t : ℝ) * ampProd 1 k * ampProd 1 l := by
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_fiberwise_of_maps_to (hm E)]
      refine sum_congr rfl fun t _ => sum_congr rfl fun l hl => ?_
      rw [(mem_filter.mp hk).2, (mem_filter.mp hl).2]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      simp only [mul_sum, sum_mul]
      all_goals exact sum_comm

/-- Averaged bilinear discrepancy of two unmodified Selberg optima. -/
theorem bilinear_discrepancy_le_classes (D E : Finset ℕ)
    (hD : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hE : ∀ k ∈ E, ∀ d, d ∣ k → d ∈ E)
    (hsD : ∀ k ∈ D, Squarefree k) (hsE : ∀ k ∈ E, Squarefree k)
    (X A : ℝ) {B q : ℝ} (hB : 0 < B) (hq : 0 < q) :
    |∑ d ∈ D, ∑ e ∈ E, weight D d * weight E e * discrepancy X A B q (d.lcm e)| ≤
      q / (4*B) * signedClassPair (supportClassMass D) (supportClassMass E) /
        (gram D * gram E) := by
  have hn (S : Finset ℕ) : 0 ≤ gram S := by
    unfold gram
    positivity
  have hG := mul_nonneg (hn D) (hn E)
  rw [sum_bilinear_lcm_eq D E hD hE hsD hsE, abs_div, abs_of_nonneg hG]
  apply div_le_div_of_nonneg_right _ hG
  rw [← sum_discrepancy_classes, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
  have hφ₁ := totient_pos_real (hsD _ hk)
  have hφ₂ := totient_pos_real (hsE _ hl)
  rw [abs_div, abs_of_pos (mul_pos hφ₁ hφ₂)]
  exact pairSum_discrepancy_class_bound (hsD _ hk) (hsE _ hl) X A hB hq

/-- Averaged signed error of the square of the unmodified Selberg optimum. -/
theorem signed_discrepancy_le_classes (D : Finset ℕ)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k)
    (X A : ℝ) {B q : ℝ} (hB : 0 < B) (hq : 0 < q) :
    |∑ d ∈ D, ∑ e ∈ D, weight D d * weight D e * discrepancy X A B q (d.lcm e)| ≤
      q / (4*B) * signedClassForm (supportClassMass D) / gram D ^ 2 := by
  simpa [signedClassForm, pow_two] using
    bilinear_discrepancy_le_classes D D hclosed hclosed hsq hsq X A hB hq

/-- A single upper vector on the normalized masses controls the mixed pair at
two different radii. The scalar quadratic form is evaluated only once. -/
theorem bilinear_discrepancy_le_common (D E : Finset ℕ)
    (hD : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hE : ∀ k ∈ E, ∀ d, d ∣ k → d ∈ E)
    (hsD : ∀ k ∈ D, Squarefree k) (hsE : ∀ k ∈ E, Squarefree k)
    (X A : ℝ) {B q : ℝ} (hB : 0 < B) (hq : 0 < q)
    (R T : ℝ) (F : ℕ → ℝ)
    (hF : ∀ s : ℕ, s ∣ 210 → supportClassMass D s ≤ R^2 * F s)
    (hF' : ∀ s : ℕ, s ∣ 210 → supportClassMass E s ≤ T^2 * F s) :
    |∑ d ∈ D, ∑ e ∈ E, weight D d * weight E e * discrepancy X A B q (d.lcm e)| ≤
      q / (4*B) * signedClassForm F * (R^2 / gram D) * (T^2 / gram E) := by
  have hn (S : Finset ℕ) : 0 ≤ gram S := by unfold gram; positivity
  have h := signedClassPair_mono (f₁ := supportClassMass D) (f₂ := supportClassMass E)
    (fun _ _ => sum_nonneg fun k _ => ampProd_nonneg 1 k)
    (fun _ _ => sum_nonneg fun k _ => ampProd_nonneg 1 k)
    hF hF'
  rw [signedClassPair_scale] at h
  refine (bilinear_discrepancy_le_classes D E hD hE hsD hsE X A hB hq).trans ?_
  calc
    _ ≤ q / (4*B) * (R^2*T^2 * signedClassForm F) / (gram D * gram E) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
        (mul_nonneg (hn D) (hn E))
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The signed part of a positive mixture is bounded by the square of the
weighted sum of the radii squared over their Gram sums. -/
theorem mixture_discrepancy_le_common {ι : Type*} (I : Finset ι)
    (D : ι → Finset ℕ) (R α : ι → ℝ) (F : ℕ → ℝ)
    (hD : ∀ i ∈ I, ∀ k ∈ D i, ∀ d, d ∣ k → d ∈ D i)
    (hsD : ∀ i ∈ I, ∀ k ∈ D i, Squarefree k)
    (hα : ∀ i ∈ I, 0 ≤ α i)
    (hF : ∀ i ∈ I, ∀ s : ℕ, s ∣ 210 → supportClassMass (D i) s ≤ (R i)^2 * F s)
    (X A : ℝ) {B q : ℝ} (hB : 0 < B) (hq : 0 < q) :
    |∑ i ∈ I, ∑ j ∈ I, α i * α j *
        (∑ d ∈ D i, ∑ e ∈ D j, weight (D i) d * weight (D j) e *
          discrepancy X A B q (d.lcm e))| ≤
      q / (4*B) * signedClassForm F * (∑ i ∈ I, α i * ((R i)^2 / gram (D i)))^2 := by
  let β : ι → ℝ := fun i => α i * ((R i)^2 / gram (D i))
  let price := q / (4*B) * signedClassForm F
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, price * β i * β j := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hα i hi) (hα j hj))]
      have h := mul_le_mul_of_nonneg_left
        (bilinear_discrepancy_le_common (D i) (D j) (hD i hi) (hD j hj)
          (hsD i hi) (hsD j hj) X A hB hq (R i) (R j) F (hF i hi) (hF j hj))
        (mul_nonneg (hα i hi) (hα j hj))
      refine h.trans_eq ?_
      unfold price β
      ring
    _ = _ := by
      change _ = price * (∑ i ∈ I, β i)^2
      rw [pow_two]
      simp only [mul_sum, sum_mul]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Normalize the class bound by the fourth power of the support radius. -/
theorem signed_discrepancy_le (D : Finset ℕ)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k)
    (X A : ℝ) {B q : ℝ} (hB : 0 < B) (hq : 0 < q)
    (R : ℝ) (K : ℚ) (hK : signedClassForm (supportClassMass D) ≤ R^4 * (K : ℝ)) :
    |∑ d ∈ D, ∑ e ∈ D, weight D d * weight D e * discrepancy X A B q (d.lcm e)| ≤
      q * R^4 * (K : ℝ) / (4*B*gram D^2) := by
  refine (signed_discrepancy_le_classes D hclosed hsq X A hB hq).trans ?_
  calc
    _ ≤ q / (4*B) * (R^4 * (K : ℝ)) / gram D^2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK (by positivity)) (sq_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- Finite checkers can supply rational upper prices for the normalized class masses. -/
theorem signed_discrepancy_le_rational (D : Finset ℕ)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k)
    (X A : ℝ) {B q : ℝ} (hB : 0 < B) (hq : 0 < q) (R : ℝ)
    (F : ℕ → ℚ) (K : ℚ)
    (hF : ∀ s : ℕ, s ∣ 210 → supportClassMass D s ≤ R^2 * (F s : ℝ))
    (hK : ∑ s ∈ (210 : ℕ).divisors, ∑ t ∈ (210 : ℕ).divisors,
      signedKernel s t * F s * F t ≤ K) :
    |∑ d ∈ D, ∑ e ∈ D, weight D d * weight D e * discrepancy X A B q (d.lcm e)| ≤
      q * R^4 * (K : ℝ) / (4*B*gram D^2) := by
  apply signed_discrepancy_le D hclosed hsq X A hB hq R K
  have h := signedClassForm_mono (f := supportClassMass D)
    (fun s _ => sum_nonneg fun k _ => ampProd_nonneg 1 k) hF
  rw [signedClassForm_scale, ← pow_mul] at h
  have hR₄ : (0 : ℝ) ≤ R^4 := by positivity
  have hcast : ((∑ s ∈ (210 : ℕ).divisors, ∑ t ∈ (210 : ℕ).divisors,
      signedKernel s t * F s * F t : ℚ) : ℝ) ≤ (K : ℝ) :=
    Rat.cast_le.mpr hK
  have hform : signedClassForm (fun s => (F s : ℝ)) ≤ (K : ℝ) := by
    simpa only [signedClassForm, signedClassPair, Rat.cast_sum, Rat.cast_mul] using hcast
  exact h.trans (mul_le_mul_of_nonneg_left hform hR₄)

end
end Legendre.P2.Moment
