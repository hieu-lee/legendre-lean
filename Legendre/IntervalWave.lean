import Legendre.Bilinear

/-!
# Discrepancy on a short interval, before separating its endpoints

An order-F approximation and its order-H truncation differ by a
polynomial with coefficients bounded by 1/H. The residual and correction
therefore need only the **full** order-F frequency sum. We differentiate
the order-H wave before using the mean value theorem; the derivative
cancels the harmonic denominator of each sine coefficient.

Consequently the diagonal condition is F² ≤ VH rather than F² ≤ V.
This distinction matters for factors near the index of the square.
-/

open Finset Legendre.Fejer
namespace Legendre.Reciprocal

private def box (U V : ℕ) := (Ioc U (2*U)) ×ˢ (Ioc V (2*V))

variable (θ : ℕ → ℕ → ℝ) (q : ℕ)

private noncomputable def phase (Z : ℝ) (z : ℕ × ℕ) := Z/((z.1:ℝ)*z.2) + θ (z.1%q) z.2

private noncomputable def low (U V H : ℕ) (α β : ℕ → ℝ) (Z : ℝ) :=
  ∑ z ∈ box U V, α z.1 * β z.2 * wave H (phase θ q Z z)

private noncomputable def center (U V : ℕ) (α β : ℕ → ℝ) (Z : ℝ) :=
  ∑ z ∈ box U V, α z.1 * β z.2 * (Int.fract (phase θ q Z z)-1/2)

private theorem full {U V F H : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V) (hF : 0 < F)
    (hH : 0 < H) (hf : F^2 ≤ V*H) {Z : ℝ} (hlo : 4*(U:ℝ)*V^2*F^2 ≤ Z)
    (hhi : 64*Z*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U) {α β : ℕ → ℝ}
    (ha : ∀ u ∈ Ioc U (2*U), |α u| ≤ 1) (hb : ∀ v ∈ Ioc V (2*V), |β v| ≤ 1) :
    (∑ j ∈ Icc 1 H, ‖∑ z ∈ box U V,
      (↑(α z.1 * β z.2):ℂ) * e (j * phase θ q Z z)‖) ≤ 32*U*V*H/(F:ℝ)*harmonic H := by
  simpa only [box,phase,Complex.ofReal_mul] using
    mean_wave θ hq hU hV hF hH hf hlo hhi hsize (α:=fun u => (α u:ℂ)) (β:=fun v => (β v:ℂ))
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using ha)
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb)

private theorem endpoint {U V F H : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V)
    (hH : 0 < H) (hHF : H ≤ F) (hf : F^2 ≤ V*H)
    {Z : ℝ} (hlo : 4*(U:ℝ)*V^2*F^2 ≤ Z) (hhi : 64*Z*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U)
    {α β : ℕ → ℝ} (ha : ∀ u ∈ Ioc U (2*U), |α u| ≤ 1)
    (hb : ∀ v ∈ Ioc V (2*V), |β v| ≤ 1) :
    |center θ q U V α β Z + low θ q U V H α β Z| ≤ 292*((U:ℝ)*V/H)*(harmonic F)^2 := by
  have hF := hH.trans_le hHF
  have hF' : (0:ℝ) < F := by exact_mod_cast hF
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  let w := fun z : ℕ × ℕ => α z.1 * β z.2
  have hw (z : ℕ × ℕ) (hz : z ∈ box U V) : |w z| ≤ 1 := by
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    unfold w
    rw [abs_mul]
    exact mul_le_one₀ (ha _ hu) (abs_nonneg _) (hb _ hv)
  have hc : (box U V).card = U*V := by
    rw [box,card_product,Nat.card_Ioc,Nat.card_Ioc,show 2*U-U=U by omega,show 2*V-V=V by omega]
  have hfull (a b : ℕ → ℝ) (ha : ∀ u ∈ Ioc U (2*U), |a u| ≤ 1)
      (hb : ∀ v ∈ Ioc V (2*V), |b v| ≤ 1) :
      (∑ j ∈ Icc 1 F, ‖∑ z ∈ box U V,
        (↑(a z.1 * b z.2):ℂ) * e (j * phase θ q Z z)‖) ≤ 32*U*V*harmonic F := by
    refine (full θ q hq hU hV hF hF (hf.trans (Nat.mul_le_mul_left V hHF)) hlo hhi hsize ha hb).trans_eq ?_
    rw [mul_div_cancel_right₀ _ hF'.ne']
  have hwa : (∑ j ∈ Icc 1 F, ‖∑ z ∈ box U V,
      (↑|w z|:ℂ) * e (j * phase θ q Z z)‖) ≤ 32*U*V*harmonic F := by
    simpa only [w,abs_mul] using hfull (fun u => |α u|) (fun v => |β v|)
      (by simpa using ha) (by simpa using hb)
  have hr := wave_residual (x:=phase θ q Z) hF hw hwa
  have hd := wave_correction (x:=phase θ q Z) (w:=w) hH hHF (hfull α β ha hb)
  rw [hc,Nat.cast_mul] at hr
  conv_lhs at hr => simp only [mul_add,sum_add_distrib]
  conv_lhs at hd => simp only [mul_sub,sum_sub_distrib]
  change |center θ q U V α β Z + low θ q U V F α β Z| ≤ _ at hr
  change |low θ q U V F α β Z - low θ q U V H α β Z| ≤ _ at hd
  refine le_trans (b:=|center θ q U V α β Z + low θ q U V F α β Z| +
    |low θ q U V F α β Z - low θ q U V H α β Z|) ?_ ((add_le_add hr hd).trans ?_)
  · have hs := abs_sub (center θ q U V α β Z + low θ q U V F α β Z)
      (low θ q U V F α β Z - low θ q U V H α β Z)
    rwa [show center θ q U V α β Z + low θ q U V F α β Z - (low θ q U V F α β Z - low θ q U V H α β Z) =
      center θ q U V α β Z + low θ q U V H α β Z by ring] at hs
  have hh := harmonic_one hF
  have h₀ := zero_le_one.trans hh
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) hH'
    (by exact_mod_cast hHF : (H:ℝ) ≤ F)
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (by positivity)) h₀) le_rfl).trans ?_
  field_simp
  linarith only [hh]

private theorem scaled_weights {U : ℕ} (hU : 0 < U)
    {α : ℕ → ℝ} (ha : ∀ u ∈ Ioc U (2*U), |α u| ≤ 1) :
    ∀ u ∈ Ioc U (2*U), |α u * ((U:ℝ)/u)| ≤ 1 := by
  intro u hu
  have hh : (U:ℝ) < u := by exact_mod_cast (mem_Ioc.mp hu).1
  have hp := lt_trans (show (0:ℝ) < U by exact_mod_cast hU) hh
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((U:ℝ)/u))]
  exact mul_le_one₀ (ha u hu) (by positivity) ((div_le_one hp).mpr hh.le)

private noncomputable def slope (U V H : ℕ) (α β : ℕ → ℝ) (Z : ℝ) :=
  ∑ z ∈ box U V, α z.1 * β z.2 *
    ((kernel H (phase θ q Z z)-1) * (1/((z.1:ℝ)*z.2)))

private theorem low_derivative (U V H : ℕ) (α β : ℕ → ℝ) (Z : ℝ) :
    HasDerivAt (low θ q U V H α β) (slope θ q U V H α β Z) Z := by
  unfold low slope
  refine HasDerivAt.fun_sum ?_
  intro z _
  exact ((wave_deriv H (phase θ q Z z)).comp Z
    (((hasDerivAt_id' Z).div_const ((z.1:ℝ)*z.2)).add_const (θ (z.1%q) z.2))).const_mul (α z.1 * β z.2)

private theorem slope_scale (U V H : ℕ) (α β : ℕ → ℝ) (Z : ℝ) :
    (U:ℝ)*V*slope θ q U V H α β Z = ∑ z ∈ box U V,
      (α z.1 * ((U:ℝ)/z.1)) * (β z.2 * ((V:ℝ)/z.2)) * (kernel H (phase θ q Z z)-1) := by
  unfold slope
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem low_difference {U V F H : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V)
    (hH : 0 < H) (hHF : H ≤ F) (hf : F^2 ≤ V*H)
    {X Y : ℝ} (hxy : X ≤ Y) (hlo : 4*(U:ℝ)*V^2*F^2 ≤ X)
    (hhi : 64*Y*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U) {α β : ℕ → ℝ}
    (ha : ∀ u ∈ Ioc U (2*U), |α u| ≤ 1) (hb : ∀ v ∈ Ioc V (2*V), |β v| ≤ 1) :
    |low θ q U V H α β Y - low θ q U V H α β X| ≤ 64*((Y-X)*H/F)*harmonic F := by
  let d := slope θ q U V H α β
  have hF := hH.trans_le hHF
  let a := fun u => α u * ((U:ℝ)/u)
  let b := fun v => β v * ((V:ℝ)/v)
  have hbound (Z : ℝ) (hz : Z ∈ Set.Ico X Y) : ‖d Z‖ ≤ 64*((H:ℝ)/F)*harmonic F := by
    have hh := full θ q hq (α:=a) (β:=b) hU hV hF hH hf (hlo.trans hz.1)
      (le_trans (by gcongr; exact hz.2.le) hhi) hsize
      (scaled_weights hU ha) (scaled_weights hV hb)
    have hc := kernel_oscillation (S:=box U V) (x:=phase θ q Z)
      (w:=fun z => a z.1 * b z.2) (H:=H) (q:=H)
      (B:=32*U*V*H/(F:ℝ)*harmonic H) hh le_rfl
    unfold a b at hc
    rw [←slope_scale,abs_mul,abs_of_pos (by positivity : 0 < (U:ℝ)*V)] at hc
    have hh' : harmonic H ≤ harmonic F :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hHF) (by intros; positivity)
    rw [Real.norm_eq_abs]
    apply le_of_mul_le_mul_left _ (show 0 < (U:ℝ)*V by positivity)
    refine hc.trans ?_
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_left hh' (show 0 ≤ 2*(32*(U:ℝ)*V*H/F) by positivity)).trans_eq
      (by ring)
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (a:=X) (b:=Y) (f':=d)
    (fun z _ => (low_derivative θ q U V H α β z).hasDerivWithinAt) hbound Y (Set.right_mem_Icc.mpr hxy)
  rw [Real.norm_eq_abs] at hm
  exact hm.trans_eq (by ring)

/-- Bilinear discrepancy of an interval, using its width in the
low-frequency cost rather than bounding the endpoints separately.
The translation is periodic in the first label, arbitrary in the second. -/
theorem interval_bound {U V F H : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V)
    (hH : 0 < H) (hHF : H ≤ F) (hf : F^2 ≤ V*H)
    {X Y : ℝ} (hxy : X ≤ Y) (hlo : 4*(U:ℝ)*V^2*F^2 ≤ X)
    (hhi : 64*Y*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U) {α β : ℕ → ℝ}
    (ha : ∀ u ∈ Ioc U (2*U), |α u| ≤ 1) (hb : ∀ v ∈ Ioc V (2*V), |β v| ≤ 1) :
    |∑ u ∈ Ioc U (2*U), ∑ v ∈ Ioc V (2*V),
      α u * β v * (Int.fract (Y/((u:ℝ)*v) + θ (u%q) v) - Int.fract (X/((u:ℝ)*v) + θ (u%q) v))| ≤
      1024*((U:ℝ)*V/H + (Y-X)*H/F)*(harmonic F)^2 := by
  have hd := low_difference θ q hq hU hV hH hHF hf hxy hlo hhi hsize ha hb
  have hy := endpoint θ q hq hU hV hH hHF hf (hlo.trans hxy) hhi hsize ha hb
  have hx := endpoint θ q hq hU hV hH hHF hf hlo
    (le_trans (by gcongr) hhi) hsize ha hb
  have he : center θ q U V α β Y - center θ q U V α β X =
      ∑ u ∈ Ioc U (2*U), ∑ v ∈ Ioc V (2*V),
      α u * β v * (Int.fract (Y/((u:ℝ)*v) + θ (u%q) v) - Int.fract (X/((u:ℝ)*v) + θ (u%q) v)) := by
    unfold center box phase
    rw [←sum_sub_distrib,sum_product]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [←he]
  have h₀ := harmonic_one (hH.trans_le hHF)
  have h₁ : 0 ≤ (Y-X)*H/F := by have := sub_nonneg.mpr hxy; positivity
  have h₂ : (Y-X)*H/F*harmonic F ≤ (Y-X)*H/F*(harmonic F)^2 := by
    apply mul_le_mul_of_nonneg_left _ h₁
    nlinarith only [h₀]
  have h₃ : 0 ≤ (U:ℝ)*V/H*(harmonic F)^2 := by positivity
  have h₄ : 0 ≤ (Y-X)*H/F*(harmonic F)^2 := mul_nonneg h₁ (sq_nonneg _)
  rw [abs_le] at hd hx hy ⊢
  constructor <;> linarith only [hd.1,hd.2,hx.1,hx.2,hy.1,hy.2,h₂,h₃,h₄]

end Legendre.Reciprocal
