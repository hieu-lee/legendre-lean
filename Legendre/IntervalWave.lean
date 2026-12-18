import Legendre.Bilinear
import Legendre.Saw

/-!
# Discrepancy on a short interval, before separating its endpoints

For H ≤ F, price each doubling from H to F using the frequency sum
at the new length. The factor 1/H from a single correction thus becomes
a harmonic cost divided by F. The order-H wave still uses the mean
value theorem to compare the endpoints.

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
    (hH : 0 < H) {C : ℝ} (hc : 0 ≤ C) (hc₂ : harmonic H ≤ C^2) (hf : F^2 ≤ V*H) {Z : ℝ} (hlo : 4*(U:ℝ)*V^2*F^2 ≤ Z)
    (hhi : 64*Z*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U) {α β : ℕ → ℝ}
    (ha : (∑ u ∈ Ioc U (2*U), |α u|^2) ≤ (U:ℝ)) (hb : ∀ v ∈ Ioc V (2*V), |β v| ≤ 1) :
    (∑ j ∈ Icc 1 H, ‖∑ z ∈ box U V,
      (↑(α z.1 * β z.2):ℂ) * e (j * phase θ q Z z)‖) ≤ 32*U*V*H/(F:ℝ)*C := by
  simpa only [box,phase,Complex.ofReal_mul] using
    mean_wave_norm θ hq hU hV hF hH hc hc₂ hf hlo hhi hsize (α:=fun u => (α u:ℂ)) (β:=fun v => (β v:ℂ))
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using ha)
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb)

theorem sum_abs_of_sq {U : ℕ} {α : ℕ → ℝ}
    (ha : (∑ u ∈ Ioc U (2*U), |α u|^2) ≤ (U:ℝ)) :
    (∑ u ∈ Ioc U (2*U), |α u|) ≤ (U:ℝ) := by
  have hh := sum_mul_sq_le_sq_mul_sq (Ioc U (2*U)) (fun u => |α u|) (fun _ => (1:ℝ))
  simp only [one_pow,mul_one,sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*U-U=U by omega] at hh
  apply le_of_sq_le_sq _ (by positivity)
  exact hh.trans ((mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq (sq _).symm)


private theorem harmonic_mono {a b : ℕ} (hab : a ≤ b) : harmonic a ≤ harmonic b :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hab) (by intros; positivity)

private theorem harmonic_double {a : ℕ} (ha : 0 < a) :
    harmonic a + 1/2 ≤ harmonic (2*a) := by
  have he (b : ℕ) : Icc 1 b = Ioc 0 b := by ext; simp only [mem_Icc,mem_Ioc]; omega
  rw [harmonic,harmonic,he,he,←sum_Ioc_consecutive _ (Nat.zero_le a) (by omega : a ≤ 2*a)]
  apply add_le_add_right
  refine le_trans ?_ (sum_le_sum (f:=fun _ => (1:ℝ)/(2*a:ℕ)) fun i hi =>
    one_div_le_one_div_of_le (by exact_mod_cast ha.trans (mem_Ioc.mp hi).1) (by
      exact_mod_cast (mem_Ioc.mp hi).2))
  rw [sum_const,Nat.card_Ioc,show 2*a-a=a by omega,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by field_simp)

/-- Each doubling uses the prefix estimate at its own length. The
number of doublings is controlled by the increase in the harmonic sum. -/
private theorem correction {U V F H : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V)
    (hH : 0 < H) (hHF : H ≤ F) (hf : F^2 ≤ V*H)
    {C : ℝ} (hc : 1 ≤ C) (hc₂ : harmonic F ≤ C^2)
    {Z : ℝ} (hlo : 4*(U:ℝ)*V^2*F^2 ≤ Z) (hhi : 64*Z*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U)
    {α β : ℕ → ℝ} (ha : (∑ u ∈ Ioc U (2*U), |α u|^2) ≤ (U:ℝ))
    (hb : ∀ v ∈ Ioc V (2*V), |β v| ≤ 1) :
    |low θ q U V F α β Z - low θ q U V H α β Z| ≤
      192*((U:ℝ)*V/F)*C*harmonic F := by
  have hF := hH.trans_le hHF
  let B := 64*((U:ℝ)*V/F)*C
  have hB : 0 ≤ B := by unfold B; positivity
  have step (a b : ℕ) (ha₀ : H ≤ a) (hab : a ≤ b) (hbF : b ≤ F) (hb₂ : b ≤ 2*a) :
      |low θ q U V b α β Z - low θ q U V a α β Z| ≤ B := by
    have ha' := hH.trans_le ha₀
    have hw := full θ q hq hU hV hF (ha'.trans_le hab) (zero_le_one.trans hc)
      ((harmonic_mono hbF).trans hc₂) (hf.trans (Nat.mul_le_mul_left V (ha₀.trans hab)))
      hlo hhi hsize ha hb
    have h := wave_correction (S:=box U V) (B:=32*U*V*b/(F:ℝ)*C) (x:=phase θ q Z) (w:=fun z => α z.1 * β z.2) ha' hab hw
    simp only [mul_sub,sum_sub_distrib] at h
    refine h.trans ?_
    unfold B
    rw [div_le_iff₀ (by positivity)]
    have hb' : (b:ℝ) ≤ 2*a := by exact_mod_cast hb₂
    field_simp
    linarith only [hb']
  have bound (n a : ℕ) (ha₀ : H ≤ a) (haF : a ≤ F) (hn : F ≤ a+n) :
      |low θ q U V F α β Z - low θ q U V a α β Z| ≤
        B*(1+2*(harmonic F-harmonic a)) := by
    induction n generalizing a with
    | zero =>
      rw [show a=F by omega,sub_self,abs_zero,sub_self]
      positivity
    | succ n ih =>
      by_cases h : F ≤ 2*a
      · exact (step a F ha₀ haF le_rfl h).trans
          (le_mul_of_one_le_right hB (by linarith only [harmonic_mono haF]))
      have ha' := hH.trans_le ha₀
      have h₂ := ih (2*a) (by omega) (by omega) (by omega)
      refine (abs_sub_le _ (low θ q U V (2*a) α β Z) _).trans
        ((add_le_add h₂ (step a (2*a) ha₀ (by omega) (by omega) le_rfl)).trans ?_)
      linarith only [mul_le_mul_of_nonneg_left (harmonic_double ha') hB]
  refine (bound F H le_rfl hHF (by omega)).trans ?_
  have h : 1+2*(harmonic F-harmonic H) ≤ 3*harmonic F := by
    linarith only [harmonic_one hH,harmonic_one hF]
  exact (mul_le_mul_of_nonneg_left h hB).trans_eq (by unfold B; ring)

private theorem endpoint {U V F H : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V)
    (hH : 0 < H) (hHF : H ≤ F) (hf : F^2 ≤ V*H)
    {C : ℝ} (hc : 1 ≤ C) (hc₂ : harmonic F ≤ C^2)
    {Z : ℝ} (hlo : 4*(U:ℝ)*V^2*F^2 ≤ Z) (hhi : 64*Z*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U)
    {α β : ℕ → ℝ} (ha : (∑ u ∈ Ioc U (2*U), |α u|^2) ≤ (U:ℝ))
    (hb : ∀ v ∈ Ioc V (2*V), |β v| ≤ 1) :
    |center θ q U V α β Z + low θ q U V H α β Z| ≤ 452*((U:ℝ)*V/F)*C*harmonic F := by
  have hF := hH.trans_le hHF
  have hF' : (0:ℝ) < F := by exact_mod_cast hF
  let w := fun z : ℕ × ℕ => α z.1 * β z.2
  have hw : (∑ z ∈ box U V, |w z|) ≤ ((box U V).card:ℝ) := by
    have hu := sum_abs_of_sq ha
    have hv : (∑ v ∈ Ioc V (2*V), |β v|) ≤ (V:ℝ) := by
      refine (sum_le_sum hb).trans_eq ?_
      rw [sum_const,Nat.card_Ioc,show 2*V-V=V by omega,nsmul_eq_mul,mul_one]
    rw [box,sum_product,card_product,Nat.card_Ioc,Nat.card_Ioc,
      show 2*U-U=U by omega,show 2*V-V=V by omega,Nat.cast_mul]
    simp only [w,abs_mul,←mul_sum,←sum_mul]
    exact mul_le_mul hu hv (by positivity) (by positivity)
  have hcard : (box U V).card = U*V := by
    rw [box,card_product,Nat.card_Ioc,Nat.card_Ioc,show 2*U-U=U by omega,show 2*V-V=V by omega]
  have hfull (a b : ℕ → ℝ) (ha : (∑ u ∈ Ioc U (2*U), |a u|^2) ≤ (U:ℝ))
      (hb : ∀ v ∈ Ioc V (2*V), |b v| ≤ 1) :
      (∑ j ∈ Icc 1 F, ‖∑ z ∈ box U V,
        (↑(a z.1 * b z.2):ℂ) * e (j * phase θ q Z z)‖) ≤ 32*U*V*C := by
    refine (full θ q hq hU hV hF hF (zero_le_one.trans hc) hc₂ (hf.trans (Nat.mul_le_mul_left V hHF)) hlo hhi hsize ha hb).trans_eq ?_
    rw [mul_div_cancel_right₀ _ hF'.ne']
  have hwa : (∑ j ∈ Icc 1 F, ‖∑ z ∈ box U V,
      (↑|w z|:ℂ) * e (j * phase θ q Z z)‖) ≤ 32*U*V*C := by
    simpa only [w,abs_mul] using hfull (fun u => |α u|) (fun v => |β v|)
      (by simpa using ha) (by simpa using hb)
  have hr := wave_residual_of_sum (x:=phase θ q Z) hF hw hwa
  have hd := correction θ q hq hU hV hH hHF hf hc hc₂ hlo hhi hsize ha hb
  rw [hcard,Nat.cast_mul] at hr
  conv_lhs at hr => simp only [mul_add,sum_add_distrib]
  change |center θ q U V α β Z + low θ q U V F α β Z| ≤ _ at hr
  refine le_trans (b:=|center θ q U V α β Z + low θ q U V F α β Z| +
    |low θ q U V F α β Z - low θ q U V H α β Z|) ?_ ((add_le_add hr hd).trans ?_)
  · have hs := abs_sub (center θ q U V α β Z + low θ q U V F α β Z)
      (low θ q U V F α β Z - low θ q U V H α β Z)
    rwa [show center θ q U V α β Z + low θ q U V F α β Z - (low θ q U V F α β Z - low θ q U V H α β Z) =
      center θ q U V α β Z + low θ q U V H α β Z by ring] at hs
  have h₀ := zero_le_one.trans (harmonic_one hF)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hc h₀]

private theorem scaled_sq {U : ℕ} (hU : 0 < U)
    {α : ℕ → ℝ} (ha : (∑ u ∈ Ioc U (2*U), |α u|^2) ≤ (U:ℝ)) :
    (∑ u ∈ Ioc U (2*U), |α u * ((U:ℝ)/u)|^2) ≤ (U:ℝ) := by
  refine le_trans (sum_le_sum fun u hu => ?_) ha
  have hh : (U:ℝ) < u := by exact_mod_cast (mem_Ioc.mp hu).1
  have hp := lt_trans (show 0 < (U:ℝ) by exact_mod_cast hU) hh
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((U:ℝ)/u))]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hp).mpr hh.le)) 2

private theorem scaled_weights {U : ℕ} (hU : 0 < U)
    {α : ℕ → ℝ} (ha : ∀ u ∈ Ioc U (2*U), |α u| ≤ 1) :
    ∀ u ∈ Ioc U (2*U), |α u * ((U:ℝ)/u)| ≤ 1 := by
  intro u hu
  have hh : (U:ℝ) < u := by exact_mod_cast (mem_Ioc.mp hu).1
  have hp := lt_trans (show (0:ℝ) < U by exact_mod_cast hU) hh
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((U:ℝ)/u))]
  exact ((mul_le_of_le_one_left (by positivity) (ha u hu)).trans ((div_le_one hp).mpr hh.le))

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
    {C : ℝ} (hc : 1 ≤ C) (hc₂ : harmonic F ≤ C^2)
    {X Y : ℝ} (hxy : X ≤ Y) (hlo : 4*(U:ℝ)*V^2*F^2 ≤ X)
    (hhi : 64*Y*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U) {α β : ℕ → ℝ}
    (ha : (∑ u ∈ Ioc U (2*U), |α u|^2) ≤ (U:ℝ)) (hb : ∀ v ∈ Ioc V (2*V), |β v| ≤ 1) :
    |low θ q U V H α β Y - low θ q U V H α β X| ≤ 64*((Y-X)*H/F)*C := by
  let d := slope θ q U V H α β
  have hF := hH.trans_le hHF
  let a := fun u => α u * ((U:ℝ)/u)
  let b := fun v => β v * ((V:ℝ)/v)
  have hbound (Z : ℝ) (hz : Z ∈ Set.Ico X Y) : ‖d Z‖ ≤ 64*((H:ℝ)/F)*C := by
    have hh := full θ q hq (α:=a) (β:=b) hU hV hF hH (zero_le_one.trans hc)
      ((harmonic_mono hHF).trans hc₂) hf (hlo.trans hz.1)
      (le_trans (by gcongr; exact hz.2.le) hhi) hsize
      (scaled_sq hU ha) (scaled_weights hV hb)
    have hc := kernel_oscillation (S:=box U V) (x:=phase θ q Z)
      (w:=fun z => a z.1 * b z.2) (H:=H) (q:=H)
      (B:=32*U*V*H/(F:ℝ)*C) hh le_rfl
    unfold a b at hc
    rw [←slope_scale,abs_mul,abs_of_pos (by positivity : 0 < (U:ℝ)*V)] at hc
    rw [Real.norm_eq_abs]
    apply le_of_mul_le_mul_left _ (show 0 < (U:ℝ)*V by positivity)
    exact hc.trans_eq (by ring)
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (a:=X) (b:=Y) (f':=d)
    (fun z _ => (low_derivative θ q U V H α β z).hasDerivWithinAt) hbound Y (Set.right_mem_Icc.mpr hxy)
  rw [Real.norm_eq_abs] at hm
  exact hm.trans_eq (by ring)

/-- Bilinear discrepancy of an interval, using its width in the
low-frequency cost rather than bounding the endpoints separately.
The translation is periodic in the first label, arbitrary in the second. -/
theorem interval_norm_envelope {U V F H : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V)
    (hH : 0 < H) (hHF : H ≤ F) (hf : F^2 ≤ V*H)
    {X Y : ℝ} (hxy : X ≤ Y) (hlo : 4*(U:ℝ)*V^2*F^2 ≤ X)
    (hhi : 64*Y*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U) {α β : ℕ → ℝ}
    (ha : (∑ u ∈ Ioc U (2*U), |α u|^2) ≤ (U:ℝ)) (hb : ∀ v ∈ Ioc V (2*V), |β v| ≤ 1)
    {C A : ℝ} (hc : 1 ≤ C) (hc₂ : harmonic F ≤ C^2)
    (ha₀ : (U:ℝ)*V/F ≤ A) (hb₀ : H = 1 ∨ (Y-X)*H/F ≤ A) :
    |∑ u ∈ Ioc U (2*U), ∑ v ∈ Ioc V (2*V),
      α u * β v * (Int.fract (Y/((u:ℝ)*v) + θ (u%q) v) - Int.fract (X/((u:ℝ)*v) + θ (u%q) v))| ≤
      1024*A*C*harmonic F := by
  have hF := hH.trans_le hHF
  have hA : 0 ≤ A := le_trans (by positivity) ha₀
  have hd : |low θ q U V H α β Y - low θ q U V H α β X| ≤ 64*A*C := by
    rcases hb₀ with rfl|h
    · simp only [low,wave,Ico_self,sum_empty,mul_zero,sum_const_zero,sub_zero,abs_zero]
      positivity
    exact (low_difference θ q hq hU hV hH hHF hf hc hc₂ hxy hlo hhi hsize ha hb).trans
      (by gcongr)
  have hy := endpoint θ q hq hU hV hH hHF hf hc hc₂ (hlo.trans hxy) hhi hsize ha hb
  have hx := endpoint θ q hq hU hV hH hHF hf hc hc₂ hlo
    (le_trans (by gcongr) hhi) hsize ha hb
  have he : center θ q U V α β Y - center θ q U V α β X =
      ∑ u ∈ Ioc U (2*U), ∑ v ∈ Ioc V (2*V),
      α u * β v * (Int.fract (Y/((u:ℝ)*v) + θ (u%q) v) - Int.fract (X/((u:ℝ)*v) + θ (u%q) v)) := by
    unfold center box phase
    rw [←sum_sub_distrib,sum_product]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [←he]
  have hh := harmonic_one hF
  have h₁ : 452*((U:ℝ)*V/F)*C*harmonic F ≤ 452*A*C*harmonic F := by gcongr
  have h₂ := le_mul_of_one_le_right (by positivity : 0 ≤ A*C) hh
  rw [abs_le] at hd hx hy ⊢
  constructor <;> linarith only [hd.1,hd.2,hx.1,hx.2,hy.1,hy.2,h₁,h₂,
    show 0 ≤ A*C by positivity]

theorem interval_bound {U V F H : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V)
    (hH : 0 < H) (hHF : H ≤ F) (hf : F^2 ≤ V*H)
    {X Y : ℝ} (hxy : X ≤ Y) (hlo : 4*(U:ℝ)*V^2*F^2 ≤ X)
    (hhi : 64*Y*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U) {α β : ℕ → ℝ}
    (ha : ∀ u ∈ Ioc U (2*U), |α u| ≤ 1) (hb : ∀ v ∈ Ioc V (2*V), |β v| ≤ 1)
    {C A : ℝ} (hc : 1 ≤ C) (hc₂ : harmonic F ≤ C^2)
    (ha₀ : (U:ℝ)*V/F ≤ A) (hb₀ : H = 1 ∨ (Y-X)*H/F ≤ A) :
    |∑ u ∈ Ioc U (2*U), ∑ v ∈ Ioc V (2*V),
      α u * β v * (Int.fract (Y/((u:ℝ)*v) + θ (u%q) v) - Int.fract (X/((u:ℝ)*v) + θ (u%q) v))| ≤
      1024*A*C*harmonic F := by
  apply interval_norm_envelope θ q hq hU hV hH hHF hf hxy hlo hhi hsize _ hb hc hc₂ ha₀ hb₀
  refine (sum_le_sum fun u hu => pow_le_pow_left₀ (abs_nonneg _) (ha u hu) 2).trans_eq ?_
  rw [sum_const,Nat.card_Ioc,show 2*U-U=U by omega,nsmul_eq_mul,one_pow,mul_one]

theorem interval_bound_of_sq {U V F H : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V)
    (hH : 0 < H) (hHF : H ≤ F) (hf : F^2 ≤ V*H)
    {X Y : ℝ} (hxy : X ≤ Y) (hlo : 4*(U:ℝ)*V^2*F^2 ≤ X)
    (hhi : 64*Y*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U) {α β : ℕ → ℝ}
    (ha : (∑ u ∈ Ioc U (2*U), |α u|^2) ≤ (U:ℝ)) (hb : ∀ v ∈ Ioc V (2*V), |β v| ≤ 1) :
    |∑ u ∈ Ioc U (2*U), ∑ v ∈ Ioc V (2*V),
      α u * β v * (Int.fract (Y/((u:ℝ)*v) + θ (u%q) v) - Int.fract (X/((u:ℝ)*v) + θ (u%q) v))| ≤
      1024*((U:ℝ)*V/H + (Y-X)*H/F)*(harmonic F)^2 := by
  have one := harmonic_one (hH.trans_le hHF)
  have f : (0:ℝ)<H := by exact_mod_cast hH
  have wh := sub_nonneg.mpr hxy
  have h := interval_norm_envelope θ q hq hU hV hH hHF hf hxy hlo hhi hsize ha hb
    (C:=harmonic F) (A:=(U:ℝ)*V/H + (Y-X)*H/F) one (by nlinarith)
    (le_trans (div_le_div_of_nonneg_left (by positivity) f (by exact_mod_cast hHF)) (le_add_of_nonneg_right (by positivity)))
    (Or.inr (le_add_of_nonneg_left (by positivity)))
  exact h.trans_eq (by ring)
end Legendre.Reciprocal
