import Legendre.MaxShift.Fejer
import Legendre.MaxShift.Signed
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal Legendre.Fejer
noncomputable section

private def rectangle (U V : ℕ) := (Ioc U (2*U)) ×ˢ (Ioc V (2*V))
private def coord (Z : ℝ) (s : ℕ × ℕ) := Z/((s.1:ℝ)*s.2)
private def weight (a b : ℕ → ℝ) (s : ℕ × ℕ) := a s.1*b s.2

private lemma rectangle_prefix (Z : ℝ) (U V H : ℕ) (a b : ℕ→ℝ) :
  (∑ s ∈ rectangle U V, ((weight a b s:ℝ):ℂ)*∑ h ∈ Icc 1 H,e (h*coord Z s)) =
  signedWave Z U V H (fun u => (a u:ℂ)) (fun v => (b v:ℂ)) := by
  simp only [rectangle,signedWave,weight,coord,sum_product,mul_sum,Complex.ofReal_mul,mul_assoc]

private lemma weighted_small {a : ℕ→ℝ} {U : ℕ} (ha : ∀u∈Ioc U (2*U), |a u| ≤ 1) :
    ∀ u ∈ Ioc U (2*U), |a u*((U:ℝ)/u)| ≤ 1 := by
  intro u hu
  have he : (U:ℝ)<u := by exact_mod_cast (mem_Ioc.mp hu).1
  have hp := (Nat.cast_nonneg (α:=ℝ) U).trans_lt he
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (U:ℝ)/u)]
  exact ((mul_le_of_le_one_left (by positivity) (ha u hu)).trans ((div_le_one hp).mpr he.le))

/-- Signed-wave cancellation controls the floor-count discrepancy at the two
endpoints of a *translated* interval. The frequency estimate pays the width
Y−X, not the height Y. -/
theorem critical_discrepancy {P N X Y J : ℝ} {U V F g : ℕ} (a b : ℕ → ℝ)
    (hP : 64 ≤ P) (hN₀ : P^10000 ≤ N) (hN₁ : N ≤ P^10130)
    (hX : N^2 ≤ X) (hY : Y ≤ 32*N^2) (hXY : X ≤ Y)
    (hU₀ : P^9800 ≤ (U:ℝ)) (hU₁ : (U:ℝ) ≤ P^9997)
    (hV₀ : P^2490 ≤ (V:ℝ)) (hV₁ : (V:ℝ) ≤ P^2620)
    (hF : 0 < F) (hFmax : (F:ℝ)*N ≤ P^2*U*V) (hJ : 0 < J)
    (hg : P^5250 ≤ (2:ℝ)^g) (hg' : 10000*((g:ℝ)+1) ≤ P^2) (hsave : 204*J^2*((g:ℝ)+1)^5 ≤ P)
    (ha : ∀ u∈Ioc U (2*U), |a u| ≤ 1) (hb : ∀ v∈Ioc V (2*V), |b v| ≤ 1) :
    |∑ u ∈ Ioc U (2*U), ∑ v ∈ Ioc V (2*V), a u*b v *
      (Int.fract (Y/((u:ℝ)*v)) - Int.fract (X/((u:ℝ)*v)))| ≤
      8/F*((U:ℝ)*V+2*(U*V/J))*harmonic F+(Y-X)*(2/J) := by
  let S := rectangle U V
  let w := weight a b
  let M := (U:ℝ)*V/J
  let W (Z : ℝ) := ∑ s ∈ S, w s * wave F (coord Z s)
  let C (Z : ℝ) := ∑ s ∈ S, w s * (Int.fract (coord Z s)-1/2)
  let d (Z : ℝ) := ∑ s ∈ S, w s * ((kernel F (coord Z s)-1)*(1/((s.1:ℝ)*s.2)))
  have hp : 0 < P := by linarith
  have hN : 0 < N := (pow_pos hp _).trans_le hN₀
  have hU : 0 < (U:ℝ) := (pow_pos hp _).trans_le hU₀
  have hV : 0 < (V:ℝ) := (pow_pos hp _).trans_le hV₀
  have hs (Z : ℝ) (hZ : Z ∈ Set.Icc X Y) (a' b' : ℕ→ℝ)
      (ha' : ∀u∈Ioc U (2*U), |a' u| ≤ 1) (hb' : ∀v∈Ioc V (2*V), |b' v| ≤ 1)
      (H : ℕ) (h : H<F) : ‖∑ s ∈ S, ((weight a' b' s:ℝ):ℂ)*∑ j ∈ Icc 1 H,e (j*coord Z s)‖ ≤ M := by
    rw [rectangle_prefix]
    exact prefix_uniform _ _ hP hN₀ hN₁ (hX.trans hZ.1) (hZ.2.trans hY) hU₀ hU₁ hV₀ hV₁
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) hN.le).trans hFmax) hJ hg hg' hsave
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using ha') (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb')
  have hcard : S.card=U*V := by dsimp [S,rectangle]; rw [card_product,Nat.card_Ioc,Nat.card_Ioc,show 2*U-U=U by omega,show 2*V-V=V by omega]
  have hend (Z : ℝ) (hZ : Z ∈ Set.Icc X Y) : |C Z+W Z| ≤ 4/F*((U:ℝ)*V+2*M)*harmonic F := by
    have H := residual_from_prefix S (coord Z) w hF (fun s hs => by
      dsimp [w,weight]; rw [abs_mul]; exact ((mul_le_of_le_one_left (abs_nonneg _) (ha s.1 (mem_product.mp hs).1)).trans (hb s.2 (mem_product.mp hs).2)))
      (fun H hH => by simpa only [weight,w,abs_mul] using (hs Z hZ (fun u => |a u|) (fun v => |b v|)
        (by simpa only [abs_abs] using ha) (by simpa only [abs_abs] using hb) H hH))
    simpa only [mul_add,sum_add_distrib,hcard,Nat.cast_mul,C,W] using H
  have hder (Z : ℝ) : HasDerivAt W (d Z) Z := by
    dsimp [W,d]; refine HasDerivAt.fun_sum fun s _ => ?_
    exact ((wave_deriv F (coord Z s)).comp Z ((hasDerivAt_id' Z).div_const ((s.1:ℝ)*s.2))).const_mul (w s)
  have hbound (Z : ℝ) (hz : Z ∈ Set.Ico X Y) : ‖d Z‖ ≤ 2/J := by
    let a' (u : ℕ) := a u*((U:ℝ)/u)
    let b' (v : ℕ) := b v*((V:ℝ)/v)
    have he : (U:ℝ)*V*d Z = ∑ s ∈ S, weight a' b' s*(kernel F (coord Z s)-1) := by
      dsimp [d]; rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
      dsimp [weight,a',b',w]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
    have hbnd := kernel_from_prefix S (coord Z) (weight a' b') hF
      (hs Z ⟨hz.1,hz.2.le⟩ a' b' (weighted_small ha) (weighted_small hb))
    rw [←he,abs_mul,abs_of_pos (mul_pos hU hV)] at hbnd
    rw [Real.norm_eq_abs]
    apply le_of_mul_le_mul_left ?_ (mul_pos hU hV)
    refine hbnd.trans_eq ?_; dsimp [M]; ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a:=X) (b:=Y) (f':=d)
    (fun z _ => (hder z).hasDerivWithinAt) hbound Y (Set.right_mem_Icc.mpr hXY)
  rw [Real.norm_eq_abs] at hmv
  have hx := hend X ⟨le_rfl,hXY⟩; have hy := hend Y ⟨hXY,le_rfl⟩
  have hid : (∑ u ∈ Ioc U (2*U), ∑ v ∈ Ioc V (2*V), a u*b v *
      (Int.fract (Y/((u:ℝ)*v)) - Int.fract (X/((u:ℝ)*v)))) = C Y-C X := by
    dsimp [C,w,S,rectangle,weight,coord]; simp only [sum_product,←sum_sub_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_; ring
  rw [hid,abs_le]
  rcases abs_le.mp hmv with ⟨hm1,hm2⟩
  rcases abs_le.mp hx with ⟨hx1,hx2⟩; rcases abs_le.mp hy with ⟨hy1,hy2⟩
  let E := 4/F*((U:ℝ)*V+2*M)*harmonic F
  have ht : 8/F*((U:ℝ)*V+2*M)*harmonic F+(Y-X)*(2/J) = E+E+(2/J)*(Y-X) := by dsimp [E]; ring
  change -(8/F*((U:ℝ)*V+2*M)*harmonic F+(Y-X)*(2/J)) ≤ C Y-C X ∧ C Y-C X ≤ 8/F*((U:ℝ)*V+2*M)*harmonic F+(Y-X)*(2/J)
  change -E ≤ _ at hx1 hy1
  change _ ≤ E at hx2 hy2
  rw [ht]
  constructor <;> linarith only [hm1,hm2,hx1,hx2,hy1,hy2]

end
end Legendre.SquareShift
