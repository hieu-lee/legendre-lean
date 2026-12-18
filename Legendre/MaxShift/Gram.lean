import Legendre.MaxShift.Geometry
import Legendre.Collision
open Finset
open scoped ComplexConjugate
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

/-- Sharp positive-frequency aperture with independent complex bounded
sieve weights in the two coordinates. -/
def signedWave (Z : ℝ) (U V H : ℕ) (α β : ℕ → ℂ) := ∑ u ∈ Ioc U (2*U),
  α u*(∑ v ∈ Ioc V (2*V), β v*(∑ h ∈ Icc 1 H, e (h*(Z/((u:ℝ)*v)))))

private lemma gram {s t : Finset ℕ} (α : ℕ → ℂ) (b : ℕ → ℕ → ℂ) (hα : ∀u∈s, ‖α u‖ ≤ 1) :
  ‖∑ u ∈ s, α u*(∑ v ∈ t, b u v)‖^2 ≤ s.card *∑ v ∈ t, ∑ w ∈ t, ‖∑ u ∈ s, b u v*conj (b u w)‖ := by
  have hw := (norm_sum_le s (fun u => α u*(∑ v ∈ t, b u v))).trans (sum_le_sum (g:=fun u => ‖∑ v ∈ t, b u v‖)
    (fun u hu => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hα u hu)))
  have he : (((∑ u ∈ s, ‖∑ v ∈ t, b u v‖^2):ℝ):ℂ) =
      ∑ v ∈ t, ∑ w ∈ t, ∑ u ∈ s, b u v*conj (b u w) := by
    rw [Complex.ofReal_sum]
    simp only [← Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sum,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hn := congrArg norm he
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hn
  have hc : (∑ u ∈ s, ‖∑ v ∈ t, b u v‖)^2 ≤ s.card*(∑ u ∈ s, ‖∑ v ∈ t,b u v‖^2) := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun u => ‖∑ v ∈ t,b u v‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans (hc.trans (mul_le_mul_of_nonneg_left
    ((le_of_eq hn).trans ((norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _))) (Nat.cast_nonneg _)))

private theorem wave_gram (Z : ℝ) {U V H : ℕ} (α β : ℕ → ℂ) (hα : ∀ u ∈ Ioc U (2*U), ‖α u‖ ≤ 1)
    (hβ : ∀ v ∈ Ioc V (2*V), ‖β v‖ ≤ 1) :
    ‖signedWave Z U V H α β‖^2 ≤ U*(∑ v ∈ Ioc V (2*V), ∑ w ∈ Ioc V (2*V), ‖pairKernel (Z/((v:ℝ)*w)) v w H U‖) := by
  let S := Ioc U (2*U)
  let B := Ioc V (2*V)
  let I := Icc 1 H
  let f (u v h : ℕ) := e (h*(Z/((u:ℝ)*v)))
  let b (u v : ℕ) := β v*(∑ h ∈ I, f u v h)
  have hprice (v : ℕ) (hv : v ∈ B) (w : ℕ) (hw : w ∈ B) :
      ‖∑ u ∈ S, b u v*conj (b u w)‖ ≤ ‖pairKernel (Z/((v:ℝ)*w)) v w H U‖ := by
    have hor (u h j : ℕ) : f u v h * conj (f u w j) = e ((Z/((v:ℝ)*w))*((h*w:ℕ)-(j*v:ℕ):ℝ)/u) := by
      have hvp : 0 < (v:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hv).1
      have hwp : 0 < (w:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hw).1
      dsimp [f]; rw [←e_neg,←e_add]; congr 1; push_cast
      by_cases hz : u=0
      · simp [hz]
      · have hup : 0 < (u:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
        field_simp; ring
    have h₁ (u : ℕ) : b u v*conj (b u w) = (β v*conj (β w)) *
        (∑ h ∈ I, ∑ j ∈ I, e ((Z/((v:ℝ)*w))*((h*w:ℕ)-(j*v:ℕ):ℝ)/u)) := by
      dsimp [b]; rw [map_mul,map_sum]
      have HE : (∑ h ∈ I,f u v h)*(∑ j ∈ I,conj (f u w j)) =
          ∑ h ∈ I, ∑ j ∈ I, e ((Z/((v:ℝ)*w))*((h*w:ℕ)-(j*v:ℕ):ℝ)/u) := by
        rw [sum_mul]; simp only [mul_sum,hor]
      rw [←HE]; ring
    simp_rw [h₁]; rw [←mul_sum,norm_mul,norm_mul,Complex.norm_conj]
    have he : (∑ u ∈ S, ∑ h ∈ I, ∑ j ∈ I, e ((Z/((v:ℝ)*w))*((h*w:ℕ)-(j*v:ℕ):ℝ)/u)) =
        pairKernel (Z/((v:ℝ)*w)) v w H U := by
      unfold pairKernel; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    rw [he]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact ((mul_le_of_le_one_left (norm_nonneg _) (hβ v hv)).trans (hβ w hw))
  have he := gram (s:=S) (t:=B) α b hα
  have hc : S.card=U := by dsimp [S]; rw [Nat.card_Ioc]; omega
  rw [hc] at he
  exact he.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun v hv => sum_le_sum (hprice v hv))) (Nat.cast_nonneg _))

private lemma diag_sum (V H : ℕ) :
    (∑ v ∈ Ioc V (2*V), ∑ w ∈ Ioc V (2*V), ((collisionCount v w H):ℝ)) ≤ 4*H*V*harmonic H := by
  let B := Ioc V (2*V)
  let I := Icc 1 H
  let F (v w h j : ℕ) : ℝ := if h*w=j*v then 1 else 0
  have he := bin_collision (H:=H) (V:=V)
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_product] at he
  calc
    _ = ∑ v ∈ B, ∑ w ∈ B, ∑ h ∈ I, ∑ j ∈ I,F v w h j := by simp only [collisionCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,F,B,I]
    _ = ∑ v ∈ B, ∑ h ∈ I, ∑ w ∈ B, ∑ j ∈ I,F v w h j := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ h ∈ I, ∑ v ∈ B, ∑ w ∈ B, ∑ j ∈ I,F v w h j := sum_comm
    _ = ∑ h ∈ I, ∑ v ∈ B, ∑ j ∈ I, ∑ w ∈ B,F v w h j := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := he

/-- A signed numerator-prefix estimate in the extended critical box with
arbitrary bounded complex denominator weights, and no r/h-modulus losses. -/
theorem prefix_square {P N Z : ℝ} {U V H g : ℕ} (α β : ℕ → ℂ)
    (hP : 64 ≤ P) (hN₀ : P^10000 ≤ N) (hN₁ : N ≤ P^10130)
    (hZ₀ : N^2 ≤ Z) (hZ₁ : Z ≤ 32*N^2)
    (hU₀ : P^9800 ≤ (U:ℝ)) (hU₁ : (U:ℝ) ≤ P^9997)
    (hV₀ : P^2490 ≤ (V:ℝ)) (hV₁ : (V:ℝ) ≤ P^2620)
    (hH : (H:ℝ)*N ≤ P^2*U*V) (hHg : H ≤ 2^g)
    (hg : P^5250 ≤ (2:ℝ)^g) (hg' : 10000*((g:ℝ)+1) ≤ P^2)
    (hα : ∀ u ∈ Ioc U (2*U), ‖α u‖ ≤ 1) (hβ : ∀ v ∈ Ioc V (2*V), ‖β v‖ ≤ 1) :
    ‖signedWave Z U V H α β‖^2 ≤ 4*(U:ℝ)^2*H*V*((g:ℝ)+1) + 200*(U:ℝ)^2*V^2*((g:ℝ)+1)^5/P^48 := by
  have hP' : 1 ≤ P := by linarith
  have hp : 0 < P := by linarith
  have hvb : (2:ℝ)*V ≤ (2:ℝ)^g := calc
    _ ≤ P*P^2620 := mul_le_mul (by linarith) hV₁ (by positivity) hp.le
    _ = P^2621 := (pow_succ' P _).symm
    _ ≤ _ := (pow_le_pow_right₀ hP' (by decide : 2621 ≤ 5250)).trans hg
  have hvg : 2*V ≤ 2^g := by exact_mod_cast hvb
  have hh {i : ℕ} (hi : i ≤ 2^g) : harmonic i ≤ (g:ℝ)+1 := by
    refine le_trans ?_ (harmonic_dyadic g)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hi) (by intros; positivity)
  let C := 50*((g:ℝ)+1)^2*(U/P^48)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb (v : ℕ) (hv : v ∈ Ioc V (2*V)) (w : ℕ) (hw : w ∈ Ioc V (2*V)) :
      ‖pairKernel (Z/((v:ℝ)*w)) v w H U‖ ≤ C*(v.gcd w)+U*collisionCount v w H := by
    apply (shell_price hP hN₀ hN₁ hZ₀ hZ₁ hU₀ hU₁ hV₀ hV₁ hH hv hw hg hg').trans
    apply add_le_add_left _ _
    calc
      _ ≤ 50*(v.gcd w)*((g:ℝ)+1)*((g:ℝ)+1)*(U/P^48) := by
        gcongr <;> first | exact hh ((mem_Ioc.mp hv).2.trans hvg) | exact hh ((mem_Ioc.mp hw).2.trans hvg) | unfold harmonic; positivity
      _ = _ := by dsimp [C]; ring
  have hgcd := gcd_shell hvg
  have hd := diag_sum V H
  have hsum := sum_le_sum (fun v hv => sum_le_sum (hb v hv))
  simp only [sum_add_distrib,←mul_sum] at hsum
  have he := (wave_gram Z α β hα hβ).trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α:=ℝ) U))
  refine he.trans ?_
  calc
    _ ≤ (U:ℝ)*(C*(4*(V:ℝ)^2*((g:ℝ)+1)^3)+U*(4*H*V*((g:ℝ)+1))) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left hgcd hC) (mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left (hh hHg) (by positivity))) (Nat.cast_nonneg _))
    _ = _ := by dsimp [C]; ring

end
end Legendre.SquareShift
