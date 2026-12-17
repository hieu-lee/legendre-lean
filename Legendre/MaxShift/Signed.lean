import Legendre.MaxShift.Gram
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

/-- For every Fourier cutoff below P² U V/N, the entire signed aperture
has norm ≤U V/J provided J² beats the five dyadic logarithms. -/
theorem prefix_uniform {P N Z J : ℝ} {U V H g : ℕ} (α β : ℕ → ℂ)
    (hP : 64 ≤ P) (hN₀ : P^10000 ≤ N) (hN₁ : N ≤ P^10130)
    (hZ₀ : N^2 ≤ Z) (hZ₁ : Z ≤ 32*N^2)
    (hU₀ : P^9800 ≤ (U:ℝ)) (hU₁ : (U:ℝ) ≤ P^9997)
    (hV₀ : P^2490 ≤ (V:ℝ)) (hV₁ : (V:ℝ) ≤ P^2620)
    (hH : (H:ℝ)*N ≤ P^2*U*V) (hJ : 0 < J)
    (hg : P^5250 ≤ (2:ℝ)^g) (hg' : 10000*((g:ℝ)+1) ≤ P^2) (hsave : 204*J^2*((g:ℝ)+1)^5 ≤ P)
    (hα : ∀ u ∈ Ioc U (2*U), ‖α u‖ ≤ 1) (hβ : ∀ v ∈ Ioc V (2*V), ‖β v‖ ≤ 1) :
    ‖signedWave Z U V H α β‖ ≤ (U:ℝ)*V/J := by
  have hP' : 1 ≤ P := by linarith
  have hp : 0 < P := by linarith
  have hN : 0 < N := (pow_pos hp _).trans_le hN₀
  have hsm : (H:ℝ)*P ≤ V := by
    apply le_of_mul_le_mul_right ?_ hN
    calc
      _ = ((H:ℝ)*N)*P := by ring
      _ ≤ (P^2*U*V)*P := mul_le_mul_of_nonneg_right hH hp.le
      _ ≤ (P^2*P^9997*V)*P := by gcongr
      _ = (V:ℝ)*P^10000 := by rw [show (10000:ℕ)=2+9997+1 by decide,pow_add,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hN₀ (by positivity)
  have he : (H:ℝ) ≤ V := by nlinarith only [hsm,mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (sub_nonneg.mpr hP')]
  have hHg : H ≤ 2^g := by exact_mod_cast he.trans (hV₁.trans ((pow_le_pow_right₀ hP' (by decide : 2620 ≤ 5250)).trans hg))
  have hb := prefix_square α β hP hN₀ hN₁ hZ₀ hZ₁ hU₀ hU₁ hV₀ hV₁ hH hHg hg hg' hα hβ
  let G := (g:ℝ)+1
  have hg1 : 1 ≤ G := by dsimp [G]; linarith only [Nat.cast_nonneg (α:=ℝ) g]
  have hGG : G ≤ G^5 := by simpa only [pow_one] using pow_le_pow_right₀ hg1 (by decide : 1 ≤ 5)
  have hd : 4*(U:ℝ)^2*H*V*G ≤ 4*(U:ℝ)^2*V^2*G^5/P := by
    apply (le_div_iff₀ hp).mpr
    calc
      _ = (4*(U:ℝ)^2*V)*((H:ℝ)*P)*G := by ring
      _ ≤ (4*(U:ℝ)^2*V)*V*G^5 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsm (by positivity)) hGG (by dsimp [G]; positivity) (by positivity)
      _ = _ := by ring
  have ht : 200*(U:ℝ)^2*V^2*G^5/P^48 ≤ 200*(U:ℝ)^2*V^2*G^5/P := by
    exact div_le_div_of_nonneg_left (by positivity) hp (by simpa only [pow_one] using pow_le_pow_right₀ hP' (by decide : 1 ≤ 48))
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  refine hb.trans ((add_le_add hd ht).trans ?_)
  calc
    _ = 204*((U:ℝ)*V)^2*G^5/P := by ring
    _ ≤ _ := by
      rw [div_pow,div_le_div_iff₀ hp (pow_pos hJ _)]
      have := mul_le_mul_of_nonneg_left hsave (show 0 ≤ ((U:ℝ)*V)^2 by positivity)
      change _*(_*G^5) ≤ _ at this
      linarith only [this]

end
end Legendre.SquareShift
