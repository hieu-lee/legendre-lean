import Legendre.P2.Fourier.SmoothFourier
import Legendre.P2.Fourier.BoxPowers
import Legendre.P2.Fourier.FrequencySums
import Mathlib.Analysis.PSeries

/-! Summation of the integrated frequency price against the four power terms. -/

namespace Legendre.P2.Fourier

open MeasureTheory
noncomputable section

private theorem smoothPrice_eq (r : FourierBox) (k : ℕ) (l s : ℝ)
    (_hl : 0 ≤ l) (_hs : 0 < s) (hk : 0 < k) :
    let z := r.u₁*r.v₁/(Real.pi*s)
    let c := Real.pi*l/(r.u₀*r.v₀)
    smoothPrice r k l s =
      min (1/(k : ℝ)) (min c (z/(k : ℝ)^2))/Real.pi := by
  dsimp only
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hdiv (x : ℝ) : x/(Real.pi*k) = x/k/Real.pi := by
    rw [div_div, mul_comm (k : ℝ) Real.pi]
  have hlow : (Real.pi*k*l/(r.u₀*r.v₀))/(k : ℝ) = Real.pi*l/(r.u₀*r.v₀) := by
    rw [div_div, show Real.pi*k*l = (Real.pi*l)*k by ring, mul_div_mul_right _ _ hk'.ne']
  have hhigh : (r.u₁*r.v₁/(Real.pi*k*s))/(k : ℝ) =
      (r.u₁*r.v₁/(Real.pi*s))/(k : ℝ)^2 := by
    rw [div_div, div_div]
    congr 1
    ring
  unfold smoothPrice
  rw [hdiv, ← min_div_div_right hk'.le, ← min_div_div_right hk'.le, hlow, hhigh]

private theorem positive_rpow_nat_summable {v : ℝ} (hv : v < -1) :
    Summable (fun i : ℕ => (↑(i+1 : ℕ) : ℝ)^v) := by
  exact (summable_nat_add_iff (f := fun i : ℕ => (i : ℝ)^v) 1).2
    (Real.summable_nat_rpow.mpr hv)

private theorem smoothPrice_nonneg (r : FourierBox) (k : ℕ) (l s : ℝ)
    (hl : 0 ≤ l) (hs : 0 < s) : 0 ≤ smoothPrice r k l s := by
  unfold smoothPrice
  have hu := r.hu.trans_le r.u_order
  have hv := r.hv.trans_le r.v_order
  exact div_nonneg (le_min zero_le_one (le_min
    (div_nonneg (mul_nonneg (by positivity) hl) (mul_pos r.hu r.hv).le)
    (div_nonneg (mul_pos hu hv).le (mul_nonneg (by positivity) hs.le)))) (by positivity)

private theorem summable_smoothPrice_pow (r : FourierBox) (l s v : ℝ)
    (hl : 0 ≤ l) (hs : 0 < s) (hv : v < 1) :
    Summable (fun i : ℕ => (↑(i+1 : ℕ) : ℝ)^v*smoothPrice r (i+1) l s) := by
  let z := r.u₁*r.v₁/(Real.pi*s)
  apply ((positive_rpow_nat_summable (v := v-2) (by linarith)).mul_left (z/Real.pi)).of_nonneg_of_le
  · intro i
    exact mul_nonneg (by positivity) (smoothPrice_nonneg r _ _ _ hl hs)
  · intro i
    have hk : (0 : ℝ) < (↑(i+1 : ℕ) : ℝ) := by positivity
    rw [smoothPrice_eq r (i+1) l s hl hs (by omega)]
    let k : ℝ := ↑(i+1 : ℕ)
    let c := Real.pi*l/(r.u₀*r.v₀)
    have h : min (1/k) (min c (z/k^2)) ≤ z/k^2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc
      _ ≤ (↑(i+1 : ℕ) : ℝ)^v * ((z/(↑(i+1 : ℕ) : ℝ)^2)/Real.pi) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h Real.pi_pos.le) (by positivity)
      _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add hk, Real.rpow_neg hk.le, Real.rpow_ofNat]
        ring

/-- The four-term Fourier sum reduces to three scalar frequency sums. -/
theorem tsum_smooth_four_powers_le (r : FourierBox) (l s D C H P : ℝ)
    (hl : 0 ≤ l) (hs : 0 < s)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hJ : 1 ≤ (r.u₁*r.v₁/(r.u₀*r.v₀))*(l/s)) :
    let price (k : ℕ) := D+C+H*(k : ℝ)^(-1/2 : ℝ)+P*(k : ℝ)^(1/4 : ℝ)
    let z := r.u₁*r.v₁/(Real.pi*s)
    let J := (r.u₁*r.v₁/(r.u₀*r.v₀))*(l/s)
    Summable (fun i : ℕ => price (i+1)*smoothPrice r (i+1) l s) ∧
    (∑' i : ℕ, price (i+1)*smoothPrice r (i+1) l s) ≤
      (D+C)*((2+Real.log J)/Real.pi) + H*(3/Real.pi) + P*((16/(3*Real.pi))*z^(1/4 : ℝ)) := by
  dsimp only
  let z := r.u₁*r.v₁/(Real.pi*s)
  let J := (r.u₁*r.v₁/(r.u₀*r.v₀))*(l/s)
  have hu := r.hu.trans_le r.u_order
  have hv := r.hv.trans_le r.v_order
  have hz : 0 < z := by dsimp [z]; positivity
  have hc : J/z = Real.pi*l/(r.u₀*r.v₀) := by
    dsimp [J, z]
    rw [div_mul_div_comm, div_div_div_comm, mul_comm (r.u₁*r.v₁) l,
      mul_div_cancel_right₀ _ (mul_ne_zero hu.ne' hv.ne'), mul_div_mul_right _ _ hs.ne',
      div_div_eq_mul_div, mul_comm l Real.pi]
  let f (i : ℕ) := smoothPrice r (i+1) l s
  let k (i : ℕ) : ℝ := ↑(i+1 : ℕ)
  have hk (i : ℕ) : 0 < k i := by dsimp [k]; positivity
  have h₀ : Summable f := by
    simpa [f] using summable_smoothPrice_pow r l s 0 hl hs (by norm_num)
  have hₕ := summable_smoothPrice_pow r l s (-1/2) hl hs (by norm_num)
  have hₚ := summable_smoothPrice_pow r l s (1/4) hl hs (by norm_num)
  have he (i : ℕ) : f i = min (1/k i) (min (J/z) (z/(k i)^2))/Real.pi := by
    rw [hc]
    exact smoothPrice_eq r (i+1) l s hl hs (by omega)
  have hsum₀ : ∑' i : ℕ, f i ≤ (2+Real.log J)/Real.pi := by
    simp_rw [he]
    rw [tsum_div_const]
    exact div_le_div_of_nonneg_right (tsum_frequency_zero_le hJ hz) Real.pi_pos.le
  have hsumₕ : ∑' i : ℕ, (k i)^(-1/2 : ℝ)*f i ≤ 3/Real.pi := by
    have hs' := (positive_rpow_nat_summable (v := -3/2) (by norm_num)).div_const Real.pi
    calc
      _ ≤ ∑' i : ℕ, (k i)^(-3/2 : ℝ)/Real.pi := by
        apply hₕ.tsum_le_tsum _ hs'
        intro i
        rw [show smoothPrice r (i + 1) l s = f i from rfl, he]
        calc
          _ ≤ (k i)^(-1/2 : ℝ) * ((1/k i)/Real.pi) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_left _ _) Real.pi_pos.le)
              (by positivity)
          _ = _ := by
            rw [show (-3/2 : ℝ) = -1/2 + -1 by norm_num, Real.rpow_add (hk i), Real.rpow_neg_one]
            ring
      _ ≤ _ := by
        rw [tsum_div_const]
        exact div_le_div_of_nonneg_right tsum_frequency_negative_le Real.pi_pos.le
  have hsumₚ : ∑' i : ℕ, (k i)^(1/4 : ℝ)*f i ≤ (16/(3*Real.pi))*z^(1/4 : ℝ) := by
    let g (i : ℕ) := (min ((k i)^(-3/4 : ℝ)) (z*(k i)^(-7/4 : ℝ)))/Real.pi
    have hG : Summable g := by
      have hs' := ((positive_rpow_nat_summable (v := -7/4) (by norm_num)).mul_left z).div_const Real.pi
      apply hs'.of_nonneg_of_le
      · exact fun i => div_nonneg (le_min (by positivity) (by positivity)) Real.pi_pos.le
      · exact fun i => div_le_div_of_nonneg_right (min_le_right _ _) Real.pi_pos.le
    calc
      _ ≤ ∑' i : ℕ, g i := by
        apply hₚ.tsum_le_tsum _ hG
        intro i
        rw [show smoothPrice r (i + 1) l s = f i from rfl, he]
        dsimp [g]
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ Real.pi_pos.le
        rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
        apply le_min
        · refine (min_le_left _ _).trans_eq ?_
          rw [show (-3/4 : ℝ) = 1/4 + -1 by norm_num, Real.rpow_add (hk i), Real.rpow_neg_one]
          ring
        · refine ((min_le_right _ _).trans (min_le_right _ _)).trans_eq ?_
          rw [show (-7/4 : ℝ) = 1/4 + -2 by norm_num, Real.rpow_add (hk i),
            Real.rpow_neg (hk i).le, Real.rpow_ofNat]
          ring
      _ ≤ _ := by
        dsimp [g]
        rw [tsum_div_const]
        calc
          _ ≤ ((16/3)*z^(1/4 : ℝ))/Real.pi :=
            div_le_div_of_nonneg_right (tsum_frequency_quarter_le hz) Real.pi_pos.le
          _ = _ := by ring
  have hD₀ : 0 ≤ D+C := add_nonneg hD hC
  have sumEq (i : ℕ) :
      (D+C+H*(k i)^(-1/2 : ℝ)+P*(k i)^(1/4 : ℝ))*f i =
        (D+C)*f i + H*((k i)^(-1/2 : ℝ)*f i) + P*((k i)^(1/4 : ℝ)*f i) := by ring
  change Summable (fun i => (D+C+H*(k i)^(-1/2 : ℝ)+P*(k i)^(1/4 : ℝ))*f i) ∧
    (∑' i, (D+C+H*(k i)^(-1/2 : ℝ)+P*(k i)^(1/4 : ℝ))*f i) ≤ _
  simp_rw [sumEq]
  have hsumD := h₀.mul_left (D+C)
  have hsumH := hₕ.mul_left H
  have hsumP := hₚ.mul_left P
  refine ⟨(hsumD.add hsumH).add hsumP, ?_⟩
  rw [(hsumD.add hsumH).tsum_add hsumP, hsumD.tsum_add hsumH]
  simp only [tsum_mul_left]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsum₀ hD₀)
    (mul_le_mul_of_nonneg_left hsumₕ hH)) (mul_le_mul_of_nonneg_left hsumₚ hP)

/-- An integrated box price with its four power contributions still visible. -/
def integratedBoxPrice (M N stride X A B L η x y a₀ b₀ : ℝ) : ℝ :=
  let W := (2+Real.log (4*A/B))/Real.pi
  let Z := M*N/(Real.pi*B)
  2*a₀*b₀ * (
    W*Real.sqrt (x*η*y)*M*N^(1/2 : ℝ) +
    W*1.59*Real.sqrt x*y*M^(1/2 : ℝ)*N +
    (3/Real.pi)*Real.sqrt (2/(Real.pi*stride))*Real.sqrt (x*y*L) *
      M^(3/2 : ℝ)*N^(3/2 : ℝ)*X^(-1/2 : ℝ) +
    (16/(3*Real.pi))*Z^(1/4 : ℝ)*Real.sqrt 8*Real.sqrt x*y *
      M^(1/4 : ℝ)*N^(3/4 : ℝ)*(X+A+B)^(1/4 : ℝ))

/-- The signed average on one dyadic rectangle. The common modulus factor
can be put into `X`, `A`, and `B` before applying this theorem. -/
theorem averaged_box_le (r : FourierBox) {stride : ℕ} (hstride : 0 < stride)
    (a b : ℕ → ℂ) (X A B L η x y a₀ b₀ θ : ℝ)
    (hX : 0 < X) (hA : 0 ≤ A) (hB : 0 < B) (hJ : 1 ≤ 4*A/B)
    (hu : r.u₀ = r.u₁/2) (hv : r.v₀ = r.v₁/2)
    (_hL : 0 ≤ L) (_hη : 0 ≤ η) (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a₀) (hb : 0 ≤ b₀)
    (hFreq : FrequencyMajorant r.left r.right (fun u => ‖a u‖) (fun v => ‖b v‖) X (A+B)
      (powerBound r.u₁ r.v₁ stride X (X+(A+B)) L η x y a₀ b₀)) :
    ‖∫ t in (0:ℝ)..B, sawSum r.left r.right a b (X+t) θ -
        sawSum r.left r.right a b (X+A+t) θ‖ / B ≤
      integratedBoxPrice r.u₁ r.v₁ stride X A B L η x y a₀ b₀ := by
  let M := r.u₁
  let N := r.v₁
  let D := a₀*b₀*(Real.sqrt (x*η*y)*M*N^(1/2 : ℝ))
  let C := a₀*b₀*(1.59*Real.sqrt x*y*M^(1/2 : ℝ)*N)
  let H := a₀*b₀*(Real.sqrt (2/(Real.pi*stride))*Real.sqrt (x*y*L) *
    M^(3/2 : ℝ)*N^(3/2 : ℝ)*X^(-1/2 : ℝ))
  let P := a₀*b₀*(Real.sqrt 8*Real.sqrt x*y*M^(1/4 : ℝ)*N^(3/4 : ℝ)*(X+(A+B))^(1/4 : ℝ))
  have hM : 0 < M := r.hu.trans_le r.u_order
  have hN : 0 < N := r.hv.trans_le r.v_order
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hj : r.u₁*r.v₁/(r.u₀*r.v₀)*(A/B) = 4*A/B := by
    rw [hu, hv]
    have hratio : r.u₁*r.v₁/(r.u₁/2*(r.v₁/2)) = 4 := by
      rw [show r.u₁/2*(r.v₁/2) = r.u₁*r.v₁/4 by ring]
      exact (div_eq_iff (div_pos (mul_pos hM hN) (by norm_num)).ne').2 (by ring)
    rw [hratio, mul_div_assoc]
  have he (k : ℕ) : powerBound M N stride X (X+(A+B)) L η x y a₀ b₀ k =
      D+C+H*(k : ℝ)^(-1/2 : ℝ)+P*(k : ℝ)^(1/4 : ℝ) := by
    unfold powerBound
    rw [Real.mul_rpow (Nat.cast_nonneg _) hX.le,
      Real.mul_rpow (Nat.cast_nonneg _) (by positivity : 0 ≤ X+(A+B))]
    dsimp [D, C, H, P]
    ring
  obtain ⟨hS, hbound⟩ := tsum_smooth_four_powers_le r A B D C H P
    hA hB hD hC hH hP (hj.symm ▸ hJ)
  simp_rw [← he] at hS hbound
  have h := smoothFourier_bound r a b X A B θ
    (powerBound M N stride X (X+(A+B)) L η x y a₀ b₀) hB hA hFreq hS
  apply h.trans ((mul_le_mul_of_nonneg_left hbound (by norm_num)).trans_eq ?_)
  rw [hj]
  unfold integratedBoxPrice
  dsimp only [D,C,H,P,M,N]
  rw [add_assoc X A B]
  ring

end
end Legendre.P2.Fourier
