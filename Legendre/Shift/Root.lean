import Legendre.Shift.Fractions
import Legendre.Dyadic
open Finset
open scoped ComplexConjugate
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

private lemma harmonic_range (H : ℕ) :
    ∑ r ∈ range H, (1:ℝ)/r ≤ harmonic H := by
  calc
    _ ≤ ∑ r ∈ range (H+1), (1:ℝ)/r := by
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ H)) (by intros; positivity)
    _ = _ := by
      rw [← sum_erase_add _ _ (mem_range.mpr (show 0 < H+1 by omega))]
      simp only [Nat.cast_zero,div_zero,add_zero]
      rw [show (range (H+1)).erase 0 = Icc 1 H by ext; simp only [mem_erase,mem_range,mem_Icc]; omega]
      rfl

/-- Two differencings for a square-root phase with a small reciprocal-root
correction; the linear twist θ is arbitrary. No smooth cutoff is needed. -/
theorem root_vdc {L b d θ : ℝ} {a z H K : ℕ}
    (hL : 0 < L) (hb : 0 < b) (hd : 0 ≤ d) (hbalance : 100*d ≤ b*L)
    (ha : L ≤ a) (hz : (z:ℝ)+2 ≤ 40*L)
    (hH : 0 < H) (hK : 0 < K) (hHa : H ≤ a) (hKa : K ≤ a)
    (hscale : b*L^(-(5/2):ℝ)*H*K ≤ 1/2) :
    (H:ℝ)^2 * K * ‖∑ n ∈ Ioc a z, e (b*Real.sqrt n+d/Real.sqrt n-θ*n)‖^4 ≤
      2*z^4*K + 8*z^4*H^2 +
      16000000*z^3*H*harmonic H*harmonic K/(b*L^(-(5/2):ℝ)) := by
  let hi := b*L^(-(5/2):ℝ)
  let lo := hi/500000
  have hh : 0 < hi := by dsimp [hi]; positivity
  have hl : 0 < lo := by dsimp [lo]; positivity
  let B (r s : ℕ) : ℝ := 2/(lo*r*s)
  let f (i : ℕ) := rootKernel b d θ 0 i
  have hx (x : ℝ) (hx : x ∈ Set.Icc (a:ℝ) ((z:ℝ)+2)) :=
    rootKernel_bounds (θ:=θ) hL hb hd hbalance (ha.trans hx.1) (hx.2.trans hz)
  have he := double_shift f (b:=z) hH hK hHa hKa B
    (by intro r s; dsimp [B]; positivity) (by
      intro r hr hr' s hs hs'
      apply third_mixed (rootKernel b d θ) (rootKernel_deriv b d θ) hr hs hl (Λ:=hi)
      · exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr'.le) hh.le)
            (Nat.cast_le.mpr hs'.le) (by positivity) (by positivity)) hscale
      · intro x hxi; exact ⟨(hx x hxi).1,(hx x hxi).2.1⟩
      · intro x hxi; exact (hx x hxi).2.2)
  have heq : ∑ n ∈ Ioc a z, e (f n) =
      conj (∑ n ∈ Ioc a z, e (b*Real.sqrt n+d/Real.sqrt n-θ*n)) := by
    rw [map_sum]
    apply sum_congr rfl
    intro n hn
    rw [← e_neg,show f n = _ from rootKernel_zero b d θ
      (show (0:ℝ) < n by exact_mod_cast (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1))]
    congr 1; ring
  rw [heq,Complex.norm_conj] at he
  have hB : ∑ r ∈ range H, ∑ s ∈ range K, B r s ≤ (2/lo)*harmonic H*harmonic K := by
    calc
      _ = 2/lo * (∑ r ∈ range H, (1:ℝ)/r) * ∑ s ∈ range K, (1:ℝ)/s := by
        simp only [mul_sum,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro s hs
        apply sum_congr rfl
        intro r hr
        dsimp [B]
        ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (harmonic_range H) (by positivity))
        (harmonic_range K) (by positivity) (by unfold harmonic; positivity)
  refine he.trans (add_le_add_right (le_trans (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 16*(z:ℝ)^3*H)) ?_) _)
  dsimp [lo,hi]
  apply le_of_eq
  ring

end
end Legendre.SquareShift
