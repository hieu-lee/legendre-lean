import Legendre.Shift.Corput
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

def diffNat (h : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ := f i - f (i+h)

/-- The two-step differencing form. Budgets may depend on both shifts;
the input only needs the original intersection of all four translates. -/
theorem double_shift (f : ℕ → ℝ) {a b H K : ℕ}
    (hH : 0 < H) (hK : 0 < K) (hHa : H ≤ a) (hKa : K ≤ a)
    (B : ℕ → ℕ → ℝ) (hB : ∀ r s, 0 ≤ B r s)
    (hoff : ∀ r, 0 < r → r < H → ∀ s, 0 < s → s < K →
      ‖∑ n ∈ Ioc a (b-r-s), e (diffNat s (diffNat r f) n)‖ ≤ B r s) :
    (H:ℝ)^2 * K * ‖∑ n ∈ Ioc a b, e (f n)‖^4 ≤
      2 * b^4 * K + 8 * b^4 * H^2 +
        16 * b^3 * H * ∑ r ∈ range H, ∑ s ∈ range K, B r s := by
  let C (r : ℕ) : ℝ :=
    if r = 0 then 0 else ‖∑ n ∈ Ioc a (b-r), e (diffNat r f n)‖
  have hc (r : ℕ) : 0 ≤ C r := by unfold C; split <;> positivity
  have hr (r : ℕ) (hr : r ∈ range H) :
      (K:ℝ)*(C r)^2 ≤ b * ((b:ℝ) + 2 * ∑ s ∈ range K, B r s) := by
    have hhB : 0 ≤ ∑ s ∈ range K, B r s := sum_nonneg fun s _ => hB r s
    by_cases hz : r = 0
    · unfold C
      rw [ite_eq_left hz,zero_pow (by decide : 2 ≠ 0),mul_zero]
      positivity
    · have h := mean_shift (diffNat r f) (b:=b-r) hK hKa (B r) (hB r)
          (fun s hs hs' => hoff _ (Nat.pos_of_ne_zero hz) (mem_range.mp hr) _ hs hs')
      dsimp [C]; rw [ite_eq_right hz]
      refine h.trans (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) ?_
          (by positivity) (Nat.cast_nonneg _))
      gcongr
      omega
  have he := sum_le_sum hr
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,card_range] at he
  let T := ∑ r ∈ range H, C r
  let D := ∑ r ∈ range H, ∑ s ∈ range K, B r s
  have cs : T^2 ≤ (H:ℝ) * ∑ r ∈ range H, C r ^ 2 := by
    simpa [T] using sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1:ℝ)) C
  have sc : (K:ℝ)*T^2 ≤ (H:ℝ)*b*((H:ℝ)*b + 2*D) := by
    calc
      _ ≤ K*(H * ∑ r ∈ range H, C r ^ 2) := mul_le_mul_of_nonneg_left cs (Nat.cast_nonneg _)
      _ = H * (K * ∑ r ∈ range H, C r ^ 2) := by ring
      _ ≤ H * (b * (H * b + 2*D)) := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
      _ = _ := by ring
  have hs := mean_shift f (b:=b) hH hHa C hc
    (fun r hr _ => by simp [C,Nat.ne_of_gt hr,diffNat])
  have hs' : (H:ℝ)*‖∑ n ∈ Ioc a b, e (f n)‖^2 ≤ b*(b+2*T) :=
    hs.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (Nat.cast_le.mpr (Nat.sub_le _ _)) _) (Nat.cast_nonneg _))
  have hs2 := pow_le_pow_left₀ (by positivity) hs' 2
  calc
    _ = K * ((H:ℝ) * ‖∑ n ∈ Ioc a b, e (f n)‖^2)^2 := by ring
    _ ≤ K * (b * ((b:ℝ)+2*T))^2 := mul_le_mul_of_nonneg_left hs2 (Nat.cast_nonneg _)
    _ ≤ 2*b^4*K + 8*b^2*((K:ℝ)*T^2) := by
      nlinarith only [mul_nonneg (show (0:ℝ) ≤ K * b^2 by positivity) (sq_nonneg ((b:ℝ)-2*T))]
    _ ≤ 2*b^4*K + 8*b^2*(H*b*(H*b+2*D)) := by gcongr
    _ = _ := by dsimp [D]; ring

end
end Legendre.SquareShift
