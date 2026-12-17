import Legendre.Staircase
import Legendre.HyperbolaCount

/-!
# A staircase bound for rough pairs in a square window

There are 1023 cells at logarithmic step r. Their total mass is at
least 1023·1024/2 times the square of a single-step mass. The joint
divisor remainder pays only for the largest product cutoff. The smaller
coordinate can range all the way down to the square root of n.
-/

open Finset
namespace Legendre.PairSieve
open Rough

private theorem stair_residual {r t : ℕ} (hr : 1024 ≤ r) (ht : t ≤ 4102*r) :
    5*4*1023^2*1200*(2047*r+1)*((1023*r+1)^15+1)*t^2 ≤ 2^r := by
  let j := r/32
  have hh : r ≤ 2^j := by
    refine le_trans ?_ (power_floor (show 16 ≤ j by unfold j; omega))
    unfold j; omega
  have h₁ : 2047*r+1 ≤ 2^(11+j) := by
    rw [pow_add]
    norm_num
    omega
  have h₂ : (1023*r+1)^15+1 ≤ 2^((10+j)*15+1) := by
    have hu : 1023*r+1 ≤ 2^(10+j) := by
      rw [pow_add]
      norm_num
      omega
    conv_rhs => rw [pow_succ,pow_mul]
    have := Nat.pow_le_pow_left hu 15
    have := Nat.one_le_pow 15 (2^(10+j)) (by positivity)
    omega
  have h₃ : t^2 ≤ 2^((13+j)*2) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    rw [pow_add]
    norm_num
    omega
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (by decide : 5*4*1023^2*1200 ≤ 2^35) h₁) h₂) h₃) ?_
  rw [←pow_add,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)

private theorem stair_main {r t : ℕ} (hr : 1024 ≤ r) (ht : t ≤ 4102*r) (n : ℕ) :
    (t:ℚ)^2*((target n:ℚ) / (1023*(1023+1)/2*(693*r/1000:ℚ)^2)) ≤ 464/5*n := by
  have hr' : (0:ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  have hc : (t:ℚ)^2 ≤ (4102*(r:ℚ))^2 := by exact_mod_cast Nat.pow_le_pow_left ht 2
  have hM : (0:ℚ) < 1023*(1023+1)/2*(693*r/1000:ℚ)^2 :=
    mul_pos (by norm_num) (pow_pos (div_pos (mul_pos (by norm_num) hr') (by norm_num)) _)
  rw [←mul_div_assoc,div_le_iff₀ hM]
  linarith only [mul_le_mul_of_nonneg_left (target_upper n) (sq_nonneg (t:ℚ)),
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) n),
    mul_nonneg (sq_nonneg (r:ℚ)) (Nat.cast_nonneg (α:=ℚ) n)]

private theorem stair_tail {r t : ℕ} (hr : 1024 ≤ r) (ht : t ≤ 4102*r) (n : ℕ) :
    let V := (1200:ℚ)*(2047*r+1)
    (t:ℚ)^2*(4*1023^2 * (V*n/2^r*((1023*r+1:ℚ)^15+1))) ≤ n/5 := by
  have he : (5:ℚ)*4*1023^2*1200*(2047*r+1)*((1023*r+1)^15+1)*t^2 ≤ 2^r := by
    exact_mod_cast stair_residual hr ht
  dsimp only
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<5),div_mul_eq_mul_div,←mul_div_assoc,
    ←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) n))

/-- The two-coordinate bound for a full dyadic box, independently of
any restriction on the number of factors of its labels. -/
theorem staircase_box {r t n U : ℕ} (hr : 1024 ≤ r) (ht : t ≤ 4102*r)
    (hn : 2^(4100*r) ≤ n) (hu : 2^(2047*r) ≤ U) (hu' : U ≤ n)
    {R : Finset (Σ _ : ℕ, ℕ)} (hs : R ⊆ strip n U)
    (hR : ∀ z ∈ R, ∀ p ∈ through (2^(1023*r)), ¬p ∣ z.1 ∧ ¬p ∣ z.2) :
    t^2 * R.card ≤ 93*n := by
  let V := (1200:ℚ)*(2047*r+1)
  have hn' : 2^(2*(2049*r)+2*r) ≤ n := by rwa [show 2*(2049*r)+2*r=4100*r by omega]
  have hmod (d : ℕ) (hd : d ≤ 2^(2*1023*r)) : 2^r*d ≤ 2^(2047*r) := by
    refine (Nat.mul_le_mul_left _ hd).trans_eq ?_
    rw [←pow_add,show r+2*1023*r=2047*r by omega]
  have hc := staircase (k:=1023) (r:=r) (by decide) (by omega) _ _ _ _
    (X:=target n) (A:=V*n/2^r) (B:=V*n/2^(2049*r))
    (Nat.cast_nonneg _) (by unfold V; positivity) (by unfold V; positivity) hs hR
    (fun d c hd hc hd' hc' => by
      have hh := box_error (by omega) hn' hu' hd hc ((hmod _ hd').trans hu)
        (by rw [Nat.mul_comm]; exact hmod c hc' : c*2^r ≤ 2^(2047*r)) (by omega)
      push_cast at hh
      exact hh)
  have hpow : V*n/2^(2049*r)*(2:ℚ)^(2*(1023+1)*r) = V*n/2^r := by
    rw [show 2049*r = r+2*(1023+1)*r by omega,pow_add]
    field_simp
  rw [hpow] at hc
  push_cast at hc
  rw [show ∀ x y : ℚ, x*y+x=x*(y+1) by intros; ring] at hc
  have hout : (t:ℚ)^2*R.card ≤ 93*n := by
    have htail := stair_tail hr ht n
    dsimp only [V] at hc htail
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (t:ℚ)),stair_main hr ht n,htail]
  exact_mod_cast hout

end Legendre.PairSieve
