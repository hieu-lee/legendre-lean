import Legendre.Parity.Moment
import Legendre.Parity.Cuts
import Legendre.Parity.Split

/-!
Square-scale inequalities for simultaneous control over prime size
and the divisor level on its complementary factor. All logarithmic
reserves are explicit, with no unspecified exceptional range.
-/

open Finset
namespace Legendre.PrimeTransfer

structure Scale (k t : ℕ) (X Y : ℝ) : Prop where
  large : 5000 ≤ k
  lo : 1000*k ≤ t
  hi : t ≤ 1001*k
  left : 2^(2*t-1) ≤ X
  right : Y ≤ 2^(2*t+5)
  width : 2^(t-k/10) ≤ Y-X

structure Plan (k t a r : ℕ) : Prop where
  high : a ≤ 1140*k
  cost : r ≤ 160*k
  room : 7*a+6*r+12*k+16 ≤ 8*t

def edge (k a : ℕ) := max (380*k) ((a+1)/2)
noncomputable def err (X Y : ℝ) (q : ℕ) := Int.fract (Y/q) - Int.fract (X/q)

variable {k t r a i : ℕ} {X Y : ℝ}

theorem err_unit (X Y : ℝ) (q : ℕ) : |err X Y q| ≤ 1 := by
  rw [err,abs_le]
  constructor <;> linarith only [Int.fract_nonneg (X/q),Int.fract_lt_one (X/q),
    Int.fract_nonneg (Y/q),Int.fract_lt_one (Y/q)]

theorem Scale.length (s : Scale k t X Y) : 0 < Y-X :=
  lt_of_lt_of_le (by positivity) s.width

theorem Scale.size (s : Scale k t X Y) : 1 ≤ (t:ℝ) := by
  exact_mod_cast (show 1 ≤ t by have := s.lo; have := s.large; omega)

theorem edge_le (h : Plan k t a r) : edge k a ≤ 570*k := by
  have := h.high
  unfold edge
  omega

theorem edge_cover (k a : ℕ) : 2^a ≤ (2^(edge k a) : ℕ)^2 := by
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold edge; omega)

theorem edge_cut (k a : ℕ) : ((2:ℕ)^(190*k))^2 ≤ 2^(edge k a) := by
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold edge; omega)

theorem Plan.rectangle (h : Plan k t a r) (s : Scale k t X Y)
    (hi : i ∈ Ico (190*k) (edge k a)) :
    3*(r+(a-i))+4*i+6*k+2 ≤ 4*t ∧ r+(a-i)+k ≤ t ∧ i+1 < t := by
  have := h.high
  have := h.cost
  have := h.room
  have := s.large
  have := s.lo
  have := s.hi
  rw [mem_Ico,edge] at hi
  omega

private theorem floor_room {j : ℕ} (hj : 50 ≤ j) :
    200000*(j+1) ≤ 2^j := by
  induction j,hj using Nat.le_induction with
  | base => norm_num
  | succ j _ ih => rw [pow_succ]; omega

theorem Scale.reserve (s : Scale k t X Y) :
    4096*((t:ℝ)+1)^20 ≤ 2^((k-k/10)/3-1) := by
  have hk := s.large
  have ht := s.hi
  have he : t+1 ≤ 2^(k/100) :=
    le_trans (by omega) (floor_room (show 50 ≤ k/100 by omega))
  exact_mod_cast (show 4096*(t+1)^20 ≤ 2^((k-k/10)/3-1) by
    refine le_trans (Nat.mul_le_mul (by decide : 4096 ≤ 2^12) (Nat.pow_le_pow_left he 20)) ?_
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega))

theorem Scale.tiny (s : Scale k t X Y) :
    (2:ℝ)^(970*k) ≤ (Y-X)/((t:ℝ)+1)^20 := by
  have hk := s.large
  have ht := s.lo
  rw [le_div_iff₀ (by positivity)]
  have he : ((t:ℝ)+1)^20 ≤ 2^((k-k/10)/3-1) :=
    (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ 4096 by norm_num)).trans s.reserve
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_trans ?_ s.width)
  rw [←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Legendre.PrimeTransfer
