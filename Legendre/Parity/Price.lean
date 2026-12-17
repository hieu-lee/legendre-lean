import Legendre.Parity.Transfer

/-!
Prime-divisor counts, summed in ℓ¹ over arbitrary complementary divisors,
inside **each** open square interval. The dyadic cap and divisor exponents
both use n, not n², as the reference scale.
-/

open Finset
namespace Legendre.PrimeTransfer

variable {n L B t k a r : ℕ}

/-- Count actual labels, not prime powers or upper-sieve majorants. -/
def hits (n q L B : ℕ) :=
  ∑ p ∈ Ioc L B with p.Prime, ((n^2+2*n)/(q*p) - n^2/(q*p))

noncomputable def mainTerm (n L B : ℕ) :=
  (2*(n:ℝ)) * ∑ p ∈ Ioc L B with p.Prime, (1:ℝ)/p

private theorem floor_val (a p : ℕ) :
    (↑(a/p) : ℝ) = (a:ℝ)/p - Int.fract ((a:ℝ)/p) := by
  rw [Int.self_sub_fract,Int.floor_div_natCast,Int.floor_natCast,
      ←Int.natCast_ediv, Int.cast_natCast]

theorem hits_identity (n q L B : ℕ) :
    mainTerm n L B / q - (hits n q L B : ℝ) =
      trace ((n:ℝ)^2) (n^2+2*(n:ℝ)) q L B := by
  unfold mainTerm hits trace
  rw [Nat.cast_sum,mul_sum, Finset.sum_div,←sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  have h : n^2/(q*p) ≤ (n^2+2*n)/(q*p) := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub h,floor_val,floor_val,err]
  push_cast
  ring

theorem square_scale {n : ℕ} (ht : 5000000 ≤ Nat.log 2 n) :
    Scale (Nat.log 2 n / 1000) (Nat.log 2 n) (n^2:ℝ) (n^2+2*(n:ℝ)) := by
  let t := Nat.log 2 n
  have hn : n ≠ 0 := by
    intro he
    simp [he] at ht
  change 5000000 ≤ t at ht
  have hlo : (2:ℝ)^t ≤ n := by exact_mod_cast Nat.pow_log_le_self _ hn
  have hhi : (n:ℝ)+1 ≤ 2^(t+1) := by
    exact_mod_cast (show n+1 ≤ 2^(t+1) from Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  refine ⟨by unfold t at *; omega, Nat.mul_div_le _ _,
    by unfold t at *; omega, ?_, ?_, ?_⟩
  · have hh := pow_le_pow_left₀ (by positivity) hlo 2
    rw [←pow_mul] at hh
    exact le_trans (pow_le_pow_right₀ (by norm_num) (by unfold t; omega)) hh
  · have hh := pow_le_pow_left₀ (by positivity) hhi 2
    rw [←pow_mul] at hh
    exact le_trans (show (n:ℝ)^2+2*n ≤ (n+1)^2 by nlinarith)
      (hh.trans (pow_le_pow_right₀ (by norm_num) (by unfold t; omega)))
  · refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le t _)).trans ?_
    linarith only [hlo,Nat.cast_nonneg (α:=ℝ) n]

/-- Uniform joint theorem. The factor e dividing the cofactor can be freely
chosen or given an arbitrary bounded weight thanks to the ℓ¹ estimate. -/
theorem square_joint (ht : 5000000 ≤ Nat.log 2 n)
    (h : Plan (Nat.log 2 n/1000) (Nat.log 2 n) a r)
    (hL : L ≤ B) (hB : B ≤ 2^a) :
    (∑ e ∈ Icc 1 (2^r), |(hits n e L B : ℝ) - mainTerm n L B / e|) ≤
      12*n/((Nat.log 2 n:ℝ)+1)^12 := by
  have hs := joint_band (square_scale ht) h hL hB
  have he (e : ℕ) : |(hits n e L B : ℝ) - mainTerm n L B / e| =
      |trace ((n:ℝ)^2) (n^2+2*(n:ℝ)) e L B| := by
    rw [abs_sub_comm,hits_identity]
  simp_rw [he]
  exact hs.trans_eq (by ring)

/-- Explicit simultaneous pair of exponents (1.120, 0.024) on the
thousandth-bit grid. -/
theorem square_joint_112 (ht : 5000000 ≤ Nat.log 2 n) (hL : L ≤ B)
    (hB : B ≤ 2^(1120*(Nat.log 2 n/1000))) :
    (∑ e ∈ Icc 1 (2^(24*(Nat.log 2 n/1000))), |(hits n e L B : ℝ) - mainTerm n L B / e|) ≤
      12*n/((Nat.log 2 n:ℝ)+1)^12 :=
  square_joint ht ⟨by omega,by omega,by omega⟩ hL hB

/-- At the far prime cap the unrestricted level is still a positive
power of n. -/
theorem square_joint_114 (ht : 5000000 ≤ Nat.log 2 n) (hL : L ≤ B)
    (hB : B ≤ 2^(1140*(Nat.log 2 n/1000))) :
    (∑ e ∈ Icc 1 (2^(Nat.log 2 n/1000)), |(hits n e L B : ℝ) - mainTerm n L B / e|) ≤
      12*n/((Nat.log 2 n:ℝ)+1)^12 :=
  square_joint ht ⟨by omega,by omega,by omega⟩ hL hB

/-- Joint level near the square root: the unrestricted cofactor exponent
is 0.160 on the same grid. -/
theorem square_joint_root (ht : 5000000 ≤ Nat.log 2 n) (hL : L ≤ B)
    (hB : B ≤ 2^(1003*(Nat.log 2 n/1000))) :
    (∑ e ∈ Icc 1 (2^(160*(Nat.log 2 n/1000))), |(hits n e L B : ℝ) - mainTerm n L B / e|) ≤
      12*n/((Nat.log 2 n:ℝ)+1)^12 :=
  square_joint ht ⟨by omega,by omega,by omega⟩ hL hB


end Legendre.PrimeTransfer
