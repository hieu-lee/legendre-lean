import Legendre.LinearProfile
import Legendre.LogRatio

/-!
# Allocating logarithmic room between channels

At active levels the sum of residual capacities pays for the next shell.
The clock eventually accelerates: this lets one channel alone finish the
sieve with the ordinary profile, whatever the split of the remaining room.
-/

open Finset
namespace Legendre.LinearSieve.Factor
open Legendre.Rough

private def clock (s : ℕ) :=
  if s ≤ 5120 then s else if s ≤ 7680 then 2*s-5120 else 4*s-20480

private theorem clock_ge (s : ℕ) : s ≤ clock s := by
  unfold clock
  split_ifs <;> omega

private theorem clock_drop {s : ℕ} (hs : 320 ≤ s) :
    320 + clock (s-320) ≤ clock s := by
  unfold clock
  split_ifs <;> omega

private theorem clock_tail (s : ℕ) : 2*s ≤ clock s + 5120 := by
  unfold clock
  split_ifs <;> omega

private theorem clock_step (s : ℕ) :
    clock (s+1) * min s 2560 ≤ clock s * (min s 2560 + 1) := by
  rcases le_or_gt s 2560 with h|h
  · rw [min_eq_left h]
    simp only [clock, ite_eq_left (show s ≤ 5120 by omega), ite_eq_left (show s+1 ≤ 5120 by omega)]
    exact le_of_eq (Nat.mul_comm _ _)
  rw [min_eq_right h.le]
  unfold clock
  split_ifs <;> omega

def cut (L s : ℕ) := L * min s 2560 / (min s 2560 + 1)

/-- The remaining level b pays the clock of the mask, 16 bits per unit of k,
and the logarithmic reserve of the profile that finishes the sieve. -/
def Room (k b L s : ℕ) : Prop := 16*k+1000000+32*Nat.log 2 L+L*clock s/320 ≤ b

/-- A mask of at most 10^4·k bits costs at most k bits of logarithmic reserve. -/
theorem room_log {k l : ℕ} (hk : 1000000000 ≤ k) (hl : l ≤ 10000) :
    1000000+32*Nat.log 2 (l*k) ≤ k := by
  have h1 := log_small (by omega : 1000000 ≤ k)
  have h2 : Nat.log 2 (l*k) ≤ Nat.log 2 k + 15 := by
    rcases Nat.eq_zero_or_pos (l*k) with h | h
    · simp [h]
    have hlt : l*k < 2^(Nat.log 2 k + 15) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
      calc l*k ≤ 2^14 * k := Nat.mul_le_mul_right k (by omega)
        _ < 2^14 * 2^(Nat.log 2 k + 1) := by gcongr
        _ = 2^(Nat.log 2 k + 15) := by rw [← pow_add]; ring_nf
    exact (Nat.log_lt_of_lt_pow h.ne' hlt).le
  omega

theorem Room.initial {k l s e : ℕ} (hk : 1000000000 ≤ k) (hl : l ≤ 10000) (hs : s ≤ 5120)
    (he : e ≤ 9997) (h : l*s+320*e ≤ 320*12480) :
    Room k ((9997*k-e*k)+2500*k) (l*k) s := by
  have hh := Nat.mul_le_mul_right k h
  have hu := Nat.mul_le_mul_right k he
  have hr := room_log hk hl
  rw [add_mul,mul_assoc 320 e] at hh
  unfold Room clock
  rw [ite_eq_left hs,mul_right_comm l k s]
  omega

theorem Room.trunk {k b L s : ℕ} (h : Room k b L s) :
    Room k b (cut L s) (s+1) := by
  have hh : cut L s * clock (s+1) ≤ L * clock s := by
    let m := min s 2560
    have hc : cut L s * (m+1) ≤ L*m := Nat.div_mul_le_self _ _
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < m+1)
    rw [mul_right_comm (cut L s)]
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [mul_assoc,mul_assoc,Nat.mul_comm m]
    exact Nat.mul_le_mul_left _ (clock_step _)
  have hcut : cut L s ≤ L :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm _ L]; exact Nat.mul_le_mul_left L (Nat.le_succ _))
  have hl := Nat.log_mono_right (b := 2) hcut
  unfold Room at h ⊢
  have := Nat.div_le_div_right (c := 320) hh
  omega

theorem Room.next {k b L s : ℕ} (h : Room k b L s) (hs : 320 ≤ s) :
    Room k (b-L) L (s-320) := by
  have hc := Nat.mul_le_mul_left L (clock_drop hs)
  rw [mul_add] at hc
  unfold Room at h ⊢
  omega

theorem Room.fits {k u v L s : ℕ} (h : Room k (u+v) L s) (hs : 640 ≤ s) :
    L ≤ max u v := by
  have hh := Nat.mul_le_mul_left L (hs.trans (clock_ge _))
  unfold Room at h
  omega

theorem Room.finish {k u v L s : ℕ} (h : Room k (u+v) L s)
    (he : L ≤ k ∨ s = 10240) (hs : s ≤ 10240) : sieveCost L s ≤ max u v := by
  unfold Room at h
  unfold sieveCost
  rw [add_mul]
  rcases he with he | rfl
  · have hh := Nat.mul_le_mul_left L (clock_tail s)
    rw [mul_add,←mul_assoc,mul_comm L 2,mul_assoc] at hh
    omega
  · rw [show clock 10240 = 20480 by decide] at h
    omega

private theorem gap {L s : ℕ} (hL : 1000000000 < L) (hs : 2 ≤ s) :
    40 ≤ cut L s ∧ cut L s + 360000 ≤ L ∧
      250 * (min s 2560 * L) + 350 * min s 2560 + 593 ≤
      250 * (min s 2560 * cut L s) + 245 * cut L s + 5 * L := by
  let m := min s 2560
  let j := cut L s
  have hl : j*(m+1) ≤ L*m := Nat.div_mul_le_self _ _
  have hu : L*m < (j+1)*(m+1) := Nat.lt_mul_div_succ _ (by omega : 0 < m+1) |>.trans_eq
    (Nat.mul_comm _ _)
  have hj : j ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < m+1)
    exact hl.trans (Nat.mul_le_mul_left _ (Nat.le_succ m))
  have hg : j+360000 ≤ L := by
    have hh := Nat.mul_le_mul_right (L-j) (show m+1 ≤ 2561 by unfold m; omega)
    rw [Nat.mul_sub, mul_comm (m+1) L,mul_comm (m+1) j,mul_add L] at hh
    omega
  have hmin : 40 ≤ j := by
    by_contra! h
    have hi := Nat.mul_le_mul (show j+1 ≤ 40 by omega) (show m+1 ≤ 2561 by unfold m;omega)
    have h₁ := Nat.mul_le_mul_left L (show 2 ≤ m by unfold m; omega)
    omega
  refine ⟨hmin,hg,?_⟩
  rw [add_mul,mul_add,one_mul,mul_one,mul_comm j m,mul_comm L m] at hu
  change 250 * (m * L) + 350 * m + 593 ≤ 250 * (m * j) + 245 * j + 5 * L
  have : m ≤ 2560 := min_le_right _ _
  omega

theorem cut_range {k L s : ℕ} (hk : 1000000000 ≤ k) (hL : k < L) (hs : 2 ≤ s) :
    40 ≤ cut L s ∧ cut L s < L := by
  obtain ⟨hh,ht,_⟩ := gap (by omega : 1000000000 < L) hs
  exact ⟨hh,by omega⟩

/-- All labels omitted from the mask are free: only primes actually in the shell count. -/
theorem mask_ratio {k L s : ℕ} (hk : 1000000000 ≤ k) (hL : k < L) (hs : 2 ≤ s)
    {S : Finset ℕ} (hp : primes S) (hS : ∀ p ∈ S, p ≤ 2^L) :
    let T := S.filter (· ≤ 2^cut L s)
    (allowance s - 50) * density T ≤ allowance s * density S := by
  intro T
  let R := S.filter (fun p => ¬p ≤ 2^cut L s)
  have hr : ∀ p ∈ R, p.Prime ∧ 2^cut L s < p ∧ p ≤ 2^L := fun p h =>
    ⟨hp p (mem_filter.mp h).1,not_le.mp (mem_filter.mp h).2,hS p (mem_filter.mp h).1⟩
  have hc := Level.shell_ratio (cut_range hk hL hs).2.le hr
  have he : (allowance s - 50) * ((L:ℚ)-1) ≤ allowance s * ((cut L s:ℚ)-12/5) := by
    have hi := (gap (by omega : 1000000000 < L) hs).2.2
    have hi' : 250 * ((min s 2560:ℕ) * (L:ℚ)) + 350 * (min s 2560:ℕ) + 593 ≤
        250 * ((min s 2560:ℕ) * (cut L s:ℚ)) + 245 * (cut L s:ℚ) + 5 * (L:ℚ) := by
      exact_mod_cast hi
    rw [allowance_eq]
    linarith only [hi']
  have ha : 0 ≤ allowance s := le_trans (by norm_num) (allowance_gt hs).le
  have hpos : (0:ℚ) < (L:ℚ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < L by omega))
  have hh : allowance s - 50 ≤ allowance s * density R := by
    apply le_of_mul_le_mul_right _ hpos
    exact he.trans ((mul_le_mul_of_nonneg_left hc ha).trans_eq (by ring))
  have ht : primes T := fun p h => hp p (mem_filter.mp h).1
  have hd : density T * density R = density S :=
    prod_filter_mul_prod_filter_not S (· ≤ 2^cut L s) _
  rw [←hd,mul_left_comm (allowance s)]
  exact (mul_le_mul_of_nonneg_right hh (density_pos ht).le).trans_eq (mul_comm _ _)

end Legendre.LinearSieve.Factor
