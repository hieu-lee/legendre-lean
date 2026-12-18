import Legendre.PrimeWindows.Upper126
import Legendre.Mertens

/-! Exact dyadic reciprocal masses and convolution coordinates for actual
prime pairs. -/
namespace Legendre.Atlas.R126
open Finset LinearSieve Rough WeightedLabels PrimeTransfer.Graded
variable {k n a x e l : ℕ}

private theorem exp_pad (s : ℕ) (hs : 29 ≤ s) :
    (9*(s+15)+16)*1000000 ≤ 2^s := by
  induction s,hs using Nat.le_induction with
  | base => decide
  | succ s hs ih => rw [pow_succ]; linarith

private theorem log_pad (hk : 1000000000 ≤ k) (h : e ≤ 9997) :
    (9*Nat.log 2 (e*k)+16)*1000000 ≤ k := by
  have pos : 0<k := by omega
  have h₀ := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^29≤k by omega)
  have size := Nat.lt_pow_succ_log_self (by decide : 1<2) k
  have ecap : e*k < 2^(Nat.log 2 k+15) := calc
    _ ≤ 2^14*k := Nat.mul_le_mul_right _ (by omega)
    _ < 2^14*2^(Nat.log 2 k+1) := Nat.mul_lt_mul_of_pos_left size (by positivity)
    _ = _ := by rw [←pow_add]; congr 1; omega
  have bot : Nat.log 2 (e*k) ≤ Nat.log 2 k+15 := by
    have H := Nat.log_mono_right (b:=2) ecap.le
    rwa [Nat.log_pow (by decide)] at H
  have H := (exp_pad _ h₀).trans (Nat.pow_log_le_self 2 pos.ne')
  linarith

theorem lower_shell (hk : 1000000000 ≤ k) (hl : 1 ≤ l) (le : l ≤ e) (cap : e ≤ 9997) :
    down l e ≤ ∑ p ∈ shell (l*k) (e*k), 1/(p:ℚ) := by
  have hmass := Mertens.log_mass_lower (Nat.mul_le_mul_right k le)
  have h : (9:ℚ)*(Nat.log 2 (e*k):ℚ)+16 ≤ (1/1000000)*(k:ℚ) := by
    have h' : (9*(Nat.log 2 (e*k):ℚ)+16)*1000000 ≤ k := by exact_mod_cast log_pad hk cap
    linarith only [h']
  let S := shell (l*k) (e*k)
  have xq : 0 < (e:ℚ) := by exact_mod_cast (show 0<e by omega)
  have kp : 0 < (k:ℚ) := by exact_mod_cast (show 0<k by omega)
  have expr (p : ℕ) (hp : p∈S) : (Nat.log 2 p:ℚ)/p ≤ ((e:ℚ)*k)*(1/(p:ℚ)) := by
    have P := (mem_filter.mp hp).2
    have lim := Nat.log_mono_right (b:=2) (mem_Ioc.mp (mem_filter.mp hp).1).2
    rw [Nat.log_pow (by decide)] at lim
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast lim) (Nat.cast_nonneg _)
  have sum := sum_le_sum expr
  rw [←mul_sum] at sum
  change (↑(e*k:ℕ):ℚ) - ↑(l*k:ℕ) - 9*Nat.log 2 (e*k) - 16 ≤
    ∑ p ∈ S, (Nat.log 2 p:ℚ)/p at hmass
  push_cast at hmass
  unfold down
  rw [div_le_iff₀ xq]
  apply (mul_le_mul_iff_left₀ kp).mp
  change _ ≤ ((∑ p∈S,1/(p:ℚ))*e)*(k:ℚ)
  linarith only [hmass,sum,h]

def atom (z w i : ℕ) (u : ℚ) : ℚ := u/(↑(z+i*w:ℕ):ℚ)

/-- Summing all ordered bin pairs of total exponent j equals the
one-dimensional rational mass used by the kernel's scalar certificate. -/
theorem convolve_two {z w : ℕ} (h : 0 < z) (j : ℕ) (u : ℚ) :
    (∑ i ∈ range (j+1), atom z w i u * atom z w (j-i) u) = two z w j u := by
  have zpos : 0 < (↑(2*z+j*w:ℕ):ℚ) := by exact_mod_cast (show 0<2*z+j*w by omega)
  have each (i : ℕ) (hi : i ∈ range (j+1)) :
      atom z w i u * atom z w (j-i) u =
        u/(↑(2*z+j*w:ℕ):ℚ) * (atom z w i u + atom z w (j-i) u) := by
    have ij : i ≤ j := by simpa using hi
    have a : 0 < (↑(z+i*w:ℕ):ℚ) := by exact_mod_cast (show 0<z+i*w by omega)
    have b : 0 < (↑(z+(j-i)*w:ℕ):ℚ) := by exact_mod_cast (show 0<z+(j-i)*w by omega)
    have den : (↑(2*z+j*w:ℕ):ℚ) = (↑(z+i*w:ℕ):ℚ)+(↑(z+(j-i)*w:ℕ):ℚ) := by
      exact_mod_cast (show 2*z+j*w=(z+i*w)+(z+(j-i)*w) by rw [Nat.sub_mul]; have := Nat.mul_le_mul_right w ij; omega)
    unfold atom
    field_simp
    linarith only [congrArg (u^2 * ·) den]
  rw [sum_congr rfl each,←mul_sum,sum_add_distrib]
  have flip := Finset.sum_range_reflect (fun i => atom z w i u) (j+1)
  simp only [Nat.add_sub_cancel] at flip
  rw [flip]
  change _ = 2*u/(↑(2*z+j*w:ℕ):ℚ)*(∑ i ∈ range (j+1),atom z w i u)
  ring

end Legendre.Atlas.R126
