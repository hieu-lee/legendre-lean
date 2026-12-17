import Legendre.PrimeWindows.FaceEnvelopes
import Legendre.PrimeWindows.SwitchRows

/-! A uniform lower bound for true primes plus a priced residual supported
only on genuine separated semiprimes in the original window. -/
namespace Legendre.Atlas.R126
open Finset LinearSieve Rough WeightedLabels PrimeTransfer.Graded
open scoped Classical
variable {k n a x : ℕ} (b : Band k n a x)
include b

theorem root_income :
    let M := (x:ℚ)*density (through (2^(1801*k)))
    let E := x/(Nat.log 2 n:ℚ)^5
    (129987/100000)*M - 2*12999/10000*E ≤ 12999/10000*((A a x k).card:ℚ) := by
  intro M E
  let G : Finset (Finset ℕ) := {∅}
  have T := cells126 b (by decide : 0≤9997) G (fun _ => 1)
    (by intro F hf; have e : F=∅ := mem_singleton.mp hf; subst F; simp [Cells.product])
    (by intro _ _; norm_num)
  have one := T.1
  dsimp only [G] at one
  simp only [sum_singleton,Cells.product,prod_empty,Nat.cast_one,div_one,mul_one,
    one_dvd,filter_true,one_mul] at one
  have H := mul_le_mul_of_nonneg_left one (by norm_num : (0:ℚ)≤12999/10000)
  have M0 : 0≤M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ hx => (mem_filter.mp hx).2)).le
  have R := mul_le_mul_of_nonneg_right root_receipt M0
  change (12999/10000)*(low 0*M-2*E) ≤ _ at H
  linarith only [H,R]

/-- At least 2.02% of the reference rough mass survives, as actual primes or
as the precisely priced two-prime products, with no error term. -/
theorem signed_positive :
    let M := (x:ℚ)*density (through (2^(1801*k)))
    (202/10000)*M ≤
      12999/10000*(((Ioc a (a+x)).filter Nat.Prime).card:ℚ) +
      ∑ p∈Switch.smalls k, Switch.price k p*((Switch.cofactors a x p).card:ℚ) := by
  intro M
  let E : ℚ := x/(Nat.log 2 n:ℚ)^5
  have rp := root_income b
  have s := full_invoice b
  have p := pair_income b
  have th := triple_bill b
  have C := b.prime_count
  dsimp only at C
  rw [b.prime_slice,b.switched_debt] at C
  have nlow := b.seg.low
  rw [add_zero] at nlow
  have eps := residue_loss x (by decide : 1000≤1801) (by decide) (by have := b.large; omega : 1000000≤k) nlow
  change E ≤ M/10000000 at eps
  have K : (1000000000:ℚ) ≤ k := by exact_mod_cast b.large
  have K₄ : (1000000000:ℚ)^4 ≤ (k:ℚ)^4 := pow_le_pow_left₀ (by norm_num) K _
  have kp : (0:ℚ)<k := by linarith only [K]
  have delta : 2090/(k:ℚ)^4 ≤ 1/1000000 := by
    rw [div_le_iff₀ (by positivity)]
    norm_num at K₄
    linarith only [K₄]
  have M0 : 0≤M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ hx => (mem_filter.mp hx).2)).le
  have bound := mul_le_mul_of_nonneg_right
    (show (26442/100000-1/1000000)/2 ≤ (26442/100000-2090/(k:ℚ)^4)/2 by linarith only [delta]) M0
  change (129987/100000)*M-2*12999/10000*E ≤ _ at rp
  change _ ≤ (139713/100000)*M+836*E at s
  change ((26442/100000-2090/(k:ℚ)^4)/2)*M-418*E ≤ _ at p
  have p' := (sub_le_sub_right bound (418*E)).trans p
  change _ ≤ (8720/100000/6)*M+(78/100)*82*E at th
  linarith only [rp,s,p',th,C,eps,M0]

theorem scale_down :
    let M := (x:ℚ)*density (through (2^(1801*k)))
    (43/10)*(x:ℚ) ≤ (Nat.log 2 n:ℚ)*M := by
  intro M
  let t := Nat.log 2 n
  let D := density (through (2^(1801*k)))
  have ht := b.high
  have hk := b.grid
  have hl := b.large
  have T : (10000:ℚ)*k ≤ t := by exact_mod_cast (show 10000*k≤t by dsimp [t]; omega)
  have E := Mertens.euler_lower (k:=1801*k) (by omega)
  push_cast at E
  change 1 ≤ (101/80:ℚ)*(1801*k)*D at E
  have pos : 0≤D := (density_pos (fun _ hx => (mem_filter.mp hx).2)).le
  have rk := mul_le_mul_of_nonneg_right T pos
  have R : (43/10:ℚ) ≤ t*D := by linarith only [E,rk]
  have res := mul_le_mul_of_nonneg_right R (Nat.cast_nonneg (α:=ℚ) x)
  change 43/10*x ≤ (t:ℚ)*(x*D)
  linarith only [res]

/-- Price paid by actual primes or their explicit competition in a prescribed
square window. In particular a prime-free window must pay this entire mass
with genuine split semiprimes, not arbitrary sifted labels. -/
theorem priced_window :
    (x:ℚ)/(12*(Nat.log 2 n:ℚ)) ≤
      12999/10000*(((Ioc a (a+x)).filter Nat.Prime).card:ℚ) +
      ∑ p∈Switch.smalls k, Switch.price k p*((Switch.cofactors a x p).card:ℚ) := by
  let M := (x:ℚ)*density (through (2^(1801*k)))
  have scale := scale_down b
  have H := signed_positive b
  change 43/10*x ≤ (Nat.log 2 n:ℚ)*M at scale
  change 202/10000*M ≤ _ at H
  refine le_trans ?_ H
  have ht : (0:ℚ)<Nat.log 2 n := by exact_mod_cast (show 0<Nat.log 2 n by have := b.high; omega)
  rw [div_le_iff₀ (by positivity)]
  have xpos := Nat.cast_nonneg (α:=ℚ) x
  linarith only [scale,xpos]

end Legendre.Atlas.R126
