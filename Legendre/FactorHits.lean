import Legendre.Selberg

/-!
# Cofactor counts with an arbitrary prescribed divisor

Dividing a square-window label by p puts the quotient in an interval
of length at least 2^L. Its roughness permits a Selberg cutoff at
2^⌊L/2⌋. Rounding L down to an even integer costs at most one unit.
-/

open Finset
namespace Legendre.Two
open Rough

/-- Uniform for all subsets of the rough window and all positive divisors,
not only primes. The logarithmic length L may vary with the divisor. -/
theorem factor_hits {L p n : ℕ} (hL : 1000000 ≤ L) (hp : 0 < p)
    (hw : 2^L*p ≤ 2*n) (hz : 2^(L*7) ≤ n^4)
    {A : Finset ℕ} (hA : ∀ m ∈ A, m ∈ Ioo (n^2) ((n+1)^2) ∧ n^2 < m.minFac^7) :
    (L:ℚ) * (A.filter (p ∣ ·)).card ≤ 35/6 * ((n:ℚ)/p) := by
  let a := n^2/p
  let b := (n^2+2*n)/p
  let x := b-a
  let j := L/2
  have hj : 1000000 ≤ j*2 := by unfold j; omega
  have hz' : (2^j)^7 ≤ n^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [←pow_mul,←pow_mul,←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by unfold j;omega)).trans hz
  have hsmall : 1000*p ≤ n := by
    have hh := Nat.mul_le_mul_right p (show 2000 ≤ (2:ℕ)^L from
      le_trans (show 2000 ≤ (2:ℕ)^11 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    omega
  have hlow : a+2^L ≤ b := by
    rw [show b=(n^2+2*n)/p by rfl,Nat.le_div_iff_mul_le hp,add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hw
  have hx : 2^(j*2) ≤ x :=
    (Nat.pow_le_pow_right (by decide) (by unfold j;omega : j*2 ≤ L)).trans (by unfold x;omega)
  have hx' : a+x=b := Nat.add_sub_of_le ((Nat.le_add_right _ _).trans hlow)
  have hhigh : x*p ≤ 2*n+p := by
    have h₁ : b*p ≤ n^2+2*n := Nat.div_mul_le_self _ _
    have h₂ : n^2 < a*p+p := Nat.lt_div_mul_add hp
    rw [←hx',add_mul] at h₁; omega
  let S := through (2^j)
  have hsub : A.filter (p ∣ ·) ⊆ (sift S (n^2) (n^2+2*n)).filter (p ∣ ·) := by
    intro m hm
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    obtain ⟨hI,hrough⟩ := hA m hm
    obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hI
    rw [show (n+1)^2=n^2+2*n+1 by ring] at h₂
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,by omega⟩,?_⟩,hd⟩
    intro q hq hdiv
    have hq' := (Nat.minFac_le_of_dvd (mem_filter.mp hq).2.two_le hdiv).trans
      (mem_Ioc.mp (mem_filter.mp hq).1).2
    exact hrough.not_ge ((Nat.pow_le_pow_left hq' 7).trans hz')
  have hs : (A.filter (p ∣ ·)).card ≤ (sift S a (a+x)).card := by
    rw [hx']
    exact (card_le_card hsub).trans (quotient_card hp)
  have he := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs)
    (Nat.cast_nonneg (α:=ℚ) (j*2))).trans (Density.sifted_upper a hj hx
      (by rw [pow_mul]))
  have hp₀ : (0:ℚ) < p := by exact_mod_cast hp
  have h₁ : (x:ℚ)*p ≤ 2*n + (p:ℚ) := by exact_mod_cast hhigh
  have h₂ : 1000*(p:ℚ) ≤ n := by exact_mod_cast hsmall
  have h₃ : (1000:ℚ)*L ≤ 1001*((j*2:ℕ):ℚ) := by
    exact_mod_cast (show 1000*L ≤ 1001*(j*2) by unfold j;omega)
  rw [←mul_div_assoc,le_div_iff₀ hp₀]
  linarith only [mul_le_mul_of_nonneg_right he hp₀.le,h₁,h₂,Nat.cast_nonneg (α:=ℚ) n,
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ ((A.filter (p ∣ ·)).card:ℚ)*p by positivity)]

end Legendre.Two
