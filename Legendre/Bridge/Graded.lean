import Legendre.Bridge.Cost
import Legendre.P2Base
import Legendre.WeightedLabels

/-!
A piecewise price on *actual* prime divisors of rough squarefree labels.
The height of the prime determines a valid complementary level. No prime
mask sparsification or upper-bound substitution for primality is needed.
-/

open Finset
namespace Legendre.PrimeTransfer.Graded
open Rough LinearSieve WeightedLabels

variable {n a x k z l u w : ℕ}

def bill (z l u w : ℕ) : ℚ :=
  (179/100)*((z:ℚ)/(w-1/100))*(((u:ℚ)-l+1/100)/l)+1/1000000

private theorem scale_ratio (hk : 1000000000 ≤ k) (hw : 1 ≤ w) (hz : w ≤ z) :
    density (through (2^(w*k))) ≤ ((z:ℚ)/(w-1/100))*density (through (2^(z*k))) := by
  apply density_ratio (show 40 ≤ w*k by have := Nat.le_mul_of_pos_left k hw; omega)
    (Nat.mul_le_mul_right _ hz)
  have hw' : (1:ℚ) ≤ w := by exact_mod_cast hw
  have hk' : (1000000000:ℚ) ≤ k := by exact_mod_cast hk
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < (w:ℚ)-1/100)]
  push_cast
  linarith only [hw',mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α:=ℚ) z),
    Nat.cast_nonneg (α:=ℚ) z]

private theorem envelope (hk : 1000000000 ≤ k) (hl : 1 ≤ l) (hu : l ≤ u) :
    (∑ p ∈ shell (l*k) (u*k), 1/(p:ℚ)) ≤ ((u:ℚ)-l+1/100)/l := by
  have h₀ : 0 < l*k := Nat.mul_pos hl (by omega)
  have h₁ := Nat.mul_le_mul_right k hu
  have hs := FactorShell.reciprocal h₀ h₁ (P:=shell (l*k) (u*k)) (fun p hp =>
    ⟨(mem_filter.mp hp).2,mem_Ioc.mp (mem_filter.mp hp).1⟩)
  have hk' : (1000000000:ℚ) ≤ k := by exact_mod_cast hk
  have hl' : 0 < (l:ℚ) := by exact_mod_cast hl
  have hh : ((u*k-l*k+2:ℕ):ℚ) ≤ ((u:ℚ)-l+1/100)*k := by
    push_cast [Nat.cast_sub h₁]
    linarith only [hk']
  refine hs.trans ((div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)).trans_eq ?_)
  push_cast
  field_simp

/-- Graded aggregate incidence bound. All grid parameters are measured
in units k = ⌊⌊log₂ n⌋/10⁴⌋. -/
theorem incidence (ht : 11000000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x*2^(Nat.log 2 n/1000/10))
    (hk : k = Nat.log 2 n/10000) (hl : 1 ≤ l) (hu : l ≤ u) (hcap : u ≤ 11400)
    (hw : 1 ≤ w) (hz : w ≤ z) (hz' : z ≤ 10000)
    (hr : 2*w+1 ≤ 1600) (hroom : 7*u+6*(2*w+1) ≤ 79879) :
    let A := clipped a x (2^(z*k))
    let M := (x:ℚ)*density (through (2^(z*k)))
    (∑ q ∈ shell (l*k) (u*k), ((A.filter (q ∣ ·)).card:ℚ)) ≤ bill z l u w * M := by
  intro A M
  have hk' : 1000000000 ≤ k := by omega
  have hw' : 40 ≤ w*k := by have := Nat.le_mul_of_pos_left k hw; omega
  have hz₀ : 1000000 ≤ z*k := by have := Nat.le_mul_of_pos_left k (hw.trans hz); omega
  have hz₁ : z*k ≤ Nat.log 2 n := by have := Nat.mul_le_mul_right k hz'; omega
  have hc : Plan (Nat.log 2 n/1000) (Nat.log 2 n) (u*k) ((2*w+1)*k) := by
    constructor
    · have h := Nat.mul_le_mul_right k hcap
      omega
    · have h := Nat.mul_le_mul_right k hr
      omega
    · have h := Nat.mul_le_mul_right k hroom
      rw [add_mul,mul_assoc 7,mul_assoc 6] at h
      omega
  have hd : sieveCost (w*k) 640 ≤ (2*w+1)*k := by
    have := sieveCost_le (k := k) (L := w*k) (s := 640) (by omega)
      (Nat.mul_le_mul_right k (by omega : w ≤ 2^22)) (by norm_num)
    rw [add_mul,mul_assoc 2,one_mul]
    omega
  have he := incidence_price (by omega : 5000000 ≤ Nat.log 2 n) ha hb hx hc
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right k hu)) le_rfl
    hw' (Nat.mul_le_mul_right _ hz) (by decide : 2 ≤ 640) hd
  refine le_trans (b:=∑ q ∈ shell (l*k) (u*k),
    (((sift (through (2^(z*k))) a (a+x)).filter (q ∣ ·)).card:ℚ)) ?_ (he.trans ?_)
  · refine sum_le_sum fun q _ => Nat.cast_le.mpr (card_le_card ?_)
    intro m hm
    obtain ⟨hm,hq⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1,hq⟩
  have hF : 1+fine_fee false 640 ≤ 179/100 := by decide +kernel
  have hD := scale_ratio hk' hw hz
  have hX := mul_le_mul_of_nonneg_left (envelope hk' hl hu) (Nat.cast_nonneg (α:=ℚ) x)
  have hE := internal_cost x (by omega : 5000000 ≤ Nat.log 2 n) hz₀ hz₁
  have h₀ : (0:ℚ) ≤ (x:ℚ)*(∑ p ∈ shell (l*k) (u*k), 1/(p:ℚ)) :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by positivity)
  have h₁ := density_pos (S := through (2^(w*k))) (fun _ h => (mem_filter.mp h).2)
  have hmain := mul_le_mul hF (mul_le_mul hX hD h₁.le (h₀.trans hX))
    (mul_nonneg h₀ h₁.le) (by norm_num)
  refine (add_le_add hmain hE).trans_eq ?_
  unfold bill M
  ring


end Legendre.PrimeTransfer.Graded
