import Legendre.Sharp
import Legendre.PrecisionSieve
import Legendre.DensitySlope
import Legendre.Research

/-!
# Uniform costs on the Richert slices

The scale is k.  The common base sieve removes primes through 2^(10k).
The root and all fourteen cofactor slices are paid for using the same
precision reserve. Large slice primes leave shorter quotients, so their
child masks stop earlier. The cost of this truncation is paid using the
inverse-level comparison of sieve densities.
-/

open Finset
namespace Legendre.PrecisionSieve
open Legendre.Rough

private theorem quotient_card {a x z p : ℕ} (hp : 0 < p) :
    ((sift (through z) a (a+x)).filter (p ∣ ·)).card ≤
      (sift (through z) (a/p) ((a+x)/p)).card := by
  refine card_le_card_of_injOn (fun m => m / p) ?_ ?_
  · intro m hm
    rw [mem_coe] at hm
    obtain ⟨hl,hd⟩ := mem_filter.mp hm
    obtain ⟨hb,hq⟩ := mem_filter.mp hl
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hb
    have e := Nat.div_mul_cancel hd
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by rwa [e]),
      (Nat.le_div_iff_mul_le hp).mpr (by rwa [e])⟩, ?_⟩
    intro q hq' hd'
    exact hq q hq' (e ▸ dvd_mul_of_dvd_left hd' p)
  · intro m hm m' hm' heq
    rw [mem_coe] at hm hm'
    change m / p = m' / p at heq
    exact (Nat.div_mul_cancel (mem_filter.mp hm).2).symm.trans
      ((congrArg (· * p) heq).trans (Nat.div_mul_cancel (mem_filter.mp hm').2))

private def depth (k j : ℕ) := if j ≤ 9 then 10*k*(j+1)/11 else 10*k
private def steps (j : ℕ) := if j ≤ 9 then 52 else 10*j-48

/-- Uniform charge on the jth band, including the loss from truncation. -/
def sliceRate (j : ℕ) : ℚ :=
  if j ≤ 9 then (247:ℚ)/(20*(j+1)) else 1+(14/15:ℚ)^(10*j-68)

private theorem depth_bounds {k j : ℕ} (hk : 1000000000 ≤ k) :
    500000000 ≤ depth k j ∧ depth k j ≤ 10*k ∧ 10*k ≤ 12 * depth k j ∧ 20 ≤ steps j := by
  unfold depth steps
  by_cases hj : j ≤ 9
  · rw [if_pos hj,if_pos hj]
    have hlo := Nat.mul_le_mul_left (10*k) (show 1 ≤ j+1 by omega)
    have hhi := Nat.mul_le_mul_left (10*k) (show j+1 ≤ 10 by omega)
    omega
  · rw [if_neg hj,if_neg hj]
    omega

private theorem schedule {k j : ℕ} (hj : j ≤ 13) :
    depth k j * (58 + steps j) / 20 + (80-5*j)*k ≤ 85*k := by
  have he : (80-5*j)*k + 5*j*k = 80*k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  unfold depth steps
  by_cases ht : j ≤ 9
  · rw [if_pos ht, if_pos ht]
    rw [show 10*k*(j+1) = 2*(5*j*k)+10*k by ring]
    omega
  · rw [if_neg ht, if_neg ht, show 58+(10*j-48) = 10*(j+1) by omega]
    rw [show 10*k*(10*(j+1)) = 20*(5*j*k+5*k) by ring]
    omega

private theorem charge {k : ℕ} (hk : 1000000000 ≤ k) (j : ℕ) :
    (1+(14/15:ℚ)^(steps j - 20)) * euler (depth k j) ≤ sliceRate j * euler (10*k) := by
  by_cases hj : j ≤ 9
  · obtain ⟨hl,hu,hr,_⟩ := depth_bounds (j := j) hk
    have hc := euler_ratio hl hu hr
    let l := depth k j
    have happrox : 10*k*(j+1) ≤ 11*l+10 := by
      unfold l depth
      rw [if_pos hj]
      omega
    have hcost : 20*111*200*(10*k)*(j+1) ≤ 247*100*199*l := by
      have hh : 500000000 ≤ l := hl
      rw [Nat.mul_assoc (20*111*200) (10*k) (j+1)]
      omega
    have hcost' : (20:ℚ)*111*200*(10*k)*(j+1) ≤ 247*100*199*l := by exact_mod_cast hcost
    have hh : 1 + (14/15:ℚ)^(steps j - 20) ≤ 111/100 := by
      rw [steps, if_pos hj]
      norm_num
    refine (mul_le_mul_of_nonneg_right hh (euler_pos _).le).trans ?_
    rw [sliceRate,if_pos hj,div_mul_eq_mul_div (247:ℚ), le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < 10*k by exact_mod_cast (show 0 < 10*k by omega))
    dsimp only [l] at hcost'
    push_cast at hc
    linarith only [mul_le_mul_of_nonneg_right hcost' (euler_pos (depth k j)).le, hc]
  · rw [steps,depth,sliceRate,if_neg hj,if_neg hj,if_neg hj,
      show 10*j-48-20 = 10*j-68 by omega]

private theorem absolute_error {s : ℕ} (hs : 20 ≤ s) {u v : ℚ}
    (h : (15/14 : ℚ)^s * |u-v| ≤ (15/14 : ℚ)^20 * v) :
    |u-v| ≤ (14/15 : ℚ)^(s-20) * v := by
  have he : (15/14 : ℚ)^s = (15/14 : ℚ)^20 * (15/14 : ℚ)^(s-20) := by
    rw [← pow_add, Nat.add_sub_of_le hs]
  rw [he,mul_assoc] at h
  have hh := le_of_mul_le_mul_left h (by positivity)
  rw [show (14/15:ℚ) = (15/14:ℚ)⁻¹ by norm_num,inv_pow,inv_mul_eq_div,
    le_div_iff₀ (by positivity),mul_comm]
  exact hh

/-- Simultaneous estimates on arbitrary translates. For j ≤ 9 use a
shallower prime cutoff at constant precision 52. On the other slices keep
the full mask and spend all remaining width on a more accurate estimate. -/
theorem adaptive_slice_cost : ∃ H : ℕ, ∀ k a x : ℕ, 1000000000 ≤ k →
    2^(H + 85*k) ≤ x →
    let S := through (2^(10*k))
    let A := sift S a (a+x)
    let M := (x:ℚ)*density S
    (998/1000:ℚ)*M ≤ A.card ∧ ∀ j p : ℕ, j ≤ 13 → p.Prime →
      p ≤ 2^((80-5*j)*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤ sliceRate j * M / p := by
  obtain ⟨H,h⟩ := precision_aligned
  refine ⟨H, ?_⟩
  intro k a x hk hx
  let S := through (2^(10*k))
  have hs (l : ℕ) : ∀ p ∈ through (2^l), p.Prime ∧ p ≤ 2^l :=
    fun p h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have he : aligned a (a+x) x := by
    refine ⟨Nat.le_add_right _ _, ?_⟩
    push_cast
    ring_nf
    norm_num
  have hN : (2:ℚ) ^ (H + 85*k) ≤ x := by exact_mod_cast hx
  constructor
  · have hb : (2:ℚ) ^ (H + 10*k*(58+112)/20) ≤ x := by
      rwa [show 10*k*(58+112)/20 = 85*k by omega]
    have hr := h (10*k) (by omega) 112 _ _ _ he hb _ (hs _)
    rw [mul_assoc ((15/14:ℚ)^20)] at hr
    have hh := absolute_error (by decide : 20 ≤ 112) hr
    have hv : (14/15:ℚ)^(112-20:ℕ) ≤ 2/1000 := by norm_num
    have hm : 0 ≤ (x:ℚ)*density S := mul_nonneg (Nat.cast_nonneg x) (euler_pos _).le
    have hu := hh.trans (mul_le_mul_of_nonneg_right hv hm)
    have hneg := neg_le_abs (((sift S a (a+x)).card:ℚ) - x * density S)
    change 998/1000 * ((x:ℚ)*density S) ≤ (sift S a (a+x)).card
    change |((sift S a (a+x)).card:ℚ) - x * density S| ≤ 2/1000 * (x * density S) at hu
    linarith only [hu,hneg]
  intro j p hj hp hu
  let l := depth k j
  let T := through (2^l)
  have hpp : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hchild : (2:ℚ) ^ (H + l * (58 + steps j) / 20) ≤ (x:ℚ) / p := by
    rw [le_div_iff₀ hpp]
    have hp' : (p:ℚ) ≤ 2^((80-5*j)*k) := by exact_mod_cast hu
    refine (mul_le_mul_of_nonneg_left hp' (by positivity)).trans ?_
    rw [← pow_add, Nat.add_assoc]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
      (Nat.add_le_add_left (schedule hj) H)).trans hN
  obtain ⟨hl,hle,_,hs'⟩ := depth_bounds (j := j) hk
  have hr := h l (by unfold l; omega) (steps j) _ _ _ (aligned_div he hp.pos) hchild T (hs l)
  rw [mul_assoc ((15/14:ℚ)^20)] at hr
  have hh := absolute_error hs' hr
  let N := (sift T (a/p) ((a+x)/p)).card
  have hsmall : T ⊆ S := by
    intro q hq
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hle)⟩,hp⟩
  have hc : (((sift S a (a+x)).filter (p ∣ ·)).card : ℚ) ≤ N := by
    exact_mod_cast (quotient_card (a := a) (x := x) (z := 2^(10*k)) hp.pos).trans
      (sift_mono hsmall _ _)
  have hbound : (N:ℚ) ≤ (x/p:ℚ) * ((1+(14/15:ℚ)^(steps j-20)) * euler l) := by
    change |(N:ℚ) - x / p * euler l| ≤ (14/15:ℚ)^(steps j-20) * (x / p * euler l) at hh
    linarith only [hh, le_abs_self ((N:ℚ) - x / p * euler l)]
  refine (hc.trans hbound).trans ?_
  have hw := mul_le_mul_of_nonneg_left (charge hk j) (div_nonneg (Nat.cast_nonneg x) hpp.le)
  refine hw.trans ?_
  change (x/p:ℚ) * (sliceRate j * euler (10*k)) ≤ sliceRate j * (x * euler (10*k)) / p
  exact le_of_eq (by ring)

/-- An elementary Euler product lower bound. We compare the same sieve
on a long interval with the central-binomial prime count in one dyadic band. -/
theorem euler_lower {k : ℕ} (hk : 20 ≤ k) :
    1 ≤ 208 * (k:ℚ) * density (through (2^k)) := by
  let y := (2:ℕ) ^ (12*k)
  let A := sift (through (2^k)) 0 (0+(2*y)^2)
  have hy : 2^k ≤ y := Nat.pow_le_pow_right (by decide) (by omega)
  have hsize : 52*k ≤ y := by
    refine le_trans ?_ hy
    clear hy A y
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have hs : bandPrimes y ⊆ A := by
    intro p hp
    obtain ⟨hb,hp⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioo.mp hb
    have hl := (hy.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans_lt lo
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,by rw [zero_add]; exact hi.le⟩, ?_⟩
    intro q hq hd
    have hqp := (Nat.prime_dvd_prime_iff_eq (mem_filter.mp hq).2 hp).mp hd
    have hu := (mem_Ioc.mp (mem_filter.mp hq).1).2
    omega
  have hband := band_lower_bound (x := y) (r := 12*k) (by omega) le_rfl
  have hlow : y ^ 2 ≤ 26 * k * A.card := by
    have h₀ : 2 * (12*k+1) * (1+y) ≤ y ^ 2 := by
      have h := Nat.mul_le_mul_right y (show 4*(12*k+1) ≤ y by omega)
      have h' := Nat.mul_le_mul_right (2*(12*k+1)) (show 1 ≤ y by omega)
      linarith only [h,h']
    have h₁ : 2 * (12*k+1) * (bandPrimes y).card ≤ 26 * k * A.card :=
      Nat.mul_le_mul (by omega) (card_le_card hs)
    linarith only [hband,h₀,h₁]
  have hwidth : 2 ^ (k * (24+0)) ≤ (2*y)^2 := by
    have he : 2 ^ (k * (24+0)) = y^2 := by
      unfold y
      rw [← Nat.pow_mul, show k*(24+0) = 12*k*2 by ring]
    rw [he]
    exact Nat.pow_le_pow_left (by omega) _
  have hw : 2 ^ (k * (9+0)) ≤ (2*y)^2 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hwidth
  have he := Sharp.sift_dyadic (k := k) (by omega) 0 0 ((2*y)^2) hw (through (2^k))
    (fun p h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩)
  rw [pow_zero,one_mul] at he
  have hhi := le_trans (le_abs_self _) he
  push_cast at hhi
  have hlow' : (y : ℚ)^2 ≤ 26 * k * (A.card : ℚ) := by exact_mod_cast hlow
  have hp : (0 : ℚ) < y := by exact_mod_cast (show 0 < y by omega)
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  dsimp only [A] at hlow'
  linarith only [hlow', mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℚ) k)]

end Legendre.PrecisionSieve

