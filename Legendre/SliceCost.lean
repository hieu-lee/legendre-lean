import Legendre.PrecisionSieve
import Legendre.Repeated
import Legendre.Research

/-!
# Uniform costs on the Richert slices

The scale is k.  The common base sieve removes primes through 2^(10k).
The root and all fourteen cofactor slices are paid for using the same
precision reserve. The quotient by p preserves every old divisibility
restriction; discarding squarefreeness afterwards gives an upper bound.
-/

open Finset
namespace Legendre.PrecisionSieve
open Legendre.Rough Legendre.Repeated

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

private theorem upcharge (j : ℕ) :
    (15/14 : ℚ)^20 ≤ (15/14 : ℚ)^(10*j) * (4 * (51/100 : ℚ)^j) := by
  have he : (1:ℚ) ≤ (15/14 : ℚ)^10 * (51/100) := by norm_num
  have hbase := one_le_pow₀ (n := j) he
  rw [mul_pow, ← pow_mul] at hbase
  have hc : (15/14 : ℚ)^20 ≤ 4 := by norm_num
  linarith only [hc,hbase]

private theorem root_cap {u v : ℚ} (hv : 0 ≤ v)
    (h : (15/14 : ℚ)^160 * |u-v| ≤ (15/14 : ℚ)^20 * v) :
    999/1000 * v ≤ u := by
  have hb : (15/14 : ℚ)^20 ≤ (15/14 : ℚ)^160 / 1000 := by norm_num
  have hx := (mul_le_mul_of_nonneg_left (neg_le_abs (u-v))
    (by positivity : 0 ≤ (15/14 : ℚ)^160)).trans (h.trans (mul_le_mul_of_nonneg_right hb hv))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < (15/14 : ℚ)^160)
  linarith only [hx]

private theorem child_cap {u v : ℚ} (j : ℕ) (hv : 0 ≤ v)
    (h : (15/14 : ℚ)^(10*j) * |u-v| ≤ (15/14 : ℚ)^20 * v) :
    u ≤ (1 + 4*(51/100:ℚ)^j) * v := by
  have hx := (mul_le_mul_of_nonneg_left (le_abs_self (u-v))
    (by positivity : 0 ≤ (15/14 : ℚ)^(10*j))).trans
      (h.trans (mul_le_mul_of_nonneg_right (upcharge j) hv))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < (15/14 : ℚ)^(10*j))
  linarith only [hx]

/-- Simultaneous lower price for the root and upper prices for all
fourteen slices. The prime need not lie above the initial cutoff. -/
theorem translated_slice_cost : ∃ H : ℕ, ∀ k a x : ℕ, 2 ≤ k → 2^(H + 109*k) ≤ x →
    let S := through (2^(10*k))
    let A := sift S a (a+x)
    let M := (x:ℚ)*density S
    (999/1000:ℚ)*M ≤ A.card ∧ ∀ j p : ℕ, j ≤ 13 → p.Prime →
      p ≤ 2^((80-5*j)*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤
        ((1:ℚ)+4*(51/100:ℚ)^j)*M/p := by
  obtain ⟨H,h⟩ := precision_aligned
  refine ⟨H, ?_⟩
  intro k a x hk hx
  let S := through (2^(10*k))
  have hs : ∀ p ∈ S, p.Prime ∧ p ≤ 2 ^ (10*k) :=
    fun p h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have hd : 0 < density S := density_pos (fun p h => (hs p h).1)
  have he : aligned a (a+x) (x:ℚ) := by
    refine ⟨Nat.le_add_right _ _, ?_⟩
    push_cast
    ring_nf
    norm_num
  have hN : (2:ℚ) ^ (H + 109*k) ≤ x := by
    exact_mod_cast hx
  have hk' : 20 ≤ 10*k := by omega
  constructor
  · have hb : (2:ℚ) ^ (H + 10*k*(58+160)/20) ≤ x := by
      rwa [show 10*k*(58+160)/20 = 109*k by omega]
    have hr := h _ hk' 160 _ _ _ he hb S hs
    rw [mul_assoc ((15/14:ℚ)^20)] at hr
    exact root_cap (mul_nonneg (by positivity) hd.le) hr
  intro j p hj hp hu
  have hpp : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hchild : (2:ℚ) ^ (H + 10*k*(58+10*j)/20) ≤ (x:ℚ) / p := by
    rw [le_div_iff₀ hpp]
    have hp' : (p:ℚ) ≤ 2^((80-5*j)*k) := by exact_mod_cast hu
    refine (mul_le_mul_of_nonneg_left hp' (by positivity)).trans ?_
    have hform : (80-5*j)*k + 5*j*k = 80*k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have heq : 10*k*(58+10*j) = (29*k+5*j*k)*20 := by ring
    rw [← pow_add, heq, show H + (29*k+5*j*k)*20/20 + (80-5*j)*k = H + 109*k by omega]
    exact hN
  have hr := h _ hk' (10*j) _ _ _ (aligned_div he hp.pos) hchild S hs
  rw [mul_assoc ((15/14:ℚ)^20)] at hr
  have hxq : (0:ℚ) ≤ (x:ℚ) / (p:ℚ) := div_nonneg (Nat.cast_nonneg x) hpp.le
  have hl := child_cap j (mul_nonneg hxq hd.le) hr
  have hc : (((sift S a (a+x)).filter (p ∣ ·)).card : ℚ) ≤
      (sift S (a/p) ((a+x)/p)).card :=
    by exact_mod_cast (quotient_card (a := a) (x := x) (z := 2^(10*k)) hp.pos)
  refine hc.trans (hl.trans ?_)
  dsimp only [S]
  exact le_of_eq (by ring)

/-- The version for a varying initial segment after the lower square. -/
theorem slice_cost_short : ∃ H : ℕ, ∀ k n x : ℕ, 2 ≤ k → 2^(H + 109*k) ≤ x →
    let S := through (2^(10*k))
    let A := sift S (n^2) (n^2+x)
    let M := (x:ℚ)*density S
    (999/1000:ℚ)*M ≤ A.card ∧ ∀ j p : ℕ, j ≤ 13 → p.Prime →
      p ≤ 2^((80-5*j)*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤ ((1:ℚ)+4*(51/100:ℚ)^j)*M/p := by
  obtain ⟨H,h⟩ := translated_slice_cost
  exact ⟨H, fun k n x => h k (n^2) x⟩

/-- The squarefree filtered version for the full square window. -/
theorem slice_cost : ∃ H : ℕ, ∀ k n : ℕ, 2 ≤ k → 2^(H + 109*k) ≤ n →
    let S := through (2^(10*k))
    let A := sift S (n^2) (n^2+2*n)
    let M := (2:ℚ)*n*density S
    (999/1000:ℚ)*M ≤ A.card ∧ ∀ j p : ℕ, j ≤ 13 → p.Prime →
      p ≤ 2^((80-5*j)*k) →
      (((clean n (2^(10*k))).filter (p ∣ ·)).card : ℚ) ≤
        ((1:ℚ)+4*(51/100:ℚ)^j)*M/p := by
  obtain ⟨H,h⟩ := slice_cost_short
  refine ⟨H, ?_⟩
  intro k n hk hn
  have hh := h k n (2*n) hk (hn.trans (by omega))
  dsimp only at hh ⊢
  rw [Nat.cast_mul, Nat.cast_ofNat] at hh
  refine ⟨hh.1, ?_⟩
  intro j p hj hp hu
  refine le_trans ?_ (hh.2 j p hj hp hu)
  exact_mod_cast (card_le_card (filter_subset_filter (p ∣ ·) (filter_subset Squarefree _)))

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
  have he := sift_estimate (k := k) (by omega) 0 0 ((2*y)^2) hwidth (through (2^k))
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

