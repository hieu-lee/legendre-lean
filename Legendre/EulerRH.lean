import Legendre.EulerSieve
import Legendre.ExplicitMertens

/-!
# The Euler-scale sieve with Schoenfeld's Mertens product

Under Schoenfeld's bound for ψ, every prime `65536 < p ≤ 2^k` satisfies
`p ≤ 2^(k·∏_{p < q ≤ 2^k}(1 − 1/q) + 1/8)` (`ExplicitMertens.fit_large`), and the
primes of `(2^16, 2^k]` keep `k · ∏(1 − 1/q) ≥ 3177/200`. This gives a sieve
scale with slack κ = 1/8 and Euler scale exactly `k`: the budget is
`(k + 1/8)·s/320 + (1/8)(1923/320)·log(2k)` bits, against
`(k + 12/5)·s/320 + (17/5)(1923/320)·log((k−1)/(68/5))` for `floorScale`.
-/

namespace Legendre.EulerSieve
open Finset Legendre.Rough Legendre.ExplicitMertens

private theorem sub_through {k : ℕ} {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2^k)
    (f : ℕ → Prop) [DecidablePred f] :
    P.filter f ⊆ (through (2^k)).filter f := by
  intro q hq
  obtain ⟨hqP, hf⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hP q hqP).pos, hb q hqP⟩, hP q hqP⟩, hf⟩

private theorem through_primes (k : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    primes ((through (2^k)).filter f) :=
  fun _ hq => (mem_filter.mp (mem_filter.mp hq).1).2

/-- The scale with slack 1/8 from Schoenfeld's bound. -/
noncomputable def rhScale (hS : SchoenfeldPsi) {k : ℕ} (hk : 16 ≤ k) : Scale k where
  κ := 1/8
  c := k
  b := 3177/200
  κ_pos := by norm_num
  b_log := by norm_num
  b_small := by norm_num
  fits := fun P hP hb p hp hbig => by
    have h := fit_large hS (k := k) (p := p) (by simpa using hbig) (hb p hp)
    refine h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hd := density_subset (through_primes k (p < ·)) (sub_through hP hb (p < ·))
    have hk0 : (0:ℚ) ≤ k := Nat.cast_nonneg k
    have : (k:ℚ) * density ((through (2 ^ k)).filter (p < ·)) + 1/8 ≤
        (k:ℚ) * density (P.filter (p < ·)) + 1/8 := by
      have := mul_le_mul_of_nonneg_left hd hk0
      linarith
    have hr := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at hr ⊢
    exact hr
  bound := fun P hP hb => by
    have h := boundary hS hk
    have hd := density_subset (through_primes k (65536 < ·)) (sub_through hP hb (65536 < ·))
    have hk0 : (0:ℚ) ≤ k := Nat.cast_nonneg k
    have := mul_le_mul_of_nonneg_left hd hk0
    norm_num at this ⊢
    linarith

end Legendre.EulerSieve
