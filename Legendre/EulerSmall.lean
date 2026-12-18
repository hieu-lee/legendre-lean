import Legendre.EulerFee
import Legendre.Rough
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact Euler scales below 2^16

For every prime 3 ≤ p ≤ 2^16, the Euler scale 16.01·∏_{p ≤ q ≤ 2^16} (1 − 1/q)
is at least log₂ p, and for p = 2 it is at least 1/3. The kernel walks down
from 2^16, rounding the running product down, and checks p^256 ≤ 2^a with
a ≤ 256 times the scale. This lets the small-prime recursion charge each
child no more than its scale after the prime is removed.
-/

namespace Legendre.EulerSieve
open Finset Legendre.Rough

/-- Primality test for `n ≤ 2^16`: above 257, coprimality with `257!`. -/
def ptest (n : ℕ) : Bool :=
  if n ≤ 257 then decide (Nat.Prime n)
  else decide (Nat.gcd n (Nat.factorial 257) = 1)

theorem ptest_iff {n : ℕ} (hn : n ≤ 65536) : ptest n = true ↔ Nat.Prime n := by
  unfold ptest
  split_ifs with h
  · exact decide_eq_true_iff
  rw [decide_eq_true_iff]
  change n.Coprime _ ↔ _
  rw [Nat.coprime_factorial_iff (by omega : n ≠ 1)]
  refine ⟨?_, fun hp => hp.minFac_eq.symm ▸ (not_le.mp h)⟩
  intro hi
  by_contra hc
  have hh := Nat.minFac_sq_le_self (by omega : 0 < n) hc
  nlinarith

/-- Primes of (n, 2^16]. -/
def above (n : ℕ) : Finset ℕ := (through 65536).filter (n < ·)

private def chk (p v : ℕ) : Bool :=
  if p = 2 then decide (100 * scaleS ≤ 4803 * v) else decide (p^256 ≤ 2^(409856 * v / (100 * scaleS)))

private def mwalk : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, v => if ptest (n+1) then chk (n+1) (v*n/(n+1)) && mwalk n (v*n/(n+1)) else mwalk n v

set_option maxRecDepth 200000 in
private theorem mwalk_ok : mwalk 65536 scaleS = true := by decide +kernel

/-- The property certified at each small prime. -/
def SmallGood (p : ℕ) : Prop :=
  (p = 2 → (1:ℚ)/3 ≤ 1601/100 * density (above (p-1))) ∧
  (3 ≤ p → (p:ℝ) ≤ (2:ℝ)^(((1601/100 * density (above (p-1)) : ℚ)) : ℝ))

private theorem filter_succ (N n : ℕ) (hn : n + 1 ≤ N) :
    (through N).filter (n < ·) = if Nat.Prime (n+1) then insert (n+1) ((through N).filter (n+1 < ·))
      else (through N).filter (n+1 < ·) := by
  ext q
  split_ifs with hp
  · simp only [mem_insert, through, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      by_cases hq : q = n+1
      · exact Or.inl hq
      · exact Or.inr ⟨⟨⟨h0, h1⟩, h2⟩, by omega⟩
    · rintro (h | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩)
      · subst h; exact ⟨⟨⟨by omega, hn⟩, hp⟩, by omega⟩
      · exact ⟨⟨⟨h0, h1⟩, h2⟩, by omega⟩
  · simp only [through, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      refine ⟨⟨⟨h0, h1⟩, h2⟩, ?_⟩
      rcases (show q = n+1 ∨ n+1 < q by omega) with h | h
      · subst h; exact absurd h2 hp
      · exact h
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      exact ⟨⟨⟨h0, h1⟩, h2⟩, by omega⟩

theorem above_succ {n : ℕ} (hn : n + 1 ≤ 65536) :
    above n = if Nat.Prime (n+1) then insert (n+1) (above (n+1)) else above (n+1) :=
  filter_succ 65536 n hn

theorem above_primes (n : ℕ) : primes (above n) :=
  fun _ h => (mem_filter.mp (mem_filter.mp h).1).2

private theorem good_of_chk {p v : ℕ} (hp : 2 ≤ p) (hv : (v:ℚ) ≤ scaleS * density (above (p-1)))
    (h : chk p v = true) : SmallGood p := by
  have hS : (0:ℚ) < scaleS := by exact_mod_cast scaleS_pos
  set D := density (above (p-1))
  constructor
  · intro h2
    simp only [chk, h2, ite_true, decide_eq_true_eq] at h
    have : 100 * (scaleS:ℚ) ≤ 4803 * v := by exact_mod_cast h
    nlinarith
  · intro h3
    simp only [chk, show p ≠ 2 by omega, ite_false, decide_eq_true_eq] at h
    set a := 409856 * v / (100 * scaleS)
    have ha : (a:ℚ) ≤ 256 * (1601/100 * D) := by
      have h1 : (a:ℚ) * (100 * scaleS) ≤ 409856 * v := by
        exact_mod_cast Nat.div_mul_le_self _ _
      nlinarith
    have hpr : ((p:ℝ))^(256:ℕ) ≤ (2:ℝ)^(a:ℕ) := by exact_mod_cast h
    have hD : (0:ℝ) ≤ (2:ℝ)^(((1601/100 * D : ℚ)) : ℝ) := by positivity
    refine (pow_le_pow_iff_left₀ (by positivity) hD (by norm_num : (256:ℕ) ≠ 0)).mp ?_
    rw [← Real.rpow_natCast ((2:ℝ)^(((1601/100 * D : ℚ)) : ℝ)), ← Real.rpow_mul (by norm_num)]
    refine hpr.trans ?_
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : ((a:ℚ):ℝ) ≤ ((256 * (1601/100 * D) : ℚ) : ℝ) := by exact_mod_cast ha
    push_cast at this ⊢
    linarith

private theorem mwalk_spec : ∀ n v, n ≤ 65536 → mwalk n v = true →
    (v:ℚ) ≤ scaleS * density (above n) → ∀ p, p.Prime → p ≤ n → SmallGood p := by
  intro n
  induction n with
  | zero => intro v _ _ _ p hp hpn; exact absurd hpn (by have := hp.two_le; omega)
  | succ n ih =>
    intro v hn h hv p hp hpn
    have hS : (0:ℚ) < scaleS := by exact_mod_cast scaleS_pos
    by_cases hpr : Nat.Prime (n+1)
    · have ht : ptest (n+1) = true := (ptest_iff hn).mpr hpr
      simp only [mwalk, ht, ite_true, Bool.and_eq_true] at h
      have hnot : n+1 ∉ above (n+1) := by
        unfold above; rw [mem_filter]; exact fun h => lt_irrefl _ h.2
      have hd := density_insert hnot
      set v' := v*n/(n+1)
      have hv' : (v':ℚ) ≤ scaleS * density (above n) := by
        rw [above_succ hn, ite_eq_left hpr, hd]
        have h1 : (v':ℚ) * (n+1) ≤ v * n := by exact_mod_cast Nat.div_mul_le_self (v*n) (n+1)
        have hn1 : (0:ℚ) < n + 1 := by positivity
        have e : (1 - 1/((n+1:ℕ):ℚ)) = n/(n+1) := by push_cast; field_simp; ring
        rw [e]
        have hD := density_pos (above_primes (n+1))
        calc (v':ℚ) ≤ v * n / (n+1) := by rw [le_div_iff₀ hn1]; exact h1
          _ ≤ scaleS * density (above (n+1)) * n / (n+1) := by
            apply div_le_div_of_nonneg_right _ hn1.le
            exact mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n)
          _ = _ := by ring
      rcases (show p = n+1 ∨ p ≤ n by omega) with rfl | hpn'
      · refine good_of_chk hp.two_le ?_ h.1
        simpa using hv'
      · exact ih v' (by omega) h.2 hv' p hp hpn'
    · have ht : ptest (n+1) = false := by
        cases h' : ptest (n+1)
        · rfl
        · exact absurd ((ptest_iff hn).mp h') hpr
      simp only [mwalk, ht, Bool.false_eq_true, ite_false] at h
      have hv0 : (v:ℚ) ≤ scaleS * density (above n) := by rw [above_succ hn, ite_eq_right hpr]; exact hv
      rcases (show p = n+1 ∨ p ≤ n by omega) with rfl | hpn'
      · exact absurd hp hpr
      · exact ih v (by omega) h hv0 p hp hpn'

theorem small_good {p : ℕ} (hp : p.Prime) (hb : p ≤ 2^16) : SmallGood p := by
  have hS : (0:ℚ) < scaleS := by exact_mod_cast scaleS_pos
  refine mwalk_spec 65536 scaleS le_rfl mwalk_ok ?_ p hp (by simpa using hb)
  have hgen : ∀ N : ℕ, (through N).filter (N < ·) = ∅ := by
    intro N; ext q; simp only [through, mem_filter, mem_Ioc, notMem_empty, iff_false]; omega
  have : above 65536 = ∅ := hgen 65536
  rw [this]; simp [density]

end Legendre.EulerSieve
