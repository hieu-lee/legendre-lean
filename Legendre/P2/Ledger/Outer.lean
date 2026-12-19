import Legendre.P2.Ledger.Counts
import Legendre.P2.Ledger.Trunc
import Legendre.P2.Ledger.Wheel

/-!
# Outer charges by truncated capacity trees and wheels

For an outer prime q and any truncation point t ∈ [z, m(q)], the truncated charge
inequality (`Legendre.P2.Greaves.sum_charge_le_trunc`) leaves the count free of
the primes below t and, for each mark p ∈ [z, t), the count of the quotients by
q·p free of the primes below q. Capacity upper prices bound both
(`outer_trunc_upper`). At t = z only the first count remains; if every prime of
a modulus M lies below z, it is at most the count of integers coprime to M, which
a period check bounds (`outer_wheel`).
-/

open Finset
namespace Legendre.P2.Ledger
open Legendre.P2.Greaves Legendre.P2.Capacity

/-- **Outer charges by a truncated capacity tree.** For t ∈ [z, m(q)], a
checkpoint at top ≤ t for the unmarked count (level k, 2^k·q ≤ 32H), and one at
top' ≤ q for the marked counts (level kp p, 2^{kp p}·q·p ≤ 32H). -/
theorem outer_trunc_upper (P : Params) (h : P.Admissible) {q : ℕ} (hq : q.Prime)
    (hzq : P.z ≤ q) (hqy : (q : ℝ) < P.y) {t : ℝ} (hzt : P.z ≤ t) (htc : t ≤ P.cut q)
    {top top' : ℕ} {v v' : Array SieveEntry} (hv : SieveValid top v) (hv' : SieveValid top' v')
    (htop : (top : ℝ) ≤ t) (htop' : top' ≤ q) {a b S k : ℕ} (kp : ℕ → ℕ)
    (hab : a < b) (hS : b - a ≤ 4 * S) (hk : k < 85) (hcap : 2 ^ k * q ≤ 32 * (b - a))
    (hkp : ∀ p ∈ primesIn P.z t, kp p < 85 ∧ 2 ^ kp p * (q * p) ≤ 32 * (b - a)) :
    ∑ s ∈ range S, ∑ r ∈ Ioc ((a + s) / q) ((b + s) / q), P.charge r q ≤
      P.C q * priced S (b - a) q (v[k]!).hi +
        ∑ p ∈ primesIn P.z t, P.w p * priced S (b - a) (q * p) (v'[kp p]!).hi := by
  refine (sum_le_sum fun s _ => sum_charge_le_trunc P h hq hzq hqy hzt htc _ _).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (sieve_upper hv _ (fun p hp hlt => mem_primesIn.mpr ⟨hp, Nat.cast_nonneg _,
      lt_of_lt_of_le (by exact_mod_cast hlt) htop⟩) hab hq.pos hS hk hcap) (P.C_nonneg q)) ?_
  refine sum_le_sum fun p hp => ?_
  rw [← mul_sum]
  obtain ⟨hpr, hzp, -⟩ := mem_primesIn.mp hp
  obtain ⟨hk', hcap'⟩ := hkp p hp
  exact mul_le_mul_of_nonneg_left
    (sieve_upper hv' _ (fun r hr hlt => mem_primesIn.mpr ⟨hr, Nat.cast_nonneg _,
      by exact_mod_cast hlt.trans_le htop'⟩) hab (Nat.mul_pos hq.pos hpr.pos) hS hk' hcap')
    (P.w_nonneg h hzp)

/-- **Outer charges by a wheel.** If every prime of M lies below z and the period
check for M succeeds with deviations in [lo, hi], the charges of q over the S
translates are at most C_q·S·(φ(M)·((b − a)/q + 1) + hi − lo)/M. -/
theorem outer_wheel (P : Params) (h : P.Admissible) {q : ℕ} (hq : q.Prime)
    (hzq : P.z ≤ q) (hqy : (q : ℝ) < P.y) {M : ℕ} (hM : 0 < M)
    (hMz : ∀ r ∈ M.primeFactors, (r : ℝ) < P.z) {lo hi : ℤ} {k : ℕ}
    (hdev : devTree M M.totient lo hi k 0 M 0 = some M.totient) {a b S : ℕ} (hab : a ≤ b) :
    ∑ s ∈ range S, ∑ r ∈ Ioc ((a + s) / q) ((b + s) / q), P.charge r q ≤
      P.C q * (S * (((M.totient : ℝ) * ((b - a : ℕ) / (q : ℝ) + 1) + ((hi - lo : ℤ) : ℝ)) / M)) := by
  have hzz : P.z ≤ P.cut q := le_max_left _ _
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hempty : primesIn P.z P.z = ∅ := by
    ext p; simp only [mem_primesIn, notMem_empty, iff_false, not_and, not_lt]
    exact fun _ h => h
  have step : ∀ s, ∑ r ∈ Ioc ((a + s) / q) ((b + s) / q), P.charge r q ≤
      P.C q * (((M.totient : ℝ) * ((b - a : ℕ) / (q : ℝ) + 1) + ((hi - lo : ℤ) : ℝ)) / M) := by
    intro s
    refine (sum_charge_le_trunc P h hq hzq hqy le_rfl hzz _ _).trans ?_
    rw [hempty, sum_empty, add_zero]
    refine mul_le_mul_of_nonneg_left ?_ (P.C_nonneg q)
    have hu : (a + s) / q ≤ (b + s) / q := Nat.div_le_div_right (by omega)
    -- z-rough quotients are coprime to M
    have hsub : Legendre.Rough.sift (primesBelow P.z) ((a + s) / q) ((b + s) / q) ⊆
        (Ioc ((a + s) / q) ((b + s) / q)).filter (fun m => m.Coprime M) := fun m hm => by
      obtain ⟨hmI, hnd⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨hmI, Nat.coprime_of_dvd fun r hr hrm hrM => ?_⟩
      exact hnd r (mem_primesIn.mpr ⟨hr, Nat.cast_nonneg _,
        hMz r (Nat.mem_primeFactors.mpr ⟨hr, hrM, hM.ne'⟩)⟩) hrm
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans
      ((wcount_interval_le hM hdev hu).trans ?_)
    refine div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) le_rfl) hM'.le
    -- ⌊(b+s)/q⌋ − ⌊(a+s)/q⌋ ≤ (b − a)/q + 1
    rw [Nat.cast_sub hu]
    have h1 : ((b + s) / q) * q ≤ b + s := Nat.div_mul_le_self _ _
    have h2 : a + s < (a + s) / q * q + q := Nat.lt_div_mul_add hq.pos
    have key : (((b + s) / q : ℕ) : ℝ) * q - (((a + s) / q : ℕ) : ℝ) * q ≤ (b - a : ℕ) + q := by
      have : (b + s) / q * q ≤ (b - a) + q + (a + s) / q * q := by omega
      have := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at this ⊢
      linarith
    rw [div_add_one hq'.ne', le_div_iff₀ hq']
    linarith
  calc ∑ s ∈ range S, ∑ r ∈ Ioc ((a + s) / q) ((b + s) / q), P.charge r q
      ≤ ∑ _s ∈ range S, P.C q * (((M.totient : ℝ) * ((b - a : ℕ) / (q : ℝ) + 1) +
          ((hi - lo : ℤ) : ℝ)) / M) := sum_le_sum fun s _ => step s
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end Legendre.P2.Ledger
