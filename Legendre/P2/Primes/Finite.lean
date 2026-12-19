-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Primes/Finite.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Gram.Inputs
import Mathlib.Data.Nat.Prime.Factorial

/-! Finite bridge in INPUTS §3. Every integer of a block is classified. Above
the small cutoff, one gcd with lcm(1,...,b) replaces trial division. Integer
division rounds the reciprocal sum down. The enclosure includes every rounding
error even if each integer in the block is prime. -/
namespace Legendre.P2.Primes

def divisorMask : ℕ → ℕ
  | 0 => 1
  | n+1 => (divisorMask n).lcm (n+1)

private theorem mask_spec (b : ℕ) :
    (∀ d : ℕ, 0 < d → d ≤ b → d ∣ divisorMask b) ∧
      divisorMask b ∣ b.factorial := by
  induction b with
  | zero => exact ⟨by omega, dvd_rfl⟩
  | succ b ih =>
    constructor
    · intro d hd hdb
      rcases Nat.lt_or_eq_of_le hdb with lt | rfl
      · exact (ih.1 d hd (by omega)).trans (Nat.dvd_lcm_left _ _)
      · exact Nat.dvd_lcm_right _ _
    · exact Nat.lcm_dvd (ih.2.trans (Nat.factorial_dvd_factorial (by omega)))
        (Nat.dvd_factorial (by omega) (by omega))

def blockPrime (b mask n : ℕ) : Bool :=
  if n ≤ b then decide n.Prime else n.gcd mask == 1

theorem blockPrime_correct {b n : ℕ} (hb : 1 ≤ b) (hn : n ≤ b ^ 2) :
    blockPrime b (divisorMask b) n = true ↔ n.Prime := by
  by_cases h : n ≤ b
  · simp [blockPrime, h]
  simp only [blockPrime, ite_eq_right h, beq_iff_eq]
  change n.Coprime (divisorMask b) ↔ _
  constructor
  · intro hc
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hf : n.minFac ≤ b := by nlinarith
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd _)
      ((mask_spec b).1 _ hp.pos hf) hc
  · intro hp
    exact (hp.coprime_factorial_of_lt (by omega : b < n)).coprime_dvd_right
      (mask_spec b).2

/-- Half-open block starting at a, length n, each included reciprocal scaled by q. -/
def fixedBlock (q b mask a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fixedBlock q b mask a n +
      (if blockPrime b mask (a+n) then q / (a+n) else 0)

private theorem div_round {q p : ℕ} (hp : 0 < p) :
    ((q / p : ℕ) : ℝ) ≤ (q : ℝ) * (p : ℝ)⁻¹ ∧
    (q : ℝ) * (p : ℝ)⁻¹ ≤ ((q / p : ℕ) : ℝ) + 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← div_eq_mul_inv, le_div_iff₀ hp', div_le_iff₀ hp']
  constructor
  · exact_mod_cast Nat.div_mul_le_self q p
  · have hu := Nat.mod_lt q hp
    have he := Nat.div_add_mod q p
    have : q ≤ (q / p + 1) * p := by nlinarith
    exact_mod_cast this

theorem fixedBlock_bounds {q b a n : ℕ} (hb : 1 ≤ b) (hn : a + n ≤ b^2 + 1) :
    let S := ∑ i ∈ Finset.range n,
      if (a+i).Prime then (q : ℝ) * ((a+i : ℕ) : ℝ)⁻¹ else 0
    ((fixedBlock q b (divisorMask b) a n : ℕ) : ℝ) ≤ S ∧
      S ≤ (fixedBlock q b (divisorMask b) a n : ℝ) + n := by
  dsimp only
  induction n with
  | zero => simp [fixedBlock]
  | succ n ih =>
    have bounds := ih (by omega)
    have hclass := blockPrime_correct (n := a+n) hb (by omega)
    rw [fixedBlock, Finset.sum_range_succ]
    by_cases hp : (a+n).Prime
    · rw [ite_eq_left (hclass.mpr hp), ite_eq_left hp, Nat.cast_add, Nat.cast_succ]
      have ht := div_round (q := q) hp.pos
      constructor <;> linarith [bounds.1, bounds.2, ht.1, ht.2]
    · rw [ite_eq_right (fun h => hp (hclass.mp h)), ite_eq_right hp, add_zero, add_zero, Nat.cast_succ]
      exact ⟨bounds.1, by linarith [bounds.2]⟩

/-- Adjacent block entries telescope without sharing a boundary integer. -/
theorem fixedBlock_append (q b mask a m n : ℕ) :
    fixedBlock q b mask a (m+n) =
      fixedBlock q b mask a m + fixedBlock q b mask (a+m) n := by
  induction n with
  | zero => simp [fixedBlock]
  | succ n ih =>
    change fixedBlock q b mask a (m+n) + _ = fixedBlock q b mask a m + (_ + _)
    rw [ih, Nat.add_assoc]
    simp only [Nat.add_assoc]
    rfl

/-- Balanced subdivision keeps the kernel recursion depth bounded by the
height plus the maximum leaf length. -/
def fixedTree (q b mask : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => fixedBlock q b mask a n
  | k+1, a, n => fixedTree q b mask k a (n/2) +
      fixedTree q b mask k (a+n/2) (n-n/2)

theorem fixedTree_eq (q b mask k a n : ℕ) :
    fixedTree q b mask k a n = fixedBlock q b mask a n := by
  induction k generalizing a n with
  | zero => rfl
  | succ k ih =>
    rw [fixedTree, ih, ih, ← fixedBlock_append]
    congr 1
    omega

theorem fixedBlock_primeH {q b n : ℕ} (hb : 1 ≤ b) (hn : n ≤ b^2) :
    let h : ℝ := fixedBlock q b (divisorMask b) 0 (n+1)
    h ≤ (q : ℝ) * primeH n ∧ (q : ℝ) * primeH n ≤ h + (n+1 : ℕ) := by
  have hc := fixedBlock_bounds (q := q) (a := 0) (n := n+1) hb (by omega)
  simp only [primeH, Nat.floor_natCast, primesLE, Finset.sum_filter, Finset.mul_sum,
    mul_ite, mul_zero, zero_add] at hc ⊢
  exact hc

end Legendre.P2.Primes
