-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G13/EulerCenterChecker.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Gram.EulerDefs
import Legendre.P2.Interval.Log
import Legendre.P2.Primes.Finite

/-! The prime logarithmic moment in S1 SINGLETON (1), through 8000.
The integer bounds accumulate local logarithmic enclosures on a fixed grid. -/
open Finset Legendre.P2.Interval
namespace Legendre.P2.Gram.Euler

private def mask : ℕ := 718766754945489455304472257065075294400

private theorem mask_eq : Primes.divisorMask 90 = mask := by decide +kernel

private def isPrime (n : ℕ) : Bool :=
  if n ≤ 8100 then Primes.blockPrime 90 mask n else decide n.Prime

private theorem isPrime_iff (n : ℕ) : isPrime n = true ↔ n.Prime := by
  unfold isPrime
  split_ifs with h
  · rw [← mask_eq]
    exact Primes.blockPrime_correct (by decide) h
  · simp

private abbrev scale : ℕ := 1000000000

private def prices (p : ℕ) : ℤ × ℤ :=
  let I := Box.point (p : ℚ)
  let J := (logBox 7 I).getD (Box.point 0)
  let d : ℚ := p*((p : ℚ)-1)
  (⌊J.lo/d*scale⌋, ⌈J.hi/d*scale⌉)

private theorem prices_sound {p : ℕ} (hp : p.Prime) :
    ((prices p).1 : ℝ) ≤ cterm p * scale ∧ cterm p * scale ≤ ((prices p).2 : ℝ) := by
  let I := Box.point (p : ℚ)
  have hm : (p : ℝ) ∈ I := by simpa [I] using Box.point_sound (p : ℚ)
  have hq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  obtain ⟨J,hJ⟩ : ∃ J, logBox 7 I = some J := by
    simp [I, logBox, Box.point,hq]
  have hs := logBox_sound hm hJ
  let d : ℚ := p*((p : ℚ)-1)
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hd : 0 < (d : ℝ) := by
    dsimp [d]
    push_cast
    exact mul_pos (by positivity) (sub_pos.mpr h1)
  have hterm : cterm p = Real.log p / (d : ℝ) := by simp [cterm,κ,d,div_eq_mul_inv,mul_comm]
  have hl := Int.floor_le (J.lo / d * (scale : ℚ))
  have hu := Int.le_ceil (J.hi / d * (scale : ℚ))
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hl' hu'
  simp only [prices, show Box.point (p : ℚ) = I from rfl, hJ, Option.getD_some]
  rw [hterm]
  constructor
  · exact hl'.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs.1 hd.le) (by norm_num))
  · exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs.2 hd.le) (by norm_num)).trans hu'

private def one (p : ℕ) : ℤ × ℤ := if isPrime p then prices p else (0,0)

private theorem one_sound (n : ℕ) :
    ((one (n+1)).1 : ℝ) ≤ (primeSum (n+1) - primeSum n)*scale ∧
      (primeSum (n+1) - primeSum n)*scale ≤ ((one (n+1)).2 : ℝ) := by
  simp only [one, isPrime_iff, primeSum, Nat.primesLE_succ]
  split_ifs with hp
  · rw [sum_insert (Nat.notMem_primesLE _), add_sub_cancel_right]
    exact prices_sound hp
  · simp

private def block (start : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | k+1 => let a := block start k; let b := one (start+k+1); (a.1+b.1, a.2+b.2)

private theorem block_sound (start size : ℕ) :
    ((block start size).1 : ℝ) ≤ (primeSum (start+size) - primeSum start)*scale ∧
      (primeSum (start+size) - primeSum start)*scale ≤ ((block start size).2 : ℝ) := by
  induction size with
  | zero => simp [block]
  | succ k ih =>
    have h := one_sound (start+k)
    simp only [block, Int.cast_add, Nat.add_succ]
    constructor <;> linarith only [ih.1, ih.2, h.1, h.2]

private theorem certify (a b : ℕ) (lo hi : ℤ)
    (hc : lo ≤ (block a b).1 ∧ (block a b).2 ≤ hi) :
    (lo : ℝ) ≤ (primeSum (a+b) - primeSum a)*scale ∧
      (primeSum (a+b) - primeSum a)*scale ≤ (hi : ℝ) := by
  have h := block_sound a b
  exact ⟨(Int.cast_le.mpr hc.1).trans h.1, h.2.trans (Int.cast_le.mpr hc.2)⟩

def BoundsAt (a : ℕ) (l u : ℤ) : Prop :=
  (l : ℝ) ≤ primeSum a * scale ∧ primeSum a * scale ≤ (u : ℝ)

theorem advance {a : ℕ} {l u : ℤ} (h : BoundsAt a l u) (L U : ℤ)
    (hc : L-l ≤ (block a 100).1 ∧ (block a 100).2 ≤ U-u) :
    BoundsAt (a+100) L U := by
  have q := certify a 100 (L-l) (U-u) hc
  simp only [Int.cast_sub] at q
  unfold BoundsAt at *
  constructor <;> linarith only [q.1, q.2, h.1, h.2]

end Legendre.P2.Gram.Euler
