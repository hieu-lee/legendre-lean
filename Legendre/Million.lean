import Legendre.Finite
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# An opt-in million-interval certificate

Build this file explicitly with `lake build Legendre.Million`. It extends the
smaller certificates in `Legendre.Finite` to `2^20 = 1,048,576` consecutive
positive square intervals. The largest necessary offset above a lower square
in this range is 328.

The proof is split into 16 blocks to bound kernel memory. Each proposed
factorial chunk is checked against a balanced product. Each subsequent batch
of candidate primes is checked with one exact gcd against the full factorial.
The search routines feed only numeral literals to the kernel, never proofs.
-/

namespace Legendre

open Batch

namespace Million

/-- Untrusted generator for products of consecutive integers. -/
private def calcRange : ℕ → ℕ → ℕ
  | 0, s => s + 1
  | h + 1, s => calcRange h s * calcRange h (s + 2 ^ h)

private noncomputable def chunks : List ℕ := by
  run_tac
    let xs := (List.range 16).map (fun i => calcRange 16 (65536 * i))
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr xs)

private theorem chunks_checked (i : Fin 16) :
    factRange 16 (65536 * i.val) = chunks[i.val]! := by
  fin_cases i <;> decide +kernel

private noncomputable def partialProduct : ℕ → ℕ
  | 0 => 1
  | i + 1 => partialProduct i * chunks[i]!

private theorem partialProduct_eq (i : ℕ) (hi : i ≤ 16) :
    partialProduct i = (65536 * i).factorial := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [partialProduct, ih (by omega)]
    have hc : factRange 16 (65536 * i) = chunks[i]! :=
      chunks_checked ⟨i, by omega⟩
    rw [← hc, factRange_spec, Nat.mul_succ]
    rfl

-- Share a *checked* literal across the 15 subsequent batch tests.
private noncomputable def fullFactorial : ℕ := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkRawNatLit (calcRange 20 0))

private theorem fullFactorial_checked : fullFactorial = (1048576 : ℕ).factorial := by
  have heq : fullFactorial = partialProduct 16 := by decide +kernel
  exact heq.trans (partialProduct_eq 16 (by decide))

private def smallSieve : ℕ := Id.run do
  let mut m := 1
  for d in [2:4097] do
    if Nat.gcd d m == 1 then m := m * d
  return m

/-- A quick heuristic filter; passing it is **not** a proof of primality. -/
private def fermat (p base : ℕ) : Bool := Id.run do
  let k := Nat.log2 p
  let mut x := base
  for j in [0:k] do
    let y := x * x
    x := (if p.testBit (k - 1 - j) then y * base else y) % p
  return x == base

/-- Find a plausible odd candidate; encode the offset minus one.
Any composite proposed here will fail the independently checked gcd. -/
private def findOffset (n : ℕ) : ℕ := Id.run do
  let x := n ^ 2
  for j in [0:164] do
    let d := 2 * j + n % 2
    let p := x + d + 1
    if Nat.gcd p 614889782588491410 == 1 && Nat.gcd p smallSieve == 1 &&
        fermat p 2 && fermat p 3 then
      return d
  return 0

private def pack : ℕ → ℕ → ℕ
  | 0, s => findOffset (s + 1)
  | h + 1, s => pack h s + 328 ^ (2 ^ h) * pack h (s + 2 ^ h)

private noncomputable def candidates : List ℕ := by
  run_tac
    let xs := (List.range 15).map (fun i => pack 16 (65536 * (i + 1)))
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr xs)

private theorem candidates_checked (i : Fin 15) :
    Nat.gcd (blockProduct 328 16 (65536 * (i.val + 1)) candidates[i.val]!) fullFactorial = 1 := by
  fin_cases i <;> decide +kernel

/-- A digit of a checked block gives a genuine prime in its own interval. -/
theorem later {n : ℕ} (hn : 65536 < n) (hmax : n ≤ 1048576) : HoldsWithin n 328 := by
  let i : Fin 15 := ⟨(n - 65537) / 65536, by omega⟩
  have hc : Nat.Coprime (blockProduct 328 16 (65536 * (i.val + 1)) candidates[i.val]!)
      (1048576 : ℕ).factorial := by
    rw [← fullFactorial_checked]
    exact candidates_checked i
  have hlo : 65536 * (i.val + 1) < n := by dsimp [i]; omega
  have hhi : n ≤ 65536 * (i.val + 1) + 2 ^ 16 := by dsimp [i]; omega
  exact blockProduct_sound (by decide) (by omega) hc n hlo hhi hmax

end Million

/-- Every square interval for `1 ≤ n ≤ 1048576` contains a prime no
more than 328 above the lower square. -/
theorem holdsWithin_up_to_1048576 (n : ℕ) (hn : 1 ≤ n) (hmax : n ≤ 1048576) :
    HoldsWithin n 328 := by
  by_cases hs : n ≤ 65536
  · obtain ⟨p, hp, hlo, hhi, hd⟩ := holdsWithin_up_to_65536 n hn (by omega)
    exact ⟨p, hp, hlo, hhi, by omega⟩
  · exact Million.later (by omega) hmax

/-- Legendre's conjecture verified over the stated finite range. -/
theorem holdsAt_up_to_1048576 (n : ℕ) (hn : 1 ≤ n) (hmax : n ≤ 1048576) : HoldsAt n := by
  obtain ⟨p, hp, hlo, hhi, _⟩ := holdsWithin_up_to_1048576 n hn hmax
  exact ⟨p, hp, hlo, hhi⟩

namespace Million

-- The worst window occurs at n = 558269. For each closer integer,
-- a checked 20-bit proper divisor certifies that it is not prime.
private def searchDivisors : ℕ := Id.run do
  let mut ds := 0
  for j in [0:327] do
    let p := 558269 ^ 2 + j + 1
    ds := ds + (Nat.minFac p <<< (20 * j))
  return ds

private def divisors : ℕ := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkRawNatLit searchDivisors)

private def divisor (j : Fin 327) : ℕ := (divisors >>> (20 * j.val)) % 1048576

private theorem divisorsChecked : ∀ j : Fin 327,
    1 < divisor j ∧ divisor j ≤ 558269 ∧ (558269 ^ 2 + j.val + 1) % divisor j = 0 := by
  decide +kernel

/-- No prime occurs in the first 327 positions after the indicated square. -/
theorem record_lower (p : ℕ) (hp : p.Prime) (hlo : 558269 ^ 2 < p) :
    558269 ^ 2 + 328 ≤ p := by
  by_contra hlow
  let j : Fin 327 := ⟨p - (558269 ^ 2 + 1), by omega⟩
  have hj : 558269 ^ 2 + j.val + 1 = p := by
    dsimp [j]
    omega
  obtain ⟨hpos, hsmall, hdiv⟩ := divisorsChecked j
  rw [hj] at hdiv
  exact Nat.not_prime_of_dvd_of_ne (Nat.dvd_of_mod_eq_zero hdiv) (by omega) (by omega) hp

end Million

/-- The uniform upper bound 328 up to `2^20` is best possible. -/
theorem sharp_offset_up_to_1048576 (d : ℕ) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 1048576 → HoldsWithin n d) ↔ 328 ≤ d := by
  constructor
  · intro h
    obtain ⟨p, hp, hlo, _, hd⟩ := h 558269 (by decide) (by decide)
    have hgap := Million.record_lower p hp hlo
    omega
  · intro hd n hn hmax
    obtain ⟨p, hp, hlo, hhi, hbound⟩ := holdsWithin_up_to_1048576 n hn hmax
    exact ⟨p, hp, hlo, hhi, by omega⟩

/-- What remains to prove beyond the verified initial segment. -/
theorem conjecture_iff_tail_1048576 : Conjecture ↔ ∀ n : ℕ, 1048576 < n → HoldsAt n := by
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro h n hn
    by_cases hs : n ≤ 1048576
    · exact holdsAt_up_to_1048576 n hn hs
    · exact h n (by omega)

end Legendre
