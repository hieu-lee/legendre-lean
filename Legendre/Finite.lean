import Legendre.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Lean.Elab.Tactic

/-!
# Finite verification by a factorial sieve

The square interval gives an exact primality test: a composite number below
`(n + 1)^2` has a factor at most `n`, so cannot be coprime to `n!`.
A search procedure proposes one candidate for each interval. It produces only a
natural number, not a proof: Lean's kernel checks the entire certificate.
-/

namespace Legendre

/-- Above `n²` and below `(n+1)²`, excluding all factors up to `n` is exact. -/
theorem prime_iff_gcd_factorial_eq_one {n p : ℕ} (hn : 1 ≤ n)
    (hlo : n ^ 2 < p) (hhi : p < (n + 1) ^ 2) :
    p.Prime ↔ Nat.gcd p n.factorial = 1 := by
  have hnp : n < p := Nat.lt_of_le_of_lt (Nat.le_self_pow (by decide : 2 ≠ 0) n) hlo
  constructor
  · intro hp
    exact hp.coprime_factorial_of_lt hnp
  · intro hg
    have hmin : n + 1 ≤ p.minFac :=
      (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hg
    by_contra hp
    exact (Nat.not_le_of_lt hhi) ((Nat.pow_le_pow_left hmin 2).trans
      (Nat.minFac_sq_le_self (by omega) hp))

/-- The interval form of the conjecture is equivalent to finding a surviving
offset in the sieve of length `2 * n` starting immediately after `n²`. -/
theorem holdsAt_iff_sieve {n : ℕ} (hn : 1 ≤ n) :
    HoldsAt n ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * n ∧ Nat.gcd (n ^ 2 + k) n.factorial = 1 := by
  have hs : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.two_mul]
    omega
  constructor
  · rintro ⟨p, hp, hlo, hhi⟩
    refine ⟨p - n ^ 2, by omega, by omega, ?_⟩
    rw [Nat.add_sub_of_le (Nat.le_of_lt hlo)]
    exact (prime_iff_gcd_factorial_eq_one hn hlo hhi).mp hp
  · rintro ⟨k, hk, hkn, hg⟩
    have hlo : n ^ 2 < n ^ 2 + k := by omega
    have hhi : n ^ 2 + k < (n + 1) ^ 2 := by omega
    exact ⟨_, (prime_iff_gcd_factorial_eq_one hn hlo hhi).mpr hg, hlo, hhi⟩

/-- A witness in the required square interval, at most `bound` above its left endpoint. -/
def HoldsWithin (n bound : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p ≤ n ^ 2 + bound

/-- Read the low byte of `z` as an offset minus one. The accumulator `f` starts
at `n!`; advancing it multiplicatively saves recomputing each factorial. -/
private def checkBlock (bound : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | m + 1, n, f, z =>
    let p := n ^ 2 + z % 256 + 1
    decide (p < (n + 1) ^ 2 ∧ p ≤ n ^ 2 + bound ∧ Nat.gcd p f = 1) &&
      checkBlock bound m (n + 1) ((n + 1) * f) (z / 256)

/-- Soundness holds for *every* proposed certificate, independent of how it
was found. The lower strict inequality follows from the offset encoding. -/
private theorem checkBlock_sound {m n z bound : ℕ} (hn : 1 ≤ n)
    (hc : checkBlock bound m n n.factorial z = true) :
    ∀ i : ℕ, n ≤ i → i < n + m → HoldsWithin i bound := by
  induction m generalizing n z with
  | zero => intro i hi h; omega
  | succ m ih =>
    rw [checkBlock] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    intro i hlo hhi
    rcases Nat.eq_or_lt_of_le hlo with hni | hni
    · subst i
      have hlt : n ^ 2 < n ^ 2 + z % 256 + 1 := by omega
      exact ⟨_, (prime_iff_gcd_factorial_eq_one hn hlt hc.1.1).mpr hc.1.2.2, hlt, hc.1.1,
        hc.1.2.1⟩
    · have htail : checkBlock bound m (n + 1) (n + 1).factorial (z / 256) = true := by
        rw [Nat.factorial_succ]
        exact hc.2
      exact ih (by omega) htail i hni (by omega)

/-- Untrusted witness search. A missing offset defaults to zero, in which
case the independent certificate check must still pass or the build fails. -/
private def searchOffsets (size : ℕ) : ℕ := Id.run do
  let mut fac := 1
  let mut packed := 0
  for i in [0:size] do
    let n := i + 1
    fac := n * fac
    for j in [0:256] do
      if Nat.gcd (n ^ 2 + j + 1) fac == 1 then
        packed := packed + (j <<< (8 * i))
        break
  return packed

-- The elaborator inserts a single natural-number literal. It supplies no proof.
private def offsets : ℕ := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkRawNatLit (searchOffsets 10000))

private theorem checked : checkBlock 147 10000 1 1 offsets = true := by
  decide +kernel

/-- Every one of the first 10,000 intervals has a prime at distance at most
147 from the lower square. -/
theorem holdsWithin_up_to_10000 (n : ℕ) (hn : 1 ≤ n) (hmax : n ≤ 10000) : HoldsWithin n 147 :=
  checkBlock_sound (n := 1) (by decide) checked n hn (by omega)

-- At n = 5018, the 146 earlier offsets are all blocked by a small factor.
private theorem blocked : ∀ j : Fin 146,
    Nat.gcd (5018 ^ 2 + j.val + 1) (Nat.factorial 5018) ≠ 1 := by
  decide +kernel

/-- The uniform upper bound 147 on this finite range is best possible. -/
theorem sharp_offset_up_to_10000 (d : ℕ) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 10000 → HoldsWithin n d) ↔ 147 ≤ d := by
  constructor
  · intro h
    obtain ⟨p, hp, hlo, hhi, hd⟩ := h 5018 (by decide) (by decide)
    by_contra hlow
    let j : Fin 146 := ⟨p - (5018 ^ 2 + 1), by omega⟩
    have hj : 5018 ^ 2 + j.val + 1 = p := by
      dsimp [j]
      omega
    apply blocked j
    rw [hj]
    exact (prime_iff_gcd_factorial_eq_one (by decide : 1 ≤ 5018) hlo hhi).mp hp
  · intro hd n hn hmax
    obtain ⟨p, hp, hlo, hhi, hbound⟩ := holdsWithin_up_to_10000 n hn hmax
    exact ⟨p, hp, hlo, hhi, by omega⟩

/-- Every square interval for `1 ≤ n ≤ 10000` contains a prime.
This is a finite result, not an unrestricted proof of Legendre's conjecture. -/
theorem holdsAt_up_to_10000 (n : ℕ) (hn : 1 ≤ n) (hmax : n ≤ 10000) : HoldsAt n := by
  obtain ⟨p, hp, hlo, hhi, _⟩ := holdsWithin_up_to_10000 n hn hmax
  exact ⟨p, hp, hlo, hhi⟩

/-- To finish the conjecture, it suffices to cover all indices past this bound. -/
theorem conjecture_iff_tail : Conjecture ↔ ∀ n : ℕ, 10000 < n → HoldsAt n := by
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro h n hn
    by_cases hs : n ≤ 10000
    · exact holdsAt_up_to_10000 n hn hs
    · exact h n (by omega)

/-! ## Batch certificates

Check many witnesses in a single gcd, using balanced products for both the
candidate primes and the factorial. Direct `Nat.rec` keeps the kernel's
reduction tree small. Each height-`h` block starting at `s` represents
the `2^h` indices `s+1, …, s+2^h` in order. The base-`b` digits of `z`
encode offsets minus one, least significant digit first.
-/

namespace Batch

/-- Product of the integers from `s+1` through `s+2^h`. -/
noncomputable def factRange : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun s => Nat.add s 1)
    (fun h next s => Nat.mul (next s) (next (Nat.add s (Nat.pow 2 h))))

/-- Appending this product to the starting factorial yields the ending factorial. -/
theorem factRange_spec (h s : ℕ) :
    s.factorial * factRange h s = (s + 2 ^ h).factorial := by
  induction h generalizing s with
  | zero =>
    change s.factorial * (s + 1) = (s + 1).factorial
    rw [Nat.factorial_succ, Nat.mul_comm]
  | succ h ih =>
    change s.factorial * (factRange h s * factRange h (s + 2 ^ h)) = _
    rw [← Nat.mul_assoc, ih s, ih (s + 2 ^ h), Nat.pow_succ, Nat.mul_two, Nat.add_assoc]

/-- Product of candidates. In each subtree the digits passed down are
exactly those governing that subtree's square intervals. -/
noncomputable def blockProduct (b : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun s z => Nat.add (Nat.pow (Nat.add s 1) 2) (Nat.add (Nat.mod z b) 1))
    (fun h next s z =>
      let half := Nat.pow 2 h
      let radix := Nat.pow b half
      Nat.mul (next s (Nat.mod z radix)) (next (Nat.add s half) (Nat.div z radix)))

/-- A single coprimality certificate covers every eligible index in the block. -/
theorem blockProduct_sound {b h s z N : ℕ} (hb : 0 < b) (hwide : b ≤ 2 * (s + 1))
    (hc : Nat.Coprime (blockProduct b h s z) N.factorial) :
    ∀ n : ℕ, s < n → n ≤ s + 2 ^ h → n ≤ N → HoldsWithin n b := by
  induction h generalizing s z with
  | zero =>
    intro n hlo hhi hn
    have hsn : n = s + 1 := by omega
    subst n
    let p := (s + 1) ^ 2 + (z % b + 1)
    have hmod := Nat.mod_lt z hb
    have hlt : (s + 1) ^ 2 < p := by unfold p; omega
    have hle : p ≤ (s + 1) ^ 2 + b := by unfold p; omega
    have hs : (s + 1 + 1) ^ 2 = (s + 1) ^ 2 + 2 * (s + 1) + 1 := by
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.two_mul]
      omega
    have hgt : p < (s + 1 + 1) ^ 2 := by omega
    have hg : Nat.Coprime p (s + 1).factorial :=
      hc.coprime_dvd_right (Nat.factorial_dvd_factorial hn)
    exact ⟨p, (prime_iff_gcd_factorial_eq_one (by omega) hlt hgt).mpr hg, hlt, hgt, hle⟩
  | succ h ih =>
    intro n hlo hhi hn
    change Nat.Coprime (blockProduct b h s (z % b ^ (2 ^ h)) *
      blockProduct b h (s + 2 ^ h) (z / b ^ (2 ^ h))) N.factorial at hc
    obtain ⟨hl, hr⟩ := Nat.coprime_mul_iff_left.mp hc
    rw [Nat.pow_succ, Nat.mul_two] at hhi
    by_cases hside : n ≤ s + 2 ^ h
    · exact ih hwide hl n hlo hside hn
    · exact ih (by omega) hr n (by omega) (by omega) hn

end Batch

open Batch

/-- Search only: construct a product of the small primes, then find one
candidate for each square interval, working downwards to pack the digits.
The small constant is the product of primes through 47, a speed filter. -/
private def searchBatch (start height b : ℕ) : ℕ := Id.run do
  let size := 2 ^ height
  let mut sieve := 1
  for d in [2:start+size+1] do
    if Nat.gcd d sieve == 1 then
      sieve := sieve * d
  let mut z := 0
  for i in [0:size] do
    let n := start + size - i
    z := z * b
    for j in [0:b] do
      let p := n ^ 2 + j + 1
      if Nat.gcd p 614889782588491410 == 1 && Nat.gcd p sieve == 1 then
        z := z + j
        break
  return z

private def batchOffsets : ℕ := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkRawNatLit (searchBatch 256 16 202))

-- Only this kernel-checked equality links the search to the mathematics.
private theorem batchChecked :
    Nat.gcd (blockProduct 202 16 256 batchOffsets) (factRange 16 0) = 1 := by
  decide +kernel

/-- Each of the first 65,536 square intervals contains a prime no more than
202 above the lower square. The batch covers indices 257 through 65,536;
the first 256 use the earlier certificate. -/
theorem holdsWithin_up_to_65536 (n : ℕ) (hn : 1 ≤ n) (hmax : n ≤ 65536) : HoldsWithin n 202 := by
  by_cases hs : n ≤ 256
  · obtain ⟨p, hp, hlo, hhi, hd⟩ := holdsWithin_up_to_10000 n hn (by omega)
    exact ⟨p, hp, hlo, hhi, by omega⟩
  · have hfac : factRange 16 0 = (2 ^ 16).factorial := by
      simpa only [Nat.factorial_zero, Nat.one_mul, Nat.zero_add] using factRange_spec 16 0
    have hc : Nat.Coprime (blockProduct 202 16 256 batchOffsets) (2 ^ 16).factorial := by
      rw [← hfac]
      exact batchChecked
    exact blockProduct_sound (by decide) (by decide) hc n (by omega) (by omega) hmax

-- At 49,495, a single 16-bit divisor per offset suffices to prove sharpness.
private def searchDivisors : ℕ := Id.run do
  let mut ds := 0
  for j in [0:201] do
    let p := 49495 ^ 2 + j + 1
    ds := ds + (Nat.minFac p <<< (16 * j))
  return ds

private def divisors : ℕ := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkRawNatLit searchDivisors)

private def divisor (j : Fin 201) : ℕ := (divisors >>> (16 * j.val)) % 65536

private theorem divisorsChecked : ∀ j : Fin 201,
    1 < divisor j ∧ divisor j ≤ 49495 ∧ (49495 ^ 2 + j.val + 1) % divisor j = 0 := by
  decide +kernel

/-- The uniform upper bound 202 on this finite range is best possible. -/
theorem sharp_offset_up_to_65536 (d : ℕ) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 65536 → HoldsWithin n d) ↔ 202 ≤ d := by
  constructor
  · intro h
    obtain ⟨p, hp, hlo, _, hd⟩ := h 49495 (by decide) (by decide)
    by_contra hlow
    let j : Fin 201 := ⟨p - (49495 ^ 2 + 1), by omega⟩
    have hj : 49495 ^ 2 + j.val + 1 = p := by
      dsimp [j]
      omega
    obtain ⟨hpos, hsmall, hdiv⟩ := divisorsChecked j
    rw [hj] at hdiv
    exact Nat.not_prime_of_dvd_of_ne (Nat.dvd_of_mod_eq_zero hdiv) (by omega) (by omega) hp
  · intro hd n hn hmax
    obtain ⟨p, hp, hlo, hhi, hbound⟩ := holdsWithin_up_to_65536 n hn hmax
    exact ⟨p, hp, hlo, hhi, by omega⟩

/-- A direct form of the finite verification, without an offset bound. -/
theorem holdsAt_up_to_65536 (n : ℕ) (hn : 1 ≤ n) (hmax : n ≤ 65536) : HoldsAt n := by
  obtain ⟨p, hp, hlo, hhi, _⟩ := holdsWithin_up_to_65536 n hn hmax
  exact ⟨p, hp, hlo, hhi⟩

/-- The unrestricted conjecture is equivalent to its tail past 65,536. -/
theorem conjecture_iff_tail_65536 : Conjecture ↔ ∀ n : ℕ, 65536 < n → HoldsAt n := by
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro h n hn
    by_cases hs : n ≤ 65536
    · exact holdsAt_up_to_65536 n hn hs
    · exact h n (by omega)

end Legendre
