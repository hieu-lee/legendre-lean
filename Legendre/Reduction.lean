import Legendre.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt

/-!
# Consecutive-prime reductions

`Nat.sqrt` is the integer square root. Legendre's conjecture is equivalent
to saying that two consecutive primes never skip an integer square-root
value. More generally, a verified prefix through `B` only needs the bound
for gaps whose *lower* endpoint exceeds `B ^ 2`.

The integer form of Andrica's conjecture suffices. That hypothesis is not
proved here, nor is it needed for the exact equivalences.
-/

namespace Legendre

/-- Primes `p < q` with no other prime strictly between them. -/
def ConsecutivePrimes (p q : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧
    ∀ r : ℕ, p < r → r < q → ¬Nat.Prime r

/-- A consecutive pair bracketing `m`, with any specified earlier prime
as a lower bound. The upper endpoint lies *strictly* above `m`. -/
theorem exists_bracketing_primes {r m : ℕ} (hr : Nat.Prime r) (hrm : r ≤ m) :
    ∃ p q : ℕ, ConsecutivePrimes p q ∧ r ≤ p ∧ p ≤ m ∧ m < q := by
  let p := Nat.findGreatest Nat.Prime m
  have hp : Nat.Prime p := Nat.findGreatest_spec hrm hr
  have hrp : r ≤ p := Nat.le_findGreatest hrm hr
  have hpm : p ≤ m := Nat.findGreatest_le (P := Nat.Prime) m
  have hex : ∃ q, m + 1 ≤ q ∧ Nat.Prime q := Nat.exists_infinite_primes (m + 1)
  let q := Nat.find hex
  have hq : m + 1 ≤ q ∧ Nat.Prime q := Nat.find_spec hex
  have hmq : m < q := hq.1
  refine ⟨p, q, ⟨hp, hq.2, Nat.lt_of_le_of_lt hpm hmq, ?_⟩, hrp, hpm, hmq⟩
  intro s hps hsq hs
  by_cases hsm : s ≤ m
  · exact Nat.findGreatest_is_greatest (P := Nat.Prime) (n := m) hps hsm hs
  · exact Nat.find_min hex hsq ⟨Nat.lt_of_not_ge hsm, hs⟩

private theorem prime_lt_square_of_le {p n : ℕ} (hp : Nat.Prime p)
    (hle : p ≤ n ^ 2) : p < n ^ 2 := by
  apply Nat.lt_of_le_of_ne hle
  intro heq
  exact Nat.Prime.not_prime_pow (x := n) (n := 2) (by decide) (heq ▸ hp)

/-- To certify a particular window, it suffices to bound the endpoint of
a consecutive pair straddling its left square. -/
theorem holdsAt_iff_gap_bound {n : ℕ} (hn : 2 ≤ n) :
    HoldsAt n ↔ ∀ p q : ℕ, ConsecutivePrimes p q → p < n ^ 2 → n ^ 2 < q →
      q < (n + 1) ^ 2 := by
  constructor
  · rintro ⟨r, hr, hnr, hrn⟩ p q hpq hpn _
    have hqr : q ≤ r := Nat.le_of_not_gt fun hrq =>
      hpq.2.2.2 r (Nat.lt_trans hpn hnr) hrq hr
    exact Nat.lt_of_le_of_lt hqr hrn
  · intro h
    have h2 : 2 ≤ n ^ 2 :=
      Nat.le_trans (by decide : 2 ≤ (2 : ℕ) ^ 2) (Nat.pow_le_pow_left hn 2)
    obtain ⟨p, q, hpq, _, hpn, hnq⟩ := exists_bracketing_primes Nat.prime_two h2
    exact ⟨q, hpq.2.1, hnq, h p q hpq (prime_lt_square_of_le hpq.1 hpn) hnq⟩

/-- The gap hypothesis needed after checking all positive indices ≤ `B`. -/
def RootStepFrom (B : ℕ) : Prop :=
  ∀ p q : ℕ, B ^ 2 < p → ConsecutivePrimes p q → q.sqrt ≤ p.sqrt + 1

/-- A prime in window `n` lets us apply the bound above `n ^ 2` to
the last prime before the next square. -/
theorem holdsAt_succ_of_rootStep {B n : ℕ} (hB : B ≤ n)
    (h : RootStepFrom B) (hn : HoldsAt n) : HoldsAt (n + 1) := by
  obtain ⟨r, hr, hnr, hrn⟩ := hn
  obtain ⟨p, q, hpq, hrp, hpn, hnq⟩ := exists_bracketing_primes hr (Nat.le_of_lt hrn)
  have hBp : B ^ 2 < p :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hB 2) (Nat.lt_of_lt_of_le hnr hrp)
  have hp : p.sqrt < n + 1 := Nat.sqrt_lt'.2 (prime_lt_square_of_le hpq.1 hpn)
  have hq := h p q hBp hpq
  exact ⟨q, hpq.2.1, hnq, Nat.sqrt_lt'.1 (by omega)⟩

/-- A finite certificate and a tail estimate fit together at the *same*
cutoff, with no additional assumption concerning a gap across the cutoff. -/
theorem conjecture_iff_prefix_and_rootStep (B : ℕ) :
    Conjecture ↔ (∀ n : ℕ, 1 ≤ n → n ≤ B → HoldsAt n) ∧ RootStepFrom B := by
  constructor
  · intro h
    refine ⟨fun n hn _ => h n hn, ?_⟩
    intro p q _ hpq
    obtain ⟨r, hr, hpr, hrq⟩ := h (p.sqrt + 1) (by omega)
    have hqr : q ≤ r := Nat.le_of_not_gt fun hrq' =>
      hpq.2.2.2 r (Nat.lt_trans (Nat.lt_succ_sqrt' p) hpr) hrq' hr
    exact Nat.le_of_lt_succ (Nat.sqrt_lt'.2 (Nat.lt_of_le_of_lt hqr hrq))
  · rintro ⟨hsmall, hgap⟩ n
    induction n with
    | zero => intro hn; omega
    | succ n ih =>
      intro hn
      by_cases hle : n + 1 ≤ B
      · exact hsmall _ hn hle
      by_cases hz : n = 0
      · subst n
        exact ⟨2, Nat.prime_two, by decide, by decide⟩
      exact holdsAt_succ_of_rootStep (by omega : B ≤ n) hgap (ih (by omega))

/-- The exact global criterion: consecutive primes cannot skip a square-root
band. This proves an equivalence, not the conjecture. -/
theorem conjecture_iff_rootStep : Conjecture ↔ RootStepFrom 0 := by
  rw [conjecture_iff_prefix_and_rootStep 0]
  exact ⟨And.right, fun h => ⟨fun n hn hn' => by omega, h⟩⟩

private theorem sq_add (a b : ℕ) :
    (a + b) ^ 2 = a ^ 2 + 2 * b * a + b ^ 2 := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
  rw [Nat.mul_comm a b, Nat.mul_assoc 2 b a]
  omega

private theorem sq_cross (a b : ℕ) :
    (2 * b * a) ^ 2 = 4 * b ^ 2 * a ^ 2 := by
  rw [Nat.mul_pow, Nat.mul_pow]

/-- For positive `p, d`, this polynomial inequality expresses
`√q - √p < d` using only integer arithmetic. Natural subtraction truncates
to zero when `q ≤ p + d ^ 2`, in which case the bound is automatic. -/
def IntegerRootGap (p q d : ℕ) : Prop :=
  (q - p - d ^ 2) ^ 2 < 4 * d ^ 2 * p

/-- An upper bound on the actual root gap bounds the jump of its floors. -/
theorem floorStep_of_integerRootGap {p q d : ℕ} (h : IntegerRootGap p q d) :
    q.sqrt ≤ p.sqrt + d := by
  have hp : p < (p.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hsq : (q - p - d ^ 2) ^ 2 < (2 * d * (p.sqrt + 1)) ^ 2 := by
    rw [sq_cross]
    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ (Nat.le_of_lt hp))
  have hg : q - p - d ^ 2 < 2 * d * (p.sqrt + 1) :=
    Nat.lt_of_not_ge fun he => Nat.not_le_of_lt hsq (Nat.pow_le_pow_left he 2)
  have hq : q < (p.sqrt + 1 + d) ^ 2 := by
    rw [sq_add]
    omega
  have := Nat.sqrt_lt'.2 hq
  omega

/-- Conversely the true gap is strictly less than one more than the
difference of the floors. -/
theorem integerRootGap_of_floorStep {p q d : ℕ} (hp : 0 < p)
    (h : q.sqrt ≤ p.sqrt + d) : IntegerRootGap p q (d + 1) := by
  have hq : q < (p.sqrt + (d + 1)) ^ 2 := Nat.sqrt_lt'.1 (by omega)
  rw [sq_add] at hq
  have hle := Nat.sqrt_le' p
  have hpos : 0 < 2 * (d + 1) * p.sqrt :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos d)) (Nat.sqrt_pos.2 hp)
  have hlt : q - p - (d + 1) ^ 2 < 2 * (d + 1) * p.sqrt := by omega
  have hpow := Nat.pow_lt_pow_left hlt (by decide : (2 : ℕ) ≠ 0)
  rw [sq_cross] at hpow
  exact Nat.lt_of_lt_of_le hpow (Nat.mul_le_mul_left _ hle)

/-- Andrica's bound after a finite cutoff suffices, provided the prefix
itself has been verified. This is a conditional theorem. -/
theorem conjecture_of_prefix_and_andrica (B : ℕ)
    (hsmall : ∀ n : ℕ, 1 ≤ n → n ≤ B → HoldsAt n)
    (hgap : ∀ p q : ℕ, B ^ 2 < p → ConsecutivePrimes p q → IntegerRootGap p q 1) :
    Conjecture := by
  apply (conjecture_iff_prefix_and_rootStep B).2
  exact ⟨hsmall, fun p q hp hpq => floorStep_of_integerRootGap (hgap p q hp hpq)⟩

/-- The (unproved) integer Andrica bound on all consecutive prime pairs
implies Legendre's conjecture. -/
theorem conjecture_of_andrica
    (h : ∀ p q : ℕ, ConsecutivePrimes p q → IntegerRootGap p q 1) :
    Conjecture :=
  conjecture_iff_rootStep.2 fun p q _ hpq => floorStep_of_integerRootGap (h p q hpq)

/-- In the other direction, Legendre implies the weaker root-gap bound 2. -/
theorem weak_andrica_of_conjecture (h : Conjecture) {p q : ℕ} (hpq : ConsecutivePrimes p q) :
    IntegerRootGap p q 2 :=
  integerRootGap_of_floorStep (d := 1) hpq.1.pos
    (conjecture_iff_rootStep.1 h p q (by simpa using hpq.1.pos) hpq)

/-- For primes above 4 the final integer before the next square is
unavailable: `(k + 1)² - 1 = k(k + 2)`, where `k = ⌊√p⌋ ≥ 2`. -/
theorem prime_le_root_band_bound {p : ℕ} (hp : Nat.Prime p) (h4 : 4 < p) :
    p + 2 ≤ (p.sqrt + 1) ^ 2 := by
  have hk : 2 ≤ p.sqrt := Nat.le_sqrt'.2 (by omega)
  have heq : p.sqrt * (p.sqrt + 2) + 1 = (p.sqrt + 1) ^ 2 := by
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  have hne : p ≠ p.sqrt * (p.sqrt + 2) := by
    intro he
    apply Nat.not_prime_mul (by omega : p.sqrt ≠ 1) (by omega : p.sqrt + 2 ≠ 1)
    exact he ▸ hp
  have hlt : p < (p.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' p
  omega

/-- A relaxed additive criterion. When `⌊√p⌋` is odd, both endpoint
parities give extra room, so the sufficiency threshold rises by 2. -/
theorem floorStep_of_additive_bound {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h4 : 4 < p) (hpq : p < q)
    (hgap : q - p ≤ 2 * p.sqrt + 5 + 2 * (p.sqrt % 2)) :
    q.sqrt ≤ p.sqrt + 1 := by
  have hnear := prime_le_root_band_bound hp h4
  have hnext : (p.sqrt + 1 + 1) ^ 2 = (p.sqrt + 1) ^ 2 + 2 * p.sqrt + 3 := by
    rw [sq_add (p.sqrt + 1) 1]
    omega
  apply Nat.le_of_lt_succ
  apply Nat.sqrt_lt'.2
  apply prime_lt_square_of_le hq
  change q ≤ (p.sqrt + 1 + 1) ^ 2
  have hpo := hp.eq_two_or_odd
  have hqo := hq.eq_two_or_odd
  have he : (p.sqrt + 1) ^ 2 % 2 = ((p.sqrt + 1) % 2) ^ 2 % 2 := Nat.pow_mod _ _ _
  rcases Nat.mod_two_eq_zero_or_one p.sqrt with heven | hodd
  · omega
  · have hh : (p.sqrt + 1) % 2 = 0 := by omega
    rw [hh] at he
    omega

/-- Sufficient uniform additive bound for primes `p ≥ 5`; no tail
estimate is asserted. The first two windows are settled explicitly. -/
theorem conjecture_of_additive_bound
    (h : ∀ p q : ℕ, 4 < p → ConsecutivePrimes p q →
      q - p ≤ 2 * p.sqrt + 5 + 2 * (p.sqrt % 2)) : Conjecture := by
  apply (conjecture_iff_prefix_and_rootStep 2).2
  constructor
  · intro n hn h2
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · exact ⟨2, Nat.prime_two, by decide, by decide⟩
    · exact ⟨5, Nat.prime_five, by decide, by decide⟩
  · intro p q hp hpq
    exact floorStep_of_additive_bound hpq.1 hpq.2.1 hp hpq.2.2.1 (h p q hp hpq)

end Legendre
