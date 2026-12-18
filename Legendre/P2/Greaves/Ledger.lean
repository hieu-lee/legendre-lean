import Legendre.P2.Greaves.Window
import Legendre.Rough

/-!
# The Greaves ledger on an interval

Sum the weight `Hstar` of `Legendre.P2.Greaves` over an interval (A, B].
Each term becomes a sifted count in the sense of `Legendre.Rough.sift`:
the root and the marked primes are counts of integers free of the primes
below Z on (A, B] and on the quotient intervals (A/p, B/p], and the outer
primes q contribute their charges on (A/q, B/q]. This is an identity; the
sieve bounds are applied to its terms separately. `exists_of_shifts` turns
a positive sum over translates inside a square window into a P₂.
-/

open Finset
namespace Legendre.P2.Greaves
open scoped BigOperators

/-- Primes in [u, v). -/
noncomputable def primesIn (u v : ℝ) : Finset ℕ :=
  (range ⌈v⌉₊).filter fun p => p.Prime ∧ u ≤ (p:ℝ) ∧ (p:ℝ) < v

theorem mem_primesIn {u v : ℝ} {p : ℕ} :
    p ∈ primesIn u v ↔ p.Prime ∧ u ≤ (p:ℝ) ∧ (p:ℝ) < v := by
  unfold primesIn
  rw [mem_filter, mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Nat.lt_ceil.mpr h.2.2, h⟩

/-- Primes below u. -/
noncomputable def primesBelow (u : ℝ) : Finset ℕ := primesIn 0 u

theorem primesBelow_primes (u : ℝ) : Legendre.Rough.primes (primesBelow u) :=
  fun _ hp => (mem_primesIn.mp hp).1

theorem rough_iff {m : ℕ} (hm : 0 < m) (u : ℝ) :
    Rough m u ↔ ∀ p ∈ primesBelow u, ¬ p ∣ m := by
  constructor
  · intro h p hp hd
    obtain ⟨hpr, -, hlt⟩ := mem_primesIn.mp hp
    have := h p (Nat.mem_primeFactors.mpr ⟨hpr, hd, hm.ne'⟩)
    linarith
  · intro h p hp
    obtain ⟨hpr, hd, -⟩ := Nat.mem_primeFactors.mp hp
    by_contra hc
    exact h p (mem_primesIn.mpr ⟨hpr, Nat.cast_nonneg _, lt_of_not_ge hc⟩) hd

/-- The root count: integers of (A, B] with no prime factor below u. -/
theorem sum_I (A B : ℕ) (u : ℝ) :
    ∑ m ∈ Ioc A B, I m u = ((Legendre.Rough.sift (primesBelow u) A B).card : ℝ) := by
  unfold Legendre.Rough.sift
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hm).1
  unfold I
  by_cases h : Rough m u
  · have h' := (rough_iff hm0 u).mp h
    rw [ite_eq_left h, ite_eq_left h']
    simp
  · have h' : ¬ ∀ p ∈ primesBelow u, ¬ p ∣ m := fun h' => h ((rough_iff hm0 u).mpr h')
    rw [ite_eq_right h, ite_eq_right h']
    simp

/-- Multiples of q in (A, B] are q times the integers of (A/q, B/q]. -/
theorem sum_multiples (A B q : ℕ) (hq : 0 < q) (g : ℕ → ℝ) :
    ∑ m ∈ (Ioc A B).filter (q ∣ ·), g (m / q) = ∑ r ∈ Ioc (A / q) (B / q), g r := by
  refine sum_nbij' (· / q) (q * ·) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm, ⟨r, rfl⟩⟩ := mem_filter.mp hm
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hm
    rw [Nat.mul_div_cancel_left _ hq]
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hq).mpr (by linarith [mul_comm q r]),
      (Nat.le_div_iff_mul_le hq).mpr (by linarith [mul_comm q r])⟩
  · intro r hr
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hr
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right q r⟩
    · have := (Nat.div_lt_iff_lt_mul hq).mp h1; linarith [mul_comm q r]
    · have := (Nat.le_div_iff_mul_le hq).mp h2; linarith [mul_comm q r]
  · intro m hm
    obtain ⟨-, ⟨r, rfl⟩⟩ := mem_filter.mp hm
    simp [Nat.mul_div_cancel_left _ hq]
  · intro r _
    simp [Nat.mul_div_cancel_left _ hq]
  · intro m _
    rfl

/-- Exchange the sum over integers with the sum over their prime factors in [u, v). -/
theorem sum_factors (A B : ℕ) (u v : ℝ) (g : ℕ → ℕ → ℝ) :
    ∑ m ∈ Ioc A B, ∑ q ∈ factorsBetween m u v, g q (m / q) =
      ∑ q ∈ primesIn u v, ∑ r ∈ Ioc (A / q) (B / q), g q r := by
  rw [sum_comm' (t' := primesIn u v) (s' := fun q => (Ioc A B).filter (q ∣ ·))]
  · refine sum_congr rfl fun q hq => ?_
    exact sum_multiples A B q (mem_primesIn.mp hq).1.pos (g q)
  · intro m q
    unfold factorsBetween
    rw [mem_filter, Nat.mem_primeFactors, mem_filter, mem_primesIn]
    constructor
    · rintro ⟨hm, ⟨hp, hd, -⟩, hu, hv⟩
      exact ⟨⟨hm, hd⟩, hp, hu, hv⟩
    · rintro ⟨⟨hm, hd⟩, hp, hu, hv⟩
      have hm0 : m ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hm).1).ne'
      exact ⟨hm, ⟨hp, hd, hm0⟩, hu, hv⟩

/-- **The ledger identity.** The weight `Hstar` summed over (A, B] is the root
count, plus the marked counts on the quotient intervals, minus the outer
charges, minus the bad-square penalties. -/
theorem sum_hstar (P : Params) (A B : ℕ) :
    ∑ m ∈ Ioc A B, P.Hstar m =
      P.W * ((Legendre.Rough.sift (primesBelow P.Z) A B).card : ℝ)
      + ∑ p ∈ primesIn P.z P.Z,
          P.w p * ((Legendre.Rough.sift (primesBelow P.Z) (A / p) (B / p)).card : ℝ)
      - ∑ q ∈ primesIn P.Z P.y, ∑ r ∈ Ioc (A / q) (B / q), P.charge r q
      - ∑ m ∈ Ioc A B, P.penalty m := by
  have h1 := sum_factors A B P.z P.Z (fun p r => P.w p * I r P.Z)
  have h2 := sum_factors A B P.Z P.y (fun q r => P.charge r q)
  simp only [Params.Hstar, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_I, h1, h2]

/-- The charges of one outer prime q over (A/q, B/q]: the unmarked count free
of the primes below the cut, plus the counts with one marked prime p below the
cut on (A/(q·p), B/(q·p)]. -/
theorem sum_charge (P : Params) (A B q : ℕ) :
    ∑ r ∈ Ioc (A / q) (B / q), P.charge r q =
      P.C q * ((Legendre.Rough.sift (primesBelow (P.cut q)) (A / q) (B / q)).card : ℝ)
      + ∑ p ∈ primesIn P.z (P.cut q),
          P.w p * ((Legendre.Rough.sift (primesBelow q) (A / (q * p)) (B / (q * p))).card : ℝ) := by
  unfold Params.charge
  rw [sum_add_distrib, ← mul_sum, sum_I,
    sum_factors (A / q) (B / q) P.z (P.cut q) (fun p r => P.w p * I r q)]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, sum_I, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

/-- **Shift-averaged detection.** If the weight `Hstar` summed over the S
translates (a+s, b+s] of an interval inside the square window is positive,
the window contains an integer with at most two prime factors. -/
theorem exists_of_shifts (P : Params) (h : P.Admissible) {n a b S : ℕ}
    (hlo : n^2 ≤ a) (hhi : b + S ≤ (n+1)^2) (hend : ((b + S : ℕ) : ℝ) ≤ P.D ^ P.g)
    (hpos : 0 < ∑ s ∈ range S, ∑ m ∈ Ioc (a + s) (b + s), P.Hstar m) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ ArithmeticFunction.cardFactors m ≤ 2 := by
  by_contra hn
  apply hpos.not_ge
  refine sum_nonpos fun s hs => sum_nonpos fun m hm => ?_
  obtain ⟨h1, h2⟩ := mem_Ioc.mp hm
  have hs' := mem_range.mp hs
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) h1
  have hx : ¬ ArithmeticFunction.cardFactors m ≤ 2 := fun hk => hn ⟨m, by omega, by omega, hk⟩
  have hlt : (m : ℝ) < P.D ^ P.g := lt_of_lt_of_le (by exact_mod_cast (by omega : m < b + S)) hend
  simpa [hx] using hstar_le P h hm0 hlt

end Legendre.P2.Greaves
