import Legendre.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # Exact cofactor decomposition

All sums in this file are finite and integer-valued.  No estimates or
asymptotic distribution hypotheses are used. The weight is the number of
distinct prime factors, not the number of factors with multiplicity.
Möbius inversion of this weight counts primes, not proper prime powers.

For any requested cofactor cutoff r and integer center c, set K = min(r, n/2).
The long part is indexed by divisors d with d*K ≤ n². The short part
only involves Möbius sums on the integer intervals
(n²/k, (n²+2n)/k] for k ≤ K. Centering at c=1 removes all terms
with cofactor a positive power of a prime; centering at zero removes k=1.
-/

namespace Legendre.Cofactor

open Finset Nat ArithmeticFunction

/-- The integers strictly between successive squares. -/
def window (n : ℕ) := Ioc (n ^ 2) (n ^ 2 + 2 * n)

/-- At each positive outer index, the inner range comes from integer division. -/
def band (n r : ℕ) := Ioc (n ^ 2 / r) ((n ^ 2 + 2 * n) / r)

/-- Number of primes in the interval. -/
def primeCount (n : ℕ) := ((window n).filter Nat.Prime).card

private def ind : ArithmeticFunction ℤ :=
  ⟨fun p => if p.Prime then 1 else 0, by simp [Nat.not_prime_zero]⟩

private theorem card_factors (k : ℕ) :
    (ind * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)) k =
      (k.primeFactors.card : ℤ) := by
  rw [coe_mul_zeta_apply]
  have h : k.divisors.filter Nat.Prime = k.primeFactors := by
    ext p
    simp only [mem_filter, mem_divisors, mem_primeFactors]
    exact and_comm
  change (∑ p ∈ k.divisors, if p.Prime then (1 : ℤ) else 0) = _
  rw [sum_boole, h]

/-- Möbius inversion of the distinct-factor count, with an arbitrary centering. -/
private theorem prime_indicator (m : ℕ) (hm : 1 < m) (c : ℤ) :
    (∑ a ∈ m.divisorsAntidiagonal, moebius a.1 * ((a.2.primeFactors.card : ℤ) - c)) =
      if m.Prime then 1 else 0 := by
  have inv : (∑ a ∈ m.divisorsAntidiagonal,
      moebius a.1 * (a.2.primeFactors.card : ℤ)) = ind m := by
    simp_rw [← card_factors]
    rw [← ArithmeticFunction.mul_apply, mul_comm ind, ← mul_assoc, moebius_mul_coe_zeta,
      one_mul]
  have z : (∑ a ∈ m.divisorsAntidiagonal, moebius a.1) = 0 := by
    rw [Nat.sum_divisorsAntidiagonal (fun d _ => moebius d),
      ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply, ite_eq_right (by omega)]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, inv, ← Finset.sum_mul, z, zero_mul, sub_zero]
  rfl

private def pairs (n : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (window n).sigma fun m => m.divisorsAntidiagonal

private def box (n r : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 r).sigma (band n)

private theorem mem_pairs {n m d k : ℕ} :
    (⟨m,(d,k)⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ pairs n ↔
      n ^ 2 < m ∧ m ≤ n ^ 2 + 2 * n ∧ d * k = m := by
  simp only [pairs, window, mem_sigma, mem_Ioc, Nat.mem_divisorsAntidiagonal]
  omega

private theorem mem_box {n r d k : ℕ} :
    (⟨d,k⟩ : Σ _ : ℕ, ℕ) ∈ box n r ↔
      1 ≤ d ∧ d ≤ r ∧ n ^ 2 < d * k ∧ d * k ≤ n ^ 2 + 2 * n := by
  simp only [box, mem_sigma, mem_Icc, band, mem_Ioc]
  by_cases hd : 0 < d
  · rw [Nat.div_lt_iff_lt_mul hd, Nat.le_div_iff_mul_le hd, Nat.mul_comm k d]
    omega
  · omega

/-- A requested cutoff is capped at half the square index. -/
def cutoff (n r : ℕ) := min r (n / 2)

/-- The complementary divisor cutoff, including the zero-cutoff convention. -/
def divisorCut (n K : ℕ) := if K = 0 then n ^ 2 + 2 * n else n ^ 2 / K

private theorem partition {n d k K : ℕ} (hK : 2 * K ≤ n)
    (lo : n ^ 2 < d * k) (hi : d * k ≤ n ^ 2 + 2 * n) :
    d ≤ divisorCut n K ↔ ¬ k ≤ K := by
  have hd : 0 < d := Nat.pos_of_mul_pos_right (by omega : 0 < d * k)
  have hk : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < d * k)
  by_cases h : K = 0
  · rw [divisorCut, ite_eq_left h]
    have := Nat.le_mul_of_pos_right d hk
    omega
  rw [divisorCut, ite_eq_right h, Nat.le_div_iff_mul_le (by omega : 0 < K)]
  constructor
  · intro hdk hle
    exact (Nat.not_lt.mpr ((Nat.mul_le_mul_left d hle).trans hdk)) lo
  · intro hkl
    by_contra hgt
    have hl : 2 * n ≤ d := by
      by_contra he
      have j : d * K ≤ n ^ 2 := by
        calc
          d * K ≤ 2 * n * K := Nat.mul_le_mul_right _ (by omega)
          _ = n * (2 * K) := by rw [Nat.mul_comm 2 n, Nat.mul_assoc]
          _ ≤ n ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left n hK
      exact hgt j
    have ht := Nat.mul_le_mul_left d (show K + 1 ≤ k by omega)
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega

private theorem long_box_sum (n K : ℕ) (hK : 2 * K ≤ n) (w : ℕ → ℕ → ℤ) :
    (∑ a ∈ box n (divisorCut n K), w a.1 a.2) =
      ∑ b ∈ pairs n with ¬ b.2.2 ≤ K, w b.2.1 b.2.2 := by
  refine Finset.sum_bij'
    (fun a _ => ⟨a.1 * a.2, (a.1,a.2)⟩)
    (fun b _ => ⟨b.2.1,b.2.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,k⟩ ha
    obtain ⟨_,hcut,lo,hi⟩ := mem_box.mp ha
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨lo,hi,rfl⟩, (partition hK lo hi).mp hcut⟩
  · rintro ⟨m,d,k⟩ hb
    obtain ⟨hm,hk⟩ := mem_filter.mp hb
    obtain ⟨lo,hi,rfl⟩ := mem_pairs.mp hm
    have hd := Nat.pos_of_mul_pos_right (by omega : 0 < d * k)
    exact mem_box.mpr ⟨hd,(partition hK lo hi).mpr hk,lo,hi⟩
  · intro a _; rfl
  · rintro ⟨m,d,k⟩ hb
    obtain ⟨_,_,rfl⟩ := mem_pairs.mp (mem_filter.mp hb).1
    rfl
  · intro a _; rfl

private theorem short_box_sum (n K : ℕ) (w : ℕ → ℕ → ℤ) :
    (∑ a ∈ box n K, w a.2 a.1) =
      ∑ b ∈ pairs n with b.2.2 ≤ K, w b.2.1 b.2.2 := by
  refine Finset.sum_bij'
    (fun a _ => ⟨a.2 * a.1, (a.2,a.1)⟩)
    (fun b _ => ⟨b.2.2,b.2.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k,d⟩ ha
    obtain ⟨_,hcut,lo,hi⟩ := mem_box.mp ha
    rw [Nat.mul_comm k d] at lo hi
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨lo,hi,rfl⟩,hcut⟩
  · rintro ⟨m,d,k⟩ hb
    obtain ⟨hm,hk⟩ := mem_filter.mp hb
    obtain ⟨lo,hi,rfl⟩ := mem_pairs.mp hm
    rw [Nat.mul_comm d k] at lo hi
    have hk' := Nat.pos_of_mul_pos_right (by omega : 0 < k * d)
    exact mem_box.mpr ⟨hk',hk,lo,hi⟩
  · intro a _; rfl
  · rintro ⟨m,d,k⟩ hb
    obtain ⟨_,_,rfl⟩ := mem_pairs.mp (mem_filter.mp hb).1
    rfl
  · intro a _; rfl

private def weight (c : ℤ) (d k : ℕ) : ℤ :=
  moebius d * ((k.primeFactors.card : ℤ) - c)

private theorem full_sum (n : ℕ) (c : ℤ) :
    (∑ a ∈ pairs n, weight c a.2.1 a.2.2) = (primeCount n : ℤ) := by
  unfold pairs
  rw [Finset.sum_sigma]
  unfold primeCount
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl ?_
  intro m hm
  obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hm
  have hm' : 1 < m := by
    by_cases h : n = 0
    · subst n; simp at lo hi; omega
    · have hpos : 0 < n ^ 2 := Nat.pow_pos (by omega : 0 < n)
      omega
  exact prime_indicator m hm' c

/-- Long cofactor contribution, indexed first by the Möbius divisor. -/
def longPart (n r : ℕ) (c : ℤ) : ℤ :=
  ∑ d ∈ Icc 1 (divisorCut n (cutoff n r)),
    moebius d * ∑ k ∈ band n d, ((k.primeFactors.card : ℤ) - c)

/-- Short cofactor contribution, indexed by k ≤ min r ⌊n/2⌋. -/
def shortPart (n r : ℕ) (c : ℤ) : ℤ :=
  ∑ k ∈ Icc 1 (cutoff n r),
    (c - (k.primeFactors.card : ℤ)) * ∑ d ∈ band n k, moebius d

/-- Exact prime-counting formula. The center and requested cutoff are arbitrary. -/
theorem primeCount_eq (n r : ℕ) (c : ℤ) :
    (primeCount n : ℤ) = longPart n r c - shortPart n r c := by
  let K := cutoff n r
  have hK : 2 * K ≤ n := by unfold K cutoff; omega
  have h₁ : longPart n r c =
      ∑ a ∈ box n (divisorCut n K), weight c a.1 a.2 := by
    unfold box
    rw [Finset.sum_sigma]
    unfold longPart
    simp only [Finset.mul_sum, weight, K]
  have h₂ : -shortPart n r c =
      ∑ a ∈ box n K, weight c a.2 a.1 := by
    unfold box
    rw [Finset.sum_sigma]
    unfold shortPart
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [← neg_mul, neg_sub, mul_comm, Finset.sum_mul]
    rfl
  rw [sub_eq_add_neg, h₁, h₂, long_box_sum n K hK (weight c),
      short_box_sum n K (weight c), add_comm,
      Finset.sum_filter_add_sum_filter_not, full_sum]

/-- The arithmetic criterion is equivalent to the original strict interval. -/
theorem holdsAt_iff (n r : ℕ) (c : ℤ) :
    HoldsAt n ↔ shortPart n r c < longPart n r c := by
  rw [← sub_pos, ← primeCount_eq, Int.natCast_pos, primeCount, Finset.card_pos]
  unfold HoldsAt window
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_Ioc]
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  constructor
  · rintro ⟨p,hp,lo,hi⟩
    exact ⟨p,⟨lo,by omega⟩,hp⟩
  · rintro ⟨p,⟨lo,hi⟩,hp⟩
    exact ⟨p,hp,lo,by omega⟩

/-- Strict positivity for every square window is sufficient and necessary,
even with a different choice of center and cofactor cutoff for each index. -/
theorem conjecture_iff (r : ℕ → ℕ) (c : ℕ → ℤ) :
    Conjecture ↔ ∀ n : ℕ, 1 ≤ n → shortPart n (r n) (c n) < longPart n (r n) (c n) := by
  exact forall_congr' fun n => forall_congr' fun _ => holdsAt_iff n (r n) (c n)

end Legendre.Cofactor
