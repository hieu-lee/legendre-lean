import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shared finite sieve infrastructure

The elementary one-prime decomposition scales a rational reference
length exactly after division by a sieve prime. The same setup supports
the continuous precision bound in Legendre.Sharp and the signed estimates
in Legendre.LinearSieve. All calculations here are finite.
-/

open Finset
namespace Legendre.Rough

/-- Numbers in the half-open interval (a,b] avoiding every prime from S. -/
def sift (S : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  (Ioc a b).filter (fun m => ∀ p ∈ S, ¬p ∣ m)

/-- The density of the surviving residue classes. -/
def density (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 - 1 / (p : ℚ))

def primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

theorem density_pos {S : Finset ℕ} (hS : primes S) : 0 < density S := by
  refine prod_pos fun p hp => sub_pos.mpr ?_
  have h : (1 : ℚ) < p := by exact_mod_cast (hS p hp).one_lt
  exact ((div_lt_iff₀ (zero_lt_one.trans h)).mpr (by simpa using h))

private theorem density_le_one {S : Finset ℕ} (hS : primes S) : density S ≤ 1 := by
  apply prod_le_one₀
  · intro p hp
    have h : (1 : ℚ) < p := by exact_mod_cast (hS p hp).one_lt
    exact (sub_pos.mpr ((div_lt_iff₀ (zero_lt_one.trans h)).mpr (by simpa using h))).le
  · intro p _
    apply sub_le_self
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem density_insert {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) :
    density (insert p S) = (1 - 1 / (p : ℚ)) * density S := by
  simp only [density, prod_insert hp]

theorem density_lower {S : Finset ℕ} (hS : primes S) :
    1 ≤ 2 ^ S.card * density S := by
  induction S using Finset.induction_on with
  | empty => simp [density]
  | @insert p S hp ih =>
    have h : (2 : ℚ) ≤ p := by exact_mod_cast (hS p (mem_insert_self _ _)).two_le
    have hS' : primes S := fun q hq => hS q (mem_insert_of_mem hq)
    have h1 : (1 : ℚ) ≤ 2 * (1 - 1 / (p : ℚ)) := by
      have hh : (1 : ℚ) / p ≤ 1 / 2 := by gcongr
      linarith
    rw [card_insert_of_notMem hp, pow_succ, density_insert hp]
    have h2 := mul_le_mul (ih hS') h1 (by norm_num) (le_trans zero_le_one (ih hS'))
    linarith

theorem sift_mono {S T : Finset ℕ} (h : T ⊆ S) (a b : ℕ) :
    (sift S a b).card ≤ (sift T a b).card := by
  apply card_le_card
  intro m hm
  obtain ⟨h1,h2⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨h1, fun p hp => h2 p (h hp)⟩

theorem sift_insert {S : Finset ℕ} {p : ℕ} (hS : primes S)
    (hpp : Nat.Prime p) (hp : p ∉ S) (a b : ℕ) :
    (sift (insert p S) a b).card + (sift S (a / p) (b / p)).card = (sift S a b).card := by
  have E : sift (insert p S) a b = (sift S a b).filter (fun m => ¬p ∣ m) := by
    ext m
    simp only [sift, mem_filter, forall_mem_insert]
    exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩, fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
  have D : (sift S (a / p) (b / p)).card = ((sift S a b).filter (p ∣ ·)).card := by
    refine card_bij (fun k _ => k * p) ?_ ?_ ?_
    · intro k hk
      obtain ⟨⟨lo,hi⟩,h⟩ : (a / p < k ∧ k ≤ b / p) ∧ ∀ q ∈ S, ¬q ∣ k := by
        simpa only [sift, mem_filter, mem_Ioc] using hk
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hpp.pos).mp lo,
        (Nat.le_div_iff_mul_le hpp.pos).mp hi⟩, ?_⟩, dvd_mul_left _ _⟩
      intro q hq hdiv
      rcases (hS q hq).dvd_mul.mp hdiv with h1|h1
      · exact h q hq h1
      · exact hp ((Nat.prime_dvd_prime_iff_eq (hS q hq) hpp).mp h1 ▸ hq)
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hpp.pos he
    · intro m hm
      obtain ⟨⟨hm,havoid⟩,hd⟩ : (m ∈ Ioc a b ∧ ∀ q ∈ S, ¬q ∣ m) ∧ p ∣ m := by
        simpa only [sift, mem_filter] using hm
      obtain ⟨k,rfl⟩ := hd
      rw [mul_comm] at hm havoid ⊢
      refine ⟨k, mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hpp.pos).mpr (mem_Ioc.mp hm).1,
        (Nat.le_div_iff_mul_le hpp.pos).mpr (mem_Ioc.mp hm).2⟩,
        fun q hq hd => havoid q hq (dvd_mul_of_dvd_left hd p)⟩, rfl⟩
  rw [E, D, add_comm]
  exact card_filter_add_card_filter_not _

/-- A reference width within one of the interval length. This formulation
allows exact scaling under division by a sieve prime. -/
def aligned (a b : ℕ) (x : ℚ) : Prop := a ≤ b ∧ |(b : ℚ) - a - x| ≤ 1

theorem aligned_add (a x : ℕ) : aligned a (a+x) x := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  push_cast
  ring_nf
  norm_num

theorem aligned_square (n : ℕ) : aligned (n^2) (n^2+2*n) (2*(n:ℚ)) := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using aligned_add (n^2) (2*n)

theorem aligned_div {a b p : ℕ} {x : ℚ} (h : aligned a b x) (hp : 0 < p) :
    aligned (a / p) (b / p) (x / p) := by
  refine ⟨Nat.div_le_div_right h.1, ?_⟩
  have h1 : (a / p : ℕ) * (p : ℚ) ≤ a := by exact_mod_cast Nat.div_mul_le_self a p
  have h2 : (b / p : ℕ) * (p : ℚ) ≤ b := by exact_mod_cast Nat.div_mul_le_self b p
  have h3 : (a : ℚ) + 1 ≤ (a / p : ℕ) * (p : ℚ) + p := by exact_mod_cast Nat.lt_div_mul_add hp
  have h4 : (b : ℚ) + 1 ≤ (b / p : ℕ) * (p : ℚ) + p := by exact_mod_cast Nat.lt_div_mul_add hp
  have h5 : (0 : ℚ) < p := by exact_mod_cast hp
  have h6 := abs_le.mp h.2
  rw [abs_le]
  constructor <;> field_simp <;> linarith

def error (S : Finset ℕ) (a b : ℕ) (x : ℚ) : ℚ :=
  |((sift S a b).card : ℚ) - x * density S|

theorem error_insert {S : Finset ℕ} {p : ℕ} (hS : primes S)
    (hpp : Nat.Prime p) (hp : p ∉ S) (a b : ℕ) (x : ℚ) :
    error (insert p S) a b x ≤ error S a b x + error S (a / p) (b / p) (x / p) := by
  unfold error
  rw [density_insert hp]
  have h : ((sift (insert p S) a b).card : ℚ) + (sift S (a / p) (b / p)).card =
      (sift S a b).card := by exact_mod_cast sift_insert hS hpp hp a b
  rw [← h]
  refine le_trans (le_of_eq ?_) (abs_sub _ _)
  congr 1
  ring

theorem error_crude {S : Finset ℕ} (hS : primes S)
    {a b : ℕ} {x : ℚ} (h : aligned a b x) : error S a b x ≤ 2 ^ S.card := by
  induction S using Finset.induction_on generalizing a b x with
  | empty =>
    simpa only [error, sift, density, notMem_empty, false_implies, implies_true, filter_true,
      Nat.card_Ioc, Nat.cast_sub h.1, prod_empty, mul_one, card_empty, pow_zero] using h.2
  | @insert p S hp ih =>
    have hS' : primes S := fun q hq => hS q (mem_insert_of_mem hq)
    have hpp := hS p (mem_insert_self _ _)
    rw [card_insert_of_notMem hp, pow_succ]
    exact (error_insert hS' hpp hp a b x).trans (by
      linarith [ih hS' h, ih hS' (aligned_div h hpp.pos)])

theorem union_bound {S : Finset ℕ} (hS : primes S) :
    1 - (∑ p ∈ S, 1 / (p : ℚ)) ≤ density S := by
  induction S using Finset.induction_on with
  | empty => simp [density]
  | @insert p S hp ih =>
    have hS' : primes S := fun q hq => hS q (mem_insert_of_mem hq)
    rw [sum_insert hp, density_insert hp]
    have h1 := mul_le_mul_of_nonneg_left (density_le_one hS')
      (div_nonneg (by norm_num : (0:ℚ) ≤ 1) (Nat.cast_nonneg p))
    linarith [ih hS']

/-- Prime divisors excluded through a given threshold. -/
def through (z : ℕ) := (Ioc 0 z).filter Nat.Prime

private theorem through_primes (z : ℕ) : primes (through z) :=
  fun _ hp => (mem_filter.mp hp).2

private theorem through_step (z : ℕ) :
    through (z+1) = if Nat.Prime (z+1) then insert (z+1) (through z) else through z := by
  have he : Ioc 0 (z+1) = insert (z+1) (Ioc 0 z) := by
    ext p
    simp only [mem_Ioc, mem_insert]
    omega
  unfold through
  rw [he, filter_insert]

/-- The size-adjusted local density is nondecreasing. -/
theorem density_growth {a z : ℕ} (hz : a ≤ z) :
    (a:ℚ) * density (through a) ≤ (z:ℚ) * density (through z) := by
  induction z, hz using Nat.le_induction with
  | base => exact le_rfl
  | succ z hz ih =>
    rw [through_step, Nat.cast_add, Nat.cast_one]
    split_ifs with hp
    · have hne : z+1 ∉ through z := by simp [through]
      rw [density_insert hne, Nat.cast_add, Nat.cast_one, ← mul_assoc]
      have h : ((z:ℚ)+1) * (1 - 1 / ((z:ℚ)+1)) = z := by field_simp; ring
      rw [h]
      exact ih
    · linarith [density_pos (through_primes z)]

theorem density_four {z : ℕ} (hz : 32 ≤ z) :
    4 ≤ (z:ℚ) * density (through z) :=
  le_trans (by decide +kernel : (4:ℚ) ≤ (32:ℚ) * density (through 32)) (density_growth hz)

theorem density_subset {S T : Finset ℕ} (ht : primes T) (h : S ⊆ T) :
    density T ≤ density S := by
  have he : density (T \ S) * density S = density T := prod_sdiff h
  have h1 : primes (T \ S) := fun p hp => ht p (mem_sdiff.mp hp).1
  have h2 : primes S := fun p hp => ht p (h hp)
  rw [← he]
  exact mul_le_of_le_one_left (density_pos h2).le (density_le_one h1)

/-- Dividing sifted multiples by p embeds them in the shorter sifted interval. -/
theorem quotient_card {a x z p : ℕ} (hp : 0 < p) :
    ((sift (through z) a (a+x)).filter (p ∣ ·)).card ≤
      (sift (through z) (a/p) ((a+x)/p)).card := by
  refine card_le_card_of_injOn (fun m => m / p) ?_ ?_
  · intro m hm
    rw [mem_coe] at hm
    obtain ⟨hl,hd⟩ := mem_filter.mp hm
    obtain ⟨hb,hq⟩ := mem_filter.mp hl
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hb
    have e := Nat.div_mul_cancel hd
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by rwa [e]),
      (Nat.le_div_iff_mul_le hp).mpr (by rwa [e])⟩, ?_⟩
    intro q hq' hd'
    exact hq q hq' (e ▸ dvd_mul_of_dvd_left hd' p)
  · intro m hm m' hm' heq
    rw [mem_coe] at hm hm'
    change m / p = m' / p at heq
    exact (Nat.div_mul_cancel (mem_filter.mp hm).2).symm.trans
      ((congrArg (· * p) heq).trans (Nat.div_mul_cancel (mem_filter.mp hm').2))

end Legendre.Rough
