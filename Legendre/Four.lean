import Legendre.AdaptiveClass

/-!
# Many squarefree four-almost-primes with large least prime factor

The signed sieve is already positive at 83/40. On a segment containing
x terms of a reduced class, use a level just above n^(31/65). Even when
x is only n^(99/100), this leaves a strict margin for the fixed overhead.
Charge square divisors at a coarser scale, using a single cofactor
projection for the whole square window.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough Legendre.Repeated

/-- Labels in the specified class with at most four prime factors (counted
with multiplicity) and no prime factor as small as n^(31/65). -/
def four (n a x q r : ℕ) :=
  (Ioc a (a+x*q)).filter fun m =>
    m ≡ r [MOD q] ∧ Squarefree m ∧ n^31 < m.minFac^65 ∧ m.primeFactorsList.length ≤ 4

private theorem scale {j : ℕ} (hj : 24 ≤ j) : 4000*(8*j+7) ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

private theorem width {n x t : ℕ} (ht : 10000000000 ≤ t)
    (hlo : 2^t ≤ n) (hhi : n < 2^(t+1)) (hx : n^99 ≤ x^100) :
    let k := (31*(t+1)+64)/65
    2 ^ (1000000 + k*166/80 + k/1000000) ≤ x ∧ n ≤ x * 2^(t/8) := by
  intro k
  have hh : (2^t)^99 ≤ x^100 := (Nat.pow_le_pow_left hlo _).trans hx
  rw [← Nat.pow_mul] at hh
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp
    rw [← Nat.pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold k; omega)).trans hh
  · apply (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp
    rw [mul_pow,← Nat.pow_mul]
    refine (Nat.pow_le_pow_left hhi.le _).trans ?_
    rw [← Nat.pow_mul]
    refine le_trans ?_ (Nat.mul_le_mul_right _ hh)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

private theorem loss {t n x : ℕ} (ht : 10000000000 ≤ t)
    (hlo : 2^t ≤ n) (hrel : n ≤ x * 2^(t/8)) :
    1000 * t * (hits n (2^(2*(t/8))) n).card ≤ x := by
  let j := t/8
  let z := 2^(2*j)
  have hz : 0 < z := by unfold z; positivity
  have hsmall : z^3 ≤ n := by
    unfold z
    rw [← Nat.pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold j; omega)).trans hlo
  have hlarge : 4000*t ≤ 2^j :=
    (Nat.mul_le_mul_left 4000 (by unfold j; omega)).trans (scale (by unfold j; omega))
  have hr : z * (hits n z n).card ≤ 4*n := by
    have := joint_bound n z hz
    omega
  apply Nat.le_of_mul_le_mul_left _ hz
  change z * (1000*t*(hits n z n).card) ≤ z*x
  calc
    _ = 1000*t * (z*(hits n z n).card) := by ring
    _ ≤ 1000*t * (4*n) := Nat.mul_le_mul_left _ hr
    _ = 4000*t*n := by ring
    _ ≤ 2^j * (x*2^j) := Nat.mul_le_mul hlarge hrel
    _ = z*x := by unfold z; rw [two_mul,pow_add]; ring

private theorem properties {n t k m : ℕ} (ht : 10000000000 ≤ t)
    (hk : k = (31*(t+1)+64)/65) (hn : 1 ≤ n) (hhi : n < 2^(t+1))
    (hlo : n^2 < m) (hm : m ≤ n^2+2*n) (h : ∀ p ∈ through (2^k), ¬p ∣ m) :
    n^31 < m.minFac^65 ∧ m.primeFactorsList.length ≤ 4 := by
  have hprime (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : 2^k < p := by
    by_contra! hle
    exact h p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hle⟩,hp⟩) hd
  have hmin := hprime _ (Nat.minFac_prime (by nlinarith : m ≠ 1)) (Nat.minFac_dvd m)
  constructor
  · refine (Nat.pow_lt_pow_left hhi (by decide : 31 ≠ 0)).trans_le ?_
    refine le_trans ?_ (Nat.pow_le_pow_left hmin.le 65)
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hl := List.pow_length_le_prod m.primeFactorsList (2^k) (fun p h =>
      (hprime p (Nat.prime_of_mem_primeFactorsList h) (Nat.dvd_of_mem_primeFactorsList h)).le)
    rw [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at hl
    have hu : m < (n+1)^2 := by nlinarith
    have he : (2^k)^m.primeFactorsList.length < (2^k)^5 := by
      refine (hl.trans_lt hu).trans_le ((Nat.pow_le_pow_left hhi 2).trans ?_)
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hbase : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
    exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ hbase).mp he)

private theorem main_term {x k t c : ℕ} (hk : 1000000000 ≤ k) (ht : 100*k ≤ 48*t)
    (hc : (1-coarseFee true 83)*((x:ℚ)*density (through (2^k))) ≤ c) :
    100*x ≤ 590*t*c := by
  have hd := Mertens.euler_lower (k := k) (by omega)
  have hh : 103/1000 ≤ 1 - coarseFee true 83 := by decide +kernel
  have hs : primes (through (2^k)) := fun _ h => (mem_filter.mp h).2
  have hm := (mul_le_mul_of_nonneg_right hh
    (mul_nonneg (Nat.cast_nonneg x) (density_pos hs).le)).trans hc
  have hx : 100*(x:ℚ) ≤ 1227*k*c := by
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℚ) x),
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℚ) k), Nat.cast_nonneg (α := ℚ) x]
  exact le_trans (by exact_mod_cast hx : 100*x ≤ 1227*k*c) (Nat.mul_le_mul_right _ (by omega))

/-- For floor(log₂ n) ≥ 10¹⁰, in *every* segment of x
terms of a reduced class with x^100 ≥ n^99, the count is at least
x / (6 floor(log₂ n)). The estimate is uniform in the step and residue. -/
theorem many_squarefree_four (n a x q r : ℕ) (ht : 10000000000 ≤ Nat.log 2 n) :
    n^2 ≤ a → a+x*q ≤ n^2+2*n → n^99 ≤ x^100 → 0 < q → Nat.Coprime r q →
    x ≤ 6 * Nat.log 2 n * (four n a x q r).card := by
  have h := fine_profile
  intro hlo hhi hx hq hr
  let t := Nat.log 2 n
  let k := (31*(t+1)+64)/65
  let z := 2^(2*(t/8))
  have hn' : 1 ≤ n := le_trans (by omega : 1 ≤ Nat.log 2 n) (Nat.log_le_self 2 n)
  have hk : 1000000000 ≤ k := by unfold k; omega
  have hl : 2^t ≤ n := Nat.pow_log_le_self _ (by omega)
  have hu : n < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  obtain ⟨hclock,hrel⟩ := width ht hl hu hx
  have hy : 2^(1000000 + k*166/80 + k/1000000) ≤ x := hclock
  have hcost : sieveCost k (4*166) ≤ 1000000 + k*166/80 + k/1000000 := by
    have := log_tiny k
    unfold sieveCost
    omega
  have hqa : q ≤ a := by
    have hxl : 2 ≤ x := (one_lt_pow₀ (by decide : 1 < (2:ℕ))
      (show 1000000+k*166/80+k/1000000 ≠ 0 by omega)).trans_le hy
    have := Nat.mul_le_mul_right q hxl
    have := Nat.le_self_pow (by decide : 2 ≠ 0) n
    omega
  obtain ⟨b,f,hf,hs⟩ := progression_lift x r (2^k) hq hqa hr
  let S := through (2^k)
  let A := sift S b (b+x)
  have hA : 100*x ≤ 590*t*A.card := by
    have he := aligned_add b x
    have hS : ∀ p ∈ S, p.Prime ∧ p ≤ 2^k := fun p hp =>
      ⟨(mem_filter.mp hp).2,(mem_Ioc.mp (mem_filter.mp hp).1).2⟩
    exact main_term hk (by unfold k; omega)
      (h k (by omega) (4*166) _ _ _ (by decide) he
        (by exact_mod_cast (Nat.pow_le_pow_right (by decide) hcost).trans hy) S hS).1
  have hcard : (A.image f).card = A.card := by
    refine card_image_of_injOn ?_
    intro u hu v hv
    exact hf (mem_coe.mpr (mem_filter.mp (mem_coe.mp hu)).1)
      (mem_coe.mpr (mem_filter.mp (mem_coe.mp hv)).1)
  have hcover : A.image f ⊆ four n a x q r ∪ (hits n z n).image reconstruct := by
    intro m hm
    obtain ⟨u,hmem,rfl⟩ := mem_image.mp hm
    obtain ⟨hi,hrough⟩ := mem_filter.mp hmem
    obtain ⟨hu',hmod,hdiv⟩ := hs u hi
    have hrough' : ∀ p ∈ S, ¬p ∣ f u := fun p hp hd =>
      hrough p hp (hdiv p (mem_filter.mp hp).2 (mem_Ioc.mp (mem_filter.mp hp).1).2 hd)
    have h₁ := hlo.trans_lt (mem_Ioc.mp hu').1
    have h₂ := (mem_Ioc.mp hu').2.trans hhi
    by_cases hsq : Squarefree (f u)
    · exact mem_union_left _ (mem_filter.mpr ⟨hu',hmod,hsq,
        properties (by omega : 10000000000 ≤ t) (k := k) rfl hn' hu h₁ h₂ hrough'⟩)
    · have hsmall : z ≤ 2^k := Nat.pow_le_pow_right (by decide) (by unfold k; omega)
      have hm : f u ∈ sift (through z) (n^2) (n^2+2*n) := by
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂⟩, ?_⟩
        intro p hp
        obtain ⟨hh,hp⟩ := mem_filter.mp hp
        obtain ⟨hl,hu⟩ := mem_Ioc.mp hh
        exact hrough' p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans hsmall⟩,hp⟩)
      exact mem_union_right _ ((mem_union.mp (lost_covered n z hm)).resolve_left
        (fun hh => hsq (mem_filter.mp hh).2))
  have hc := (card_le_card hcover).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [hcard] at hc
  have hb : 1000*t*(hits n z n).card ≤ x := loss (by omega) hl hrel
  change x ≤ 6*t*(four n a x q r).card
  linarith only [hA, Nat.mul_le_mul_left (590*t) hc, hb, Nat.zero_le x]

end Legendre.LinearSieve
