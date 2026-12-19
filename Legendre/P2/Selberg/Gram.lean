import Legendre.P2.Selberg.Moment
import Legendre.P2.Gram.FullGram

/-!
# Gram sums on restricted supports

The Selberg square of the outer primes lives on the squarefree d < R whose
primes lie below z (`support R z`). Its Gram sum G(R, z) = Σ 1/φ(d) loses
against the full sum G(R) = G(R, R) only the d with a prime factor p ≥ z;
writing d = p·e with e < R/p bounds the mass of the multiples of p by
G(R/p, z)/(p − 1) (`gram_multiples`), so the loss is at most G(R/p)/(p − 1) for
each such prime (`gram_restricted`). The full sum satisfies
log R + 1.332 − 12·R^{−1/3} ≤ G(R) ≤ log R + 1.48 (`gram_bounds`, from the
ported `Legendre.P2.Gram.full_gram`). The same mass bounds the Selberg weight
at a prime: 1 − p/(p − 1) · G(R/p, z)/G(R, z) ≤ 1 + λ_p ≤ 1
(`one_add_weight_prime`), which prices the marked primes of the outer squares.
-/

open Finset

namespace Legendre.P2.Selberg

/-- The squarefree d < R whose prime factors all lie below z. -/
noncomputable def support (R z : ℝ) : Finset ℕ :=
  (range ⌈R⌉₊).filter fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) < z

theorem mem_support {R z : ℝ} {d : ℕ} :
    d ∈ support R z ↔ (d : ℝ) < R ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) < z := by
  unfold support
  rw [mem_filter, mem_range, Nat.lt_ceil]

theorem support_one_mem {R z : ℝ} (hR : 1 < R) : 1 ∈ support R z :=
  mem_support.mpr ⟨by exact_mod_cast hR, squarefree_one, by simp⟩

theorem support_squarefree {R z : ℝ} : ∀ k ∈ support R z, Squarefree k :=
  fun _ hk => (mem_support.mp hk).2.1

theorem support_closed {R z : ℝ} : ∀ k ∈ support R z, ∀ d, d ∣ k → d ∈ support R z := by
  intro k hk d hd
  obtain ⟨hR, hsq, hz⟩ := mem_support.mp hk
  have hk0 := hsq.ne_zero
  have hdk : (d : ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd
  refine mem_support.mpr ⟨lt_of_le_of_lt hdk hR, hsq.squarefree_of_dvd hd, fun p hp => hz p ?_⟩
  exact Nat.primeFactors_mono hd hk0 hp

/-- Every prime factor of a member of the support lies below the cut. -/
theorem support_primes {R z : ℝ} : ∀ k ∈ support R z, ∀ r ∈ k.primeFactors, (r : ℝ) < z :=
  fun _ hk => (mem_support.mp hk).2.2

/-- Lowering the cut shrinks the support. -/
theorem support_mono {R z z' : ℝ} (h : z ≤ z') : support R z ⊆ support R z' := fun d hd => by
  obtain ⟨hR, hsq, hz⟩ := mem_support.mp hd
  exact mem_support.mpr ⟨hR, hsq, fun p hp => lt_of_lt_of_le (hz p hp) h⟩

/-- A cut at or above R restricts nothing. -/
theorem support_cut {R z : ℝ} (h : R ≤ z) : support R z = support R R := by
  refine subset_antisymm (fun d hd => ?_) (support_mono h)
  obtain ⟨hR, hsq, -⟩ := mem_support.mp hd
  refine mem_support.mpr ⟨hR, hsq, fun p hp => lt_of_le_of_lt ?_ hR⟩
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)

/-- Every support lies in the unrestricted one. -/
theorem support_subset (R z : ℝ) : support R z ⊆ support R R :=
  (support_mono (le_max_left z R)).trans (support_cut (le_max_right z R)).subset

/-- The multiples of a prime p in the support are p times the members of the
support below R/p that p does not divide, so their Gram mass is at most
G(R/p, z)/(p − 1). -/
theorem gram_multiples {R z : ℝ} {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ support R z with p ∣ d, 1 / (d.totient : ℝ) ≤
      gram (support (R / p) z) / (p - 1 : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have := hp.two_le; rw [sub_pos]; exact_mod_cast (by omega : 1 < p)
  unfold gram
  rw [sum_div]
  -- reindex d = p·e
  have himage : (support R z).filter (p ∣ ·) ⊆ ((support (R / p) z).filter (¬ p ∣ ·)).image
      (p * ·) := by
    intro d hd
    obtain ⟨hdm, e, rfl⟩ := mem_filter.mp hd
    obtain ⟨hR, hsq, hz⟩ := mem_support.mp hdm
    have hcop : Nat.Coprime p e := Nat.coprime_of_squarefree_mul hsq
    have hpe : ¬ p ∣ e := fun h => hp.one_lt.ne'
      (Nat.Coprime.eq_one_of_dvd hcop h)
    refine mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_support.mpr ⟨?_, Squarefree.of_mul_right hsq,
      fun r hr => hz r (Nat.primeFactors_mono (Nat.dvd_mul_left e p) hsq.ne_zero hr)⟩, hpe⟩, rfl⟩
    rw [lt_div_iff₀ hp0]; push_cast at hR; linarith
  calc ∑ d ∈ support R z with p ∣ d, 1 / (d.totient : ℝ)
      ≤ ∑ d ∈ ((support (R / p) z).filter (¬ p ∣ ·)).image (p * ·),
          1 / (d.totient : ℝ) := sum_le_sum_of_subset_of_nonneg himage fun _ _ _ => by positivity
    _ = ∑ e ∈ (support (R / p) z).filter (¬ p ∣ ·), 1 / ((p * e).totient : ℝ) :=
        sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
    _ = ∑ e ∈ (support (R / p) z).filter (¬ p ∣ ·), 1 / (e.totient : ℝ) / (p - 1 : ℝ) := by
        refine sum_congr rfl fun e he => ?_
        have hpe := (mem_filter.mp he).2
        rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpe), Nat.totient_prime hp]
        push_cast [hp.one_le]
        rw [div_div, mul_comm]
    _ ≤ ∑ e ∈ support (R / p) z, 1 / (e.totient : ℝ) / (p - 1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

/-- **Restricted Gram sum.** Removing the d with a prime factor p ≥ z from the
squarefree d < R costs at most G(R/p)/(p − 1) per prime p in [z, R). -/
theorem gram_restricted (R z : ℝ) :
    gram (support R R) - ∑ p ∈ Legendre.P2.Greaves.primesIn z R,
        gram (support (R / p) (R / p)) / (p - 1 : ℝ) ≤ gram (support R z) := by
  have hsub := support_subset R z
  have hsplit : gram (support R R) = gram (support R z) +
      ∑ d ∈ support R R \ support R z, 1 / (d.totient : ℝ) := by
    unfold gram
    rw [← sum_sdiff hsub, add_comm]
  -- every removed d has a prime factor in [z, R)
  have hcover : ∑ d ∈ support R R \ support R z, 1 / (d.totient : ℝ) ≤
      ∑ p ∈ Legendre.P2.Greaves.primesIn z R, ∑ d ∈ support R R with p ∣ d,
        1 / (d.totient : ℝ) := by
    rw [sum_comm' (t' := support R R) (s' := fun d => (Legendre.P2.Greaves.primesIn z R).filter
      (· ∣ d)) (by intro p d; simp only [mem_filter]; tauto)]
    rw [← sum_filter_add_sum_filter_not (support R R) (· ∈ support R R \ support R z)]
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)
    rw [show (support R R).filter (· ∈ support R R \ support R z) = support R R \ support R z by
      ext d; simp only [mem_filter, mem_sdiff]; tauto]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hdR, hdz⟩ := mem_sdiff.mp hd
    obtain ⟨hR, hsq, -⟩ := mem_support.mp hdR
    have : ∃ p ∈ d.primeFactors, z ≤ (p : ℝ) := by
      by_contra hn
      simp only [not_exists, not_and, not_le] at hn
      exact hdz (mem_support.mpr ⟨hR, hsq, hn⟩)
    obtain ⟨p, hp, hzp⟩ := this
    have hpd : (p : ℝ) ≤ d := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
    have hpR : (p : ℝ) < R := lt_of_le_of_lt hpd hR
    have hmem : p ∈ (Legendre.P2.Greaves.primesIn z R).filter (· ∣ d) :=
      mem_filter.mpr ⟨Legendre.P2.Greaves.mem_primesIn.mpr ⟨Nat.prime_of_mem_primeFactors hp, hzp,
        hpR⟩, Nat.dvd_of_mem_primeFactors hp⟩
    calc 1 / (d.totient : ℝ) = ∑ _p ∈ ({p} : Finset ℕ), 1 / (d.totient : ℝ) := by simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hmem)
          fun _ _ _ => by positivity
  have hmult : ∑ p ∈ Legendre.P2.Greaves.primesIn z R, ∑ d ∈ support R R with p ∣ d,
      1 / (d.totient : ℝ) ≤ ∑ p ∈ Legendre.P2.Greaves.primesIn z R,
        gram (support (R / p) (R / p)) / (p - 1 : ℝ) :=
    sum_le_sum fun p hp => by
      obtain ⟨hp, -, hpR⟩ := Legendre.P2.Greaves.mem_primesIn.mp hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
      rw [← support_cut (div_le_self (by linarith) hp1)]
      exact gram_multiples hp
  linarith

/-- The support agrees with the ported `Legendre.P2.Gram.gramSupport`. -/
theorem support_eq_gramSupport (R z : ℝ) : support R z = Legendre.P2.Gram.gramSupport R z := by
  ext d
  rw [mem_support, Legendre.P2.Gram.gramSupport, mem_filter, mem_range, Nat.lt_ceil]
  constructor
  · rintro ⟨hR, hsq, hz⟩
    exact ⟨hR, Nat.pos_of_ne_zero hsq.ne_zero, hsq, hz⟩
  · rintro ⟨hR, -, hsq, hz⟩
    exact ⟨hR, hsq, hz⟩

/-- **The full Gram sum.** For R ≥ 1 the sum G(R) of 1/φ(d) over the squarefree
d < R satisfies log R + 1.332 − 12·R^{−1/3} ≤ G(R) ≤ log R + 1.48, and
G(R) ≥ log R. -/
theorem gram_bounds (R : ℝ) (h : 1 ≤ R) :
    Real.log R ≤ gram (support R R) ∧ gram (support R R) ≤ Real.log R + 1.48 ∧
      Real.log R + 1.332 - 12 * R ^ (-(1/3 : ℝ)) ≤ gram (support R R) := by
  have e : gram (support R R) = Legendre.P2.Gram.gram (Legendre.P2.Gram.gramSupport R R) := by
    rw [support_eq_gramSupport, gram, Legendre.P2.Gram.gram]
    simp only [one_div]
  rw [e]
  exact Legendre.P2.Gram.full_gram R h

/-- **Marked primes.** On the squarefree d < R with primes below z, the
weight at a prime p satisfies 1 − p/(p − 1) · G(R/p, z)/G(R, z) ≤ 1 + λ_p ≤ 1. -/
theorem one_add_weight_prime {R z : ℝ} (hR : 1 < R) {p : ℕ} (hp : p.Prime) :
    1 - (p : ℝ) / (p - 1) * (gram (support (R / p) z) / gram (support R z)) ≤
        1 + weight (support R z) p ∧ 1 + weight (support R z) p ≤ 1 := by
  have hG := gram_pos _ (support_one_mem (z := z) hR)
  have hpG : 0 ≤ (p : ℝ) / gram (support R z) := by positivity
  have hS : 0 ≤ ∑ k ∈ support R z with p ∣ k, 1 / (k.totient : ℝ) :=
    sum_nonneg fun _ _ => by positivity
  have hle := mul_le_mul_of_nonneg_left (gram_multiples (R := R) (z := z) hp) hpG
  rw [weight_prime _ support_squarefree hp]
  constructor
  · have e : (p : ℝ) / (p - 1) * (gram (support (R / p) z) / gram (support R z)) =
        (p : ℝ) / gram (support R z) * (gram (support (R / p) z) / (p - 1 : ℝ)) := by ring
    rw [e]; linarith
  · linarith [mul_nonneg hpG hS]

end Legendre.P2.Selberg
