import Legendre.P2.Selberg.Outer

/-!
# Moments of the Selberg remainder

For the Selberg weights λ on a divisor-closed squarefree support D,
λ_d = μ(d)·d/G · Σ_{k ∈ D, d ∣ k} 1/φ(k) (`weight_eq`), so any sum
Σ_{d₁, d₂} λ_{d₁} λ_{d₂} Φ([d₁, d₂]) regroups over pairs (k₁, k₂) of the
support (`sum_lcm_eq`). For one pair the signs μ(d₁) μ(d₂) cancel at the shared
primes: a prime p of both k₁ and k₂ contributes p² − 2p, not p² + 2p
(`pairSum_prime_both`). If |Φ(m)| ≤ ε·m^j for every m, then

  |Σ λ_{d₁} λ_{d₂} Φ([d₁, d₂])| ≤ ε/G² · Σ_{k₁, k₂ ∈ D} w_j(k₁, k₂)/(φ(k₁) φ(k₂)),

where w_j(k₁, k₂) is the product of 1 + p^{j+1} over the primes of exactly one
of k₁, k₂ and of 1 + p^{j+1}(p − 2) over the shared primes (`moment`). With
j = 1 this bounds the remainder of `outer_square_sub` by its first moment, and
with j = 0 by its absolute size (`outer_square_moment`).
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Legendre.P2.Selberg

/-- Σ_{d₁ ∣ k₁} Σ_{d₂ ∣ k₂} μ(d₁) μ(d₂) d₁ d₂ Φ([d₁, d₂]). -/
noncomputable def pairSum (k₁ k₂ : ℕ) (Φ : ℕ → ℝ) : ℝ :=
  ∑ d₁ ∈ k₁.divisors, ∑ d₂ ∈ k₂.divisors, (μ d₁ : ℝ) * μ d₂ * d₁ * d₂ * Φ (Nat.lcm d₁ d₂)

/-- The product over the primes p of k₁ or k₂ of 1 + p^{j+1}(p − 2) if p
divides both, and of 1 + p^{j+1} otherwise. -/
noncomputable def pairWeight (j k₁ k₂ : ℕ) : ℝ :=
  ∏ p ∈ k₁.primeFactors ∪ k₂.primeFactors,
    if p ∣ k₁ ∧ p ∣ k₂ then 1 + (p : ℝ) ^ (j + 1) * (p - 2) else 1 + (p : ℝ) ^ (j + 1)

theorem pairSum_comm (k₁ k₂ : ℕ) (Φ : ℕ → ℝ) : pairSum k₁ k₂ Φ = pairSum k₂ k₁ Φ := by
  unfold pairSum
  rw [sum_comm]
  refine sum_congr rfl fun d₂ _ => sum_congr rfl fun d₁ _ => ?_
  rw [Nat.lcm_comm]
  ring

theorem pairWeight_comm (j k₁ k₂ : ℕ) : pairWeight j k₁ k₂ = pairWeight j k₂ k₁ := by
  unfold pairWeight
  rw [union_comm]
  simp only [and_comm]

/-- Divisors of p·k for a prime p not dividing k. -/
theorem sum_divisors_prime_mul {p k : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k) (f : ℕ → ℝ) :
    ∑ d ∈ (p * k).divisors, f d = ∑ d ∈ k.divisors, f d + ∑ d ∈ k.divisors, f (p * d) := by
  have hk : k ≠ 0 := fun h => hpk (h ▸ dvd_zero p)
  have he : (p * k).divisors = k.divisors ∪ k.divisors.image (p * ·) := by
    ext d
    simp only [mem_union, mem_image, Nat.mem_divisors, mul_ne_zero_iff, hp.ne_zero, hk,
      ne_eq, not_false_eq_true, and_self, and_true]
    constructor
    · intro hd
      by_cases hpd : p ∣ d
      · obtain ⟨e, rfl⟩ := hpd
        exact Or.inr ⟨e, Nat.dvd_of_mul_dvd_mul_left hp.pos hd, rfl⟩
      · exact Or.inl (((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm.dvd_of_dvd_mul_left hd)
    · rintro (hd | ⟨e, he, rfl⟩)
      · exact hd.mul_left p
      · exact Nat.mul_dvd_mul_left p he
  have hdisj : Disjoint k.divisors (k.divisors.image (p * ·)) := by
    rw [disjoint_left]
    intro d hd hd'
    obtain ⟨e, -, rfl⟩ := mem_image.mp hd'
    exact hpk ((dvd_mul_right p e).trans (Nat.dvd_of_mem_divisors hd))
  rw [he, sum_union hdisj, sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h]

private theorem lcm_prime_mul {p d₁ d₂ : ℕ} (hp : p.Prime) (h₁ : ¬ p ∣ d₁) (h₂ : ¬ p ∣ d₂) :
    Nat.lcm (p * d₁) d₂ = p * Nat.lcm d₁ d₂ := by
  have c₁ : Nat.Coprime p d₁ := (Nat.Prime.coprime_iff_not_dvd hp).mpr h₁
  have c : Nat.Coprime p (Nat.lcm d₁ d₂) := by
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => ?_
    rcases (Nat.Prime.dvd_mul hp).mp (h.trans (Nat.lcm_dvd_mul d₁ d₂)) with h | h
    · exact h₁ h
    · exact h₂ h
  rw [← c₁.lcm_eq_mul, Nat.lcm_assoc, c.lcm_eq_mul]

private theorem moebius_prime_mul {p d : ℕ} (hp : p.Prime) (h : ¬ p ∣ d) :
    (μ (p * d) : ℝ) = -μ d := by
  rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr h),
    moebius_apply_prime hp]
  push_cast
  ring

private theorem not_dvd_of_mem {p k d : ℕ} (h : ¬ p ∣ k) (hd : d ∈ k.divisors) : ¬ p ∣ d :=
  fun hp => h (hp.trans (Nat.dvd_of_mem_divisors hd))

/-- A prime of k₁ alone: T(p·k₁, k₂, Φ) = T(k₁, k₂, Φ) − p·T(k₁, k₂, Φ(p·)). -/
theorem pairSum_prime_left {p k₁ k₂ : ℕ} (hp : p.Prime) (h₁ : ¬ p ∣ k₁) (h₂ : ¬ p ∣ k₂)
    (Φ : ℕ → ℝ) :
    pairSum (p * k₁) k₂ Φ = pairSum k₁ k₂ Φ - p * pairSum k₁ k₂ (fun m => Φ (p * m)) := by
  unfold pairSum
  rw [sum_divisors_prime_mul hp h₁, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun d₁ hd₁ => ?_
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun d₂ hd₂ => ?_
  rw [moebius_prime_mul hp (not_dvd_of_mem h₁ hd₁),
    lcm_prime_mul hp (not_dvd_of_mem h₁ hd₁) (not_dvd_of_mem h₂ hd₂)]
  push_cast
  ring

/-- A shared prime: T(p·k₁, p·k₂, Φ) = T(k₁, k₂, Φ) + (p² − 2p)·T(k₁, k₂, Φ(p·)). -/
theorem pairSum_prime_both {p k₁ k₂ : ℕ} (hp : p.Prime) (h₁ : ¬ p ∣ k₁) (h₂ : ¬ p ∣ k₂)
    (Φ : ℕ → ℝ) :
    pairSum (p * k₁) (p * k₂) Φ =
      pairSum k₁ k₂ Φ + ((p : ℝ) ^ 2 - 2 * p) * pairSum k₁ k₂ (fun m => Φ (p * m)) := by
  unfold pairSum
  simp only [sum_divisors_prime_mul hp h₁, sum_divisors_prime_mul hp h₂, sum_add_distrib, mul_sum]
  have key : ∀ d₁ ∈ k₁.divisors, ∀ d₂ ∈ k₂.divisors,
      (μ d₁ : ℝ) * μ (p * d₂) * d₁ * ((p * d₂ : ℕ) : ℝ) * Φ (Nat.lcm d₁ (p * d₂)) +
        (μ (p * d₁) : ℝ) * μ d₂ * ((p * d₁ : ℕ) : ℝ) * d₂ * Φ (Nat.lcm (p * d₁) d₂) +
        (μ (p * d₁) : ℝ) * μ (p * d₂) * ((p * d₁ : ℕ) : ℝ) * ((p * d₂ : ℕ) : ℝ) *
          Φ (Nat.lcm (p * d₁) (p * d₂)) =
      ((p : ℝ) ^ 2 - 2 * p) * ((μ d₁ : ℝ) * μ d₂ * d₁ * d₂ * Φ (p * Nat.lcm d₁ d₂)) := by
    intro d₁ hd₁ d₂ hd₂
    have n₁ := not_dvd_of_mem h₁ hd₁
    have n₂ := not_dvd_of_mem h₂ hd₂
    rw [moebius_prime_mul hp n₁, moebius_prime_mul hp n₂, lcm_prime_mul hp n₁ n₂,
      Nat.lcm_mul_left, Nat.lcm_comm d₁, lcm_prime_mul hp n₂ n₁, Nat.lcm_comm d₂]
    push_cast
    ring
  have e : ∀ X Y Z W : ℝ, X + Y + (Z + W) = X + (Y + Z + W) := fun _ _ _ _ => by ring
  rw [e, add_right_inj, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d₁ hd₁ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun d₂ hd₂ => key d₁ hd₁ d₂ hd₂

private theorem primeFactors_prime_mul {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p * k).primeFactors = insert p k.primeFactors := by
  rw [Nat.primeFactors_mul hp.ne_zero hk, hp.primeFactors, singleton_union]

private theorem dvd_prime_mul_iff {p r k : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p) :
    r ∣ p * k ↔ r ∣ k := by
  refine ⟨fun h => ?_, fun h => h.mul_left p⟩
  rcases (Nat.Prime.dvd_mul hr).mp h with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hp).mp h) hrp
  · exact h

private theorem not_mem_union {p k₁ k₂ : ℕ} (h₁ : ¬ p ∣ k₁) (h₂ : ¬ p ∣ k₂) :
    p ∉ k₁.primeFactors ∪ k₂.primeFactors := by
  simp only [mem_union, Nat.mem_primeFactors]
  tauto

theorem pairWeight_prime_left (j : ℕ) {p k₁ k₂ : ℕ} (hp : p.Prime) (h₁ : ¬ p ∣ k₁)
    (h₂ : ¬ p ∣ k₂) (hk₁ : k₁ ≠ 0) :
    pairWeight j (p * k₁) k₂ = (1 + (p : ℝ) ^ (j + 1)) * pairWeight j k₁ k₂ := by
  unfold pairWeight
  rw [primeFactors_prime_mul hp hk₁, insert_union, prod_insert (not_mem_union h₁ h₂),
    ite_eq_right (fun h => h₂ h.2)]
  congr 1
  refine prod_congr rfl fun r hr => ?_
  have hr' : r.Prime := by
    rcases mem_union.mp hr with h | h <;> exact Nat.prime_of_mem_primeFactors h
  have hrp : r ≠ p := fun e => not_mem_union h₁ h₂ (e ▸ hr)
  simp only [dvd_prime_mul_iff hp hr' hrp]

theorem pairWeight_prime_both (j : ℕ) {p k₁ k₂ : ℕ} (hp : p.Prime) (h₁ : ¬ p ∣ k₁)
    (h₂ : ¬ p ∣ k₂) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    pairWeight j (p * k₁) (p * k₂) = (1 + (p : ℝ) ^ (j + 1) * (p - 2)) * pairWeight j k₁ k₂ := by
  unfold pairWeight
  rw [primeFactors_prime_mul hp hk₁, primeFactors_prime_mul hp hk₂, insert_union, union_insert,
    insert_idem, prod_insert (not_mem_union h₁ h₂),
    ite_eq_left ⟨dvd_mul_right p k₁, dvd_mul_right p k₂⟩]
  congr 1
  refine prod_congr rfl fun r hr => ?_
  have hr' : r.Prime := by
    rcases mem_union.mp hr with h | h <;> exact Nat.prime_of_mem_primeFactors h
  have hrp : r ≠ p := fun e => not_mem_union h₁ h₂ (e ▸ hr)
  simp only [dvd_prime_mul_iff hp hr' hrp]

private theorem not_dvd_cofactor {p k : ℕ} (hp : p.Prime) (h : Squarefree (p * k)) : ¬ p ∣ k :=
  fun hk => hp.one_lt.ne' (Nat.isUnit_iff.mp (h p (Nat.mul_dvd_mul_left p hk)))

private theorem abs_add_mul_le (A B c : ℝ) (hc : 0 ≤ c) : |A + c * B| ≤ |A| + c * |B| := by
  rw [← abs_of_nonneg hc, ← abs_mul, abs_of_nonneg hc]
  exact abs_add_le _ _

private theorem abs_sub_mul_le (A B c : ℝ) (hc : 0 ≤ c) : |A - c * B| ≤ |A| + c * |B| := by
  rw [← abs_of_nonneg hc, ← abs_mul, abs_of_nonneg hc]
  exact abs_sub _ _

private theorem pairSum_le_aux (j n : ℕ) : ∀ k₁ k₂ : ℕ, k₁ * k₂ = n → Squarefree k₁ →
    Squarefree k₂ → ∀ (Φ : ℕ → ℝ) (ε : ℝ), (∀ m, |Φ m| ≤ ε * (m : ℝ) ^ j) →
      |pairSum k₁ k₂ Φ| ≤ ε * pairWeight j k₁ k₂ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k₁ k₂ hn h₁ h₂ Φ ε hΦ
  by_cases h11 : k₁ * k₂ = 1
  · obtain ⟨rfl, rfl⟩ := mul_eq_one.mp h11
    simpa [pairSum, pairWeight] using hΦ 1
  obtain ⟨p, hp, hpd⟩ : ∃ p, p.Prime ∧ p ∣ k₁ * k₂ :=
    ⟨_, Nat.minFac_prime h11, Nat.minFac_dvd _⟩
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have shift : ∀ m, |(fun m => Φ (p * m)) m| ≤ ε * (p : ℝ) ^ j * (m : ℝ) ^ j :=
    fun m => (hΦ (p * m)).trans_eq (by push_cast; ring)
  have lt : ∀ a k, a ≠ 0 → k ≠ 0 → a * k < p * a * k := fun a k ha hk => by
    have := hp.two_le
    have : 0 < a * k := Nat.pos_of_ne_zero (mul_ne_zero ha hk)
    nlinarith
  -- one prime of the first factor alone
  have one : ∀ a k, Squarefree (p * a) → Squarefree k → ¬ p ∣ k → a * k < n →
      |pairSum (p * a) k Φ| ≤ ε * pairWeight j (p * a) k := by
    intro a k ha hk nk hlt
    have na := not_dvd_cofactor hp ha
    have sa := Squarefree.of_mul_right ha
    have hA := ih _ hlt a k rfl sa hk Φ ε hΦ
    have hB := ih _ hlt a k rfl sa hk _ _ shift
    rw [pairSum_prime_left hp na nk, pairWeight_prime_left j hp na nk sa.ne_zero]
    calc _ ≤ |pairSum a k Φ| + p * |pairSum a k (fun m => Φ (p * m))| := abs_sub_mul_le _ _ _ hp0
      _ ≤ ε * pairWeight j a k + p * (ε * p ^ j * pairWeight j a k) := by gcongr
      _ = _ := by ring
  by_cases ha : p ∣ k₁ <;> by_cases hb : p ∣ k₂
  · obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    have na := not_dvd_cofactor hp h₁
    have sa := Squarefree.of_mul_right h₁
    have nb := not_dvd_cofactor hp h₂
    have sb := Squarefree.of_mul_right h₂
    have hlt : a * b < n := by
      rw [← hn]
      exact (lt a b sa.ne_zero sb.ne_zero).trans_le
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left b hp.pos))
    have hA := ih _ hlt a b rfl sa sb Φ ε hΦ
    have hB := ih _ hlt a b rfl sa sb _ _ shift
    have hc : (0 : ℝ) ≤ (p : ℝ) ^ 2 - 2 * p := by nlinarith
    rw [pairSum_prime_both hp na nb, pairWeight_prime_both j hp na nb sa.ne_zero sb.ne_zero]
    calc _ ≤ |pairSum a b Φ| + ((p : ℝ) ^ 2 - 2 * p) * |pairSum a b (fun m => Φ (p * m))| :=
          abs_add_mul_le _ _ _ hc
      _ ≤ ε * pairWeight j a b + ((p : ℝ) ^ 2 - 2 * p) * (ε * p ^ j * pairWeight j a b) := by
          gcongr
      _ = _ := by ring
  · obtain ⟨a, rfl⟩ := ha
    exact one a k₂ h₁ h₂ hb (hn ▸ lt a k₂ (Squarefree.of_mul_right h₁).ne_zero h₂.ne_zero)
  · obtain ⟨b, rfl⟩ := hb
    rw [pairSum_comm, pairWeight_comm]
    exact one b k₁ h₂ h₁ ha (by
      rw [← hn]
      have := lt b k₁ (Squarefree.of_mul_right h₂).ne_zero h₁.ne_zero
      linarith [mul_comm k₁ (p * b), mul_comm b k₁])
  · exact absurd ((Nat.Prime.dvd_mul hp).mp hpd) (by tauto)

/-- **The pair bound.** If |Φ(m)| ≤ ε·m^j for every m, then for squarefree
k₁, k₂ the pair sum is at most ε·w_j(k₁, k₂). -/
theorem pairSum_le (j : ℕ) {k₁ k₂ : ℕ} (h₁ : Squarefree k₁) (h₂ : Squarefree k₂) (Φ : ℕ → ℝ)
    (ε : ℝ) (hΦ : ∀ m, |Φ m| ≤ ε * (m : ℝ) ^ j) : |pairSum k₁ k₂ Φ| ≤ ε * pairWeight j k₁ k₂ :=
  pairSum_le_aux j _ k₁ k₂ rfl h₁ h₂ Φ ε hΦ

private theorem sum_swap (D : Finset ℕ) (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (hpos : ∀ k ∈ D, k ≠ 0) (g : ℕ → ℕ → ℝ) :
    ∑ d ∈ D, ∑ k ∈ D with d ∣ k, g d k = ∑ k ∈ D, ∑ d ∈ k.divisors, g d k := by
  refine sum_comm' fun d k => ?_
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨-, hk, hdk⟩
    exact ⟨⟨hdk, hpos k hk⟩, hk⟩
  · rintro ⟨⟨hdk, -⟩, hk⟩
    exact ⟨hclosed k hk d hdk, hk, hdk⟩

/-- Regroup a sum over pairs of weights by the pairs (k₁, k₂) of the support. -/
theorem sum_lcm_eq (D : Finset ℕ) (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (hsq : ∀ k ∈ D, Squarefree k) (Φ : ℕ → ℝ) :
    ∑ d₁ ∈ D, ∑ d₂ ∈ D, weight D d₁ * weight D d₂ * Φ (Nat.lcm d₁ d₂) =
      (∑ k₁ ∈ D, ∑ k₂ ∈ D, pairSum k₁ k₂ Φ / ((k₁.totient : ℝ) * k₂.totient)) / gram D ^ 2 := by
  have hpos : ∀ k ∈ D, k ≠ 0 := fun k hk => (hsq k hk).ne_zero
  set t : ℕ → ℝ := fun k => 1 / (k.totient : ℝ)
  set a : ℕ → ℝ := fun d => (μ d : ℝ) * d / gram D
  have step₁ : ∑ d₁ ∈ D, ∑ d₂ ∈ D, weight D d₁ * weight D d₂ * Φ (Nat.lcm d₁ d₂) =
      ∑ d₁ ∈ D, ∑ k₁ ∈ D with d₁ ∣ k₁, ∑ d₂ ∈ D, ∑ k₂ ∈ D with d₂ ∣ k₂,
        a d₁ * a d₂ * t k₁ * t k₂ * Φ (Nat.lcm d₁ d₂) := by
    simp_rw [weight_eq D hsq]
    refine sum_congr rfl fun d₁ _ => ?_
    simp_rw [mul_sum, sum_mul]
    calc _ = ∑ d₂ ∈ D, ∑ k₁ ∈ D with d₁ ∣ k₁, ∑ k₂ ∈ D with d₂ ∣ k₂,
          a d₁ * a d₂ * t k₁ * t k₂ * Φ (Nat.lcm d₁ d₂) := by
          refine sum_congr rfl fun d₂ _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun k₁ _ => sum_congr rfl fun k₂ _ => ?_
          simp only [a, t]
          ring
      _ = _ := sum_comm
  have step₂ : ∀ d₁ k₁, ∑ d₂ ∈ D, ∑ k₂ ∈ D with d₂ ∣ k₂,
      a d₁ * a d₂ * t k₁ * t k₂ * Φ (Nat.lcm d₁ d₂) =
        ∑ k₂ ∈ D, ∑ d₂ ∈ k₂.divisors, a d₁ * a d₂ * t k₁ * t k₂ * Φ (Nat.lcm d₁ d₂) :=
    fun d₁ k₁ => sum_swap D hclosed hpos _
  simp_rw [step₁, step₂]
  rw [sum_swap D hclosed hpos (fun d₁ k₁ => ∑ k₂ ∈ D, ∑ d₂ ∈ k₂.divisors,
    a d₁ * a d₂ * t k₁ * t k₂ * Φ (Nat.lcm d₁ d₂)), sum_div]
  refine sum_congr rfl fun k₁ _ => ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun k₂ _ => ?_
  unfold pairSum
  rw [sum_div, sum_div]
  refine sum_congr rfl fun d₁ _ => ?_
  rw [sum_div, sum_div]
  refine sum_congr rfl fun d₂ _ => ?_
  simp only [a, t]
  ring

/-- The pair mass Σ_{k₁, k₂ ∈ D} w_j(k₁, k₂)/(φ(k₁) φ(k₂)) of a support. -/
noncomputable def pairMass (D : Finset ℕ) (j : ℕ) : ℝ :=
  ∑ k₁ ∈ D, ∑ k₂ ∈ D, pairWeight j k₁ k₂ / ((k₁.totient : ℝ) * k₂.totient)

/-- **Moment bound for the Selberg weights.** If |Φ(m)| ≤ ε·m^j for every m, then
|Σ λ_{d₁} λ_{d₂} Φ([d₁, d₂])| ≤ ε/G² · Σ_{k₁, k₂ ∈ D} w_j(k₁, k₂)/(φ(k₁) φ(k₂)). -/
theorem moment (D : Finset ℕ) (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (hsq : ∀ k ∈ D, Squarefree k) (j : ℕ) (Φ : ℕ → ℝ) (ε : ℝ)
    (hΦ : ∀ m, |Φ m| ≤ ε * (m : ℝ) ^ j) :
    |∑ d₁ ∈ D, ∑ d₂ ∈ D, weight D d₁ * weight D d₂ * Φ (Nat.lcm d₁ d₂)| ≤
      ε * pairMass D j / gram D ^ 2 := by
  rw [sum_lcm_eq D hclosed hsq, abs_div, abs_of_nonneg (sq_nonneg (gram D)), pairMass, mul_sum]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k₁ h₁ => ?_))
    (sq_nonneg _)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k₂ h₂ => ?_)
  have hφ : (0 : ℝ) < (k₁.totient : ℝ) * k₂.totient := by
    have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hsq k₁ h₁).ne_zero)
    have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hsq k₂ h₂).ne_zero)
    positivity
  rw [abs_div, abs_of_pos hφ, mul_div_assoc']
  exact div_le_div_of_nonneg_right (pairSum_le j (hsq k₁ h₁) (hsq k₂ h₂) Φ ε hΦ) hφ.le

/-- One translate: the floor count of multiples of m in (A, B] is within 1 of (B − A)/m. -/
theorem floor_count_le (A B m : ℕ) (hAB : A ≤ B) :
    |((B / m - A / m : ℕ) : ℝ) - ((B - A : ℕ) : ℝ) / m| ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB : (B : ℝ) = m * (B / m : ℕ) + (B % m : ℕ) := by exact_mod_cast (Nat.div_add_mod B m).symm
  have hA : (A : ℝ) = m * (A / m : ℕ) + (A % m : ℕ) := by exact_mod_cast (Nat.div_add_mod A m).symm
  have rB : ((B % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt B hm
  have rA : ((A % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt A hm
  have key : ((B / m - A / m : ℕ) : ℝ) - ((B - A : ℕ) : ℝ) / m =
      (((A % m : ℕ) : ℝ) - (B % m : ℕ)) / m := by
    rw [Nat.cast_sub (Nat.div_le_div_right hAB), Nat.cast_sub hAB, eq_div_iff hm0.ne', sub_mul,
      div_mul_cancel₀ _ hm0.ne']
    linear_combination hA - hB
  rw [key, abs_le, le_div_iff₀ hm0, div_le_iff₀ hm0]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (A % m), Nat.cast_nonneg (α := ℝ) (B % m)]

/-- The summed floor error is at most S, one per translate. -/
theorem shiftRemainder_le_count (a b S m : ℕ) (hab : a ≤ b) : |shiftRemainder a b S m| ≤ S := by
  have e : shiftRemainder a b S m = ∑ s ∈ range S,
      ((((b + s) / m - (a + s) / m : ℕ) : ℝ) - ((b + s - (a + s) : ℕ) : ℝ) / m) := by
    unfold shiftRemainder
    rw [Nat.cast_sum, sum_sub_distrib]
    congr 1
    rw [sum_congr rfl fun s _ => by rw [show b + s - (a + s) = b - a by omega], sum_const,
      card_range, nsmul_eq_mul, mul_div_assoc]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _s ∈ range S, (1 : ℝ) := sum_le_sum fun s _ => floor_count_le _ _ m (by omega)
    _ = S := by simp

/-- **The square on the multiples of q, by moments.** Summed over the integers
v of the S translates (a+s, b+s]/q, Selberg's square is S·(b − a)/(q·G) up to
min(q/4 · M₁, S · M₀)/G², where M_j is the pair mass of the support. -/
theorem outer_square_moment (D : Finset ℕ) (h1 : 1 ∈ D)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k) {q : ℕ} (hq : 0 < q)
    {a b : ℕ} (hab : a ≤ b) (S : ℕ) :
    |∑ s ∈ range S, ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q), (∑ d ∈ v.divisors, weight D d) ^ 2
        - S * (b - a : ℕ) / (q * gram D)| ≤
      min ((q : ℝ) / 4 * pairMass D 1) (S * pairMass D 0) / gram D ^ 2 := by
  rw [outer_square_sub D h1 hclosed hsq hq hab S, ← min_div_div_right (sq_nonneg _)]
  refine le_min ?_ ?_
  · refine (moment D hclosed hsq 1 (fun l => shiftRemainder a b S (q * l)) ((q : ℝ) / 4)
      fun l => (shiftRemainder_le a b S _ hab).trans_eq ?_).trans_eq (by rw [mul_div_assoc])
    push_cast
    ring
  · refine (moment D hclosed hsq 0 (fun l => shiftRemainder a b S (q * l)) S
      fun l => (shiftRemainder_le_count a b S _ hab).trans_eq ?_).trans_eq (by rw [mul_div_assoc])
    simp

end Legendre.P2.Selberg
