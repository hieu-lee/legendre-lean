import Legendre.P2.Selberg.Kernel

/-!
# Class masses through a convolution

The class mass F_j(x) = Σ_{u < x squarefree, (u, P) = 1} f_j(u) of
`pairMass_le_classes` is a multiplicative sum. At a prime p the factor of f_j is
p^j (1 + ε_j(p)) with ε_j(p) = f_j(p)/p^j − 1 ≥ 0 (`excess`), so on squarefree u,
f_j(u) = u^j Σ_{d ∣ u} ε_j(d) (`ampProd_eq`). Writing u = d·m and keeping on m only
the conditions m < x/d and (m, P) = 1, a count
Σ_{m < y, (m, P) = 1} m^j ≤ ρ y^{j+1}/(j+1) + E y^j gives

  F_j(x) ≤ ρ x^{j+1}/(j+1) · Π (1 + ε_j(p)/p) + E x^j · Π (1 + ε_j(p)),

with both products over the primes p < x not dividing P (`classMass_le`).
For P = 210 the counts hold with ρ = 8/35 and E = 53/35 (j = 0) or
E = 102/35 (j = 1), by periodicity modulo 210 and Abel summation
(`classMass_zero_le`, `classMass_one_le`).

For large x the sum form (`classMass_le_sums`) is better. Its error sum is at
most G(x)², since Π_{p ∣ d} ε_j(p) ≤ Π_{p ∣ d} 2/(p − 1) = Σ_{a ∣ d} 1/(φ(a) φ(d/a))
(`sum_excess_le_gram`). Its main-term product over the primes above 7 is at most
1.072 (j = 0) or 1.04 (j = 1), from a kernel-checked rational product below 1000
and the tail Σ_{n ≥ 1000} 2/((n − 1) n) = 2/999 (`prod_excess_zero_le`,
`prod_excess_one_le`). Hence F₀(x) ≤ (8/35)·1.072·x + (53/35)·G(x)² and
F₁(x) ≤ (4/35)·1.04·x² + (102/35)·x·G(x)² (`classMass_zero_large`,
`classMass_one_large`).
-/

open Finset ArithmeticFunction

namespace Legendre.P2.Selberg

/-- ε_j(p) = f_j(p)/p^j − 1, the excess of a prime over p^j. -/
noncomputable def excess (j p : ℕ) : ℝ := amp j p / (p : ℝ) ^ j - 1

/-- The primes p < x that do not divide P. -/
noncomputable def classPrimes (P : ℕ) (x : ℝ) : Finset ℕ :=
  (Nat.primesBelow ⌈x⌉₊).filter fun p => ¬ p ∣ P

theorem excess_nonneg (j : ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ excess j p := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpj : (0 : ℝ) < (p : ℝ) ^ j := by positivity
  have key : ((p : ℝ) - 1) * (p : ℝ) ^ j ≤ 1 + (p : ℝ) ^ (j + 1) := by
    rw [pow_succ]; nlinarith
  unfold excess amp
  rw [div_div, sub_nonneg, one_le_div (by positivity)]
  exact key

private theorem amp_eq (j : ℕ) {p : ℕ} (hp : p.Prime) :
    amp j p = (p : ℝ) ^ j * (1 + excess j p) := by
  have : (p : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  unfold excess
  field_simp
  ring

/-- On squarefree u, f_j(u) = u^j Σ_{d ∣ u} Π_{p ∣ d} ε_j(p). -/
theorem ampProd_eq (j : ℕ) {u : ℕ} (hu : Squarefree u) :
    ampProd j u = (u : ℝ) ^ j * ∑ d ∈ u.divisors, ∏ p ∈ d.primeFactors, excess j p := by
  have hmul := IsMultiplicative.prodPrimeFactors (R := ℝ) (excess j)
  rw [ampProd, prod_congr rfl fun p hp => amp_eq j (Nat.prime_of_mem_primeFactors hp),
    prod_mul_distrib, prod_pow, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hu]
  congr 1
  have h := hmul.prodPrimeFactors_one_add_of_squarefree hu
  rw [prod_congr rfl fun p hp => by
      rw [prodPrimeFactors_apply (Nat.prime_of_mem_primeFactors hp).ne_zero,
        (Nat.prime_of_mem_primeFactors hp).primeFactors, prod_singleton]] at h
  rw [h]
  exact sum_congr rfl fun d hd => prodPrimeFactors_apply (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))

/-- A multiplicative sum over squarefree d < x coprime to P with nonnegative
prime factors is at most the product over the primes p < x not dividing P. -/
theorem sum_le_prod (P : ℕ) (x : ℝ) (g : ℕ → ℝ) (hg : ∀ p, p.Prime → 0 ≤ g p) :
    ∑ d ∈ support x x with d.Coprime P, ∏ p ∈ d.primeFactors, g p ≤
      ∏ p ∈ classPrimes P x, (1 + g p) := by
  rw [prod_one_add]
  have hinj : Set.InjOn Nat.primeFactors ((support x x).filter (·.Coprime P) : Set ℕ) := by
    intro a ha b hb h
    simp only [mem_coe, mem_filter] at ha hb
    rw [← Nat.prod_primeFactors_of_squarefree (support_squarefree _ ha.1),
      ← Nat.prod_primeFactors_of_squarefree (support_squarefree _ hb.1), h]
  rw [← sum_image (g := Nat.primeFactors) (f := fun t => ∏ p ∈ t, g p) hinj]
  refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t ht _ => prod_nonneg fun p hp =>
    hg p (Nat.mem_primesBelow.mp (mem_filter.mp (mem_powerset.mp ht hp)).1).2
  obtain ⟨d, hd, rfl⟩ := mem_image.mp ht
  obtain ⟨hdU, hcop⟩ := mem_filter.mp hd
  obtain ⟨hdx, hsq, -⟩ := mem_support.mp hdU
  refine mem_powerset.mpr fun p hp => mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨?_,
    Nat.prime_of_mem_primeFactors hp⟩, fun hpP => ?_⟩
  · have : (p : ℝ) ≤ d := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
    exact Nat.lt_ceil.mpr (lt_of_le_of_lt this hdx)
  · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, Nat.prime_of_mem_primeFactors hp,
      Nat.dvd_of_mem_primeFactors hp, hpP⟩ hcop

/-- **Class masses, sum form.** If Σ_{m < y, (m, P) = 1} m^j ≤ ρ y^{j+1}/(j+1) + E y^j
for all y ≥ 0, then F_j(x) ≤ ρ x^{j+1}/(j+1) · Σ_d ε_j(d)/d + E x^j · Σ_d ε_j(d) over
the squarefree d < x coprime to P, with ε_j(d) = Π_{p ∣ d} ε_j(p). -/
theorem classMass_le_sums (j P : ℕ) {ρ E : ℝ}
    (hcount : ∀ y : ℝ, 0 ≤ y →
      ∑ m ∈ range ⌈y⌉₊ with m.Coprime P, (m : ℝ) ^ j ≤ ρ * y ^ (j + 1) / (j + 1) + E * y ^ j)
    {x : ℝ} (hx : 0 ≤ x) :
    classMass j P x ≤
      ρ * x ^ (j + 1) / (j + 1) * ∑ d ∈ support x x with d.Coprime P,
          ∏ p ∈ d.primeFactors, excess j p / p +
        E * x ^ j * ∑ d ∈ support x x with d.Coprime P, ∏ p ∈ d.primeFactors, excess j p := by
  set U := (support x x).filter (·.Coprime P)
  set ε : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, excess j p with hε
  have hε0 : ∀ d, 0 ≤ ε d := fun d =>
    prod_nonneg fun p hp => excess_nonneg j (Nat.prime_of_mem_primeFactors hp)
  -- f_j(u) = u^j Σ_{d ∣ u} ε(d), then u = d·m
  have step1 : classMass j P x = ∑ u ∈ U, ∑ d ∈ u.divisors, ε d * (u : ℝ) ^ j := by
    unfold classMass
    refine sum_congr rfl fun u hu => ?_
    rw [ampProd_eq j (support_squarefree _ (mem_filter.mp hu).1), mul_sum]
    exact sum_congr rfl fun d _ => mul_comm _ _
  have step2 : ∑ u ∈ U, ∑ d ∈ u.divisors, ε d * (u : ℝ) ^ j ≤
      ∑ d ∈ U, ∑ m ∈ range ⌈x / d⌉₊ with m.Coprime P, ε d * ((d * m : ℕ) : ℝ) ^ j := by
    rw [sum_sigma', sum_sigma']
    have hinj : Set.InjOn (fun y : (_ : ℕ) × ℕ => (⟨y.1 * y.2, y.1⟩ : (_ : ℕ) × ℕ))
        (U.sigma fun d => (range ⌈x / d⌉₊).filter (·.Coprime P) : Set _) := by
      rintro ⟨d₁, m₁⟩ h₁ ⟨d₂, m₂⟩ h₂ he
      simp only [mem_coe, mem_sigma, Sigma.mk.injEq] at h₁ h₂ he
      obtain ⟨he₁, he₂⟩ := he
      have hd : d₂ = d₁ := (eq_of_heq he₂).symm
      subst hd
      have hd0 : 0 < d₂ :=
        Nat.pos_of_ne_zero (support_squarefree _ (mem_filter.mp h₁.1).1).ne_zero
      rw [Nat.eq_of_mul_eq_mul_left hd0 he₁]
    rw [← sum_image (f := fun y : (_ : ℕ) × ℕ => ε y.2 * (y.1 : ℝ) ^ j) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ =>
      mul_nonneg (hε0 _) (by positivity)
    obtain ⟨u, d⟩ := y
    simp only [mem_sigma, Nat.mem_divisors] at hy
    obtain ⟨huU, hdu, -⟩ := hy
    obtain ⟨huS, hucop⟩ := mem_filter.mp huU
    obtain ⟨hux, husq, huz⟩ := mem_support.mp huS
    obtain ⟨m, rfl⟩ := hdu
    have hd0 : d ≠ 0 := fun h => husq.ne_zero (by rw [h, zero_mul])
    have hm0 : m ≠ 0 := fun h => husq.ne_zero (by rw [h, mul_zero])
    have hd1 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    refine mem_image.mpr ⟨⟨d, m⟩, ?_, rfl⟩
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_support.mpr ⟨?_,
      husq.squarefree_of_dvd (dvd_mul_right d m), fun p hp => huz p
      (Nat.primeFactors_mono (dvd_mul_right d m) husq.ne_zero hp)⟩,
      Nat.Coprime.coprime_dvd_left (dvd_mul_right d m) hucop⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr ?_),
      Nat.Coprime.coprime_dvd_left (dvd_mul_left m d) hucop⟩⟩
    · have : (d : ℝ) ≤ ((d * m : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hm0)
      linarith
    · rw [lt_div_iff₀ hd1]
      push_cast at hux
      linarith
  -- the count on each m-range
  have step3 : ∀ d ∈ U, ∑ m ∈ range ⌈x / d⌉₊ with m.Coprime P, ε d * ((d * m : ℕ) : ℝ) ^ j ≤
      ρ * x ^ (j + 1) / (j + 1) * (ε d / d) + E * x ^ j * ε d := by
    intro d hd
    have hd1 : (0 : ℝ) < d := by
      exact_mod_cast Nat.pos_of_ne_zero (support_squarefree _ (mem_filter.mp hd).1).ne_zero
    have hc := hcount (x / d) (div_nonneg hx hd1.le)
    calc ∑ m ∈ range ⌈x / d⌉₊ with m.Coprime P, ε d * ((d * m : ℕ) : ℝ) ^ j
        = ε d * (d : ℝ) ^ j * ∑ m ∈ range ⌈x / d⌉₊ with m.Coprime P, (m : ℝ) ^ j := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ => ?_
          push_cast
          ring
      _ ≤ ε d * (d : ℝ) ^ j * (ρ * (x / d) ^ (j + 1) / (j + 1) + E * (x / d) ^ j) :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg (hε0 d) (by positivity))
      _ = ρ * x ^ (j + 1) / (j + 1) * (ε d / d) + E * x ^ j * ε d := by
          have hd0 : (d : ℝ) ≠ 0 := hd1.ne'
          rw [div_pow, div_pow, pow_succ (d : ℝ) j]
          field_simp
  have hrec : ∀ d ∈ U, ε d / d = ∏ p ∈ d.primeFactors, excess j p / p := by
    intro d hd
    rw [prod_div_distrib, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (support_squarefree _ (mem_filter.mp hd).1)]
  calc classMass j P x
      ≤ ∑ d ∈ U, (ρ * x ^ (j + 1) / (j + 1) * (ε d / d) + E * x ^ j * ε d) :=
        step1 ▸ step2.trans (sum_le_sum step3)
    _ = ρ * x ^ (j + 1) / (j + 1) * ∑ d ∈ U, ∏ p ∈ d.primeFactors, excess j p / p +
          E * x ^ j * ∑ d ∈ U, ε d := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_congr rfl hrec]

/-- **Class masses.** Under the count of `classMass_le_sums`, F_j(x) is at most
ρ x^{j+1}/(j+1) · Π (1 + ε_j(p)/p) + E x^j · Π (1 + ε_j(p)) over the primes p < x
not dividing P. -/
theorem classMass_le (j P : ℕ) {ρ E : ℝ} (hρ : 0 ≤ ρ) (hE : 0 ≤ E)
    (hcount : ∀ y : ℝ, 0 ≤ y →
      ∑ m ∈ range ⌈y⌉₊ with m.Coprime P, (m : ℝ) ^ j ≤ ρ * y ^ (j + 1) / (j + 1) + E * y ^ j)
    {x : ℝ} (hx : 0 ≤ x) :
    classMass j P x ≤ ρ * x ^ (j + 1) / (j + 1) * ∏ p ∈ classPrimes P x, (1 + excess j p / p) +
      E * x ^ j * ∏ p ∈ classPrimes P x, (1 + excess j p) := by
  have hA : 0 ≤ ρ * x ^ (j + 1) / (j + 1) := by positivity
  have hB : 0 ≤ E * x ^ j := by positivity
  exact (classMass_le_sums j P hcount hx).trans (add_le_add
    (mul_le_mul_of_nonneg_left (sum_le_prod P x _ fun p hp =>
      div_nonneg (excess_nonneg j hp) (Nat.cast_nonneg p)) hA)
    (mul_le_mul_of_nonneg_left (sum_le_prod P x _ fun p hp => excess_nonneg j hp) hB))

/-! ## Residues coprime to 210 -/

/-- c(n) = #{m < n : (m, 210) = 1}. -/
private abbrev c210 (n : ℕ) : ℕ := Nat.count (fun m => m.Coprime 210) n

private theorem c210_period (q r : ℕ) : c210 (210 * q + r) = 48 * q + c210 r := by
  have shift : ∀ a b, c210 (210 * a + b) = c210 (210 * a) + c210 b := fun a b => by
    rw [c210, Nat.count_add]
    simp only [Nat.coprime_mul_left_add_left]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [shift, mul_add, mul_one, shift (q) 210, show c210 210 = 48 by decide +kernel] at *
    omega

theorem c210_le (n : ℕ) : 35 * Nat.count (fun m => m.Coprime 210) n ≤ 8 * n + 45 := by
  have base : ∀ r < 210, 35 * c210 r ≤ 8 * r + 45 := by decide +kernel
  have h := c210_period (n / 210) (n % 210)
  rw [Nat.div_add_mod] at h
  have := base (n % 210) (Nat.mod_lt _ (by norm_num))
  change 35 * c210 n ≤ _
  omega

theorem c210_ge (n : ℕ) : 8 * n ≤ 35 * Nat.count (fun m => m.Coprime 210) n + 53 := by
  have base : ∀ r < 210, 8 * r ≤ 35 * c210 r + 53 := by decide +kernel
  have h := c210_period (n / 210) (n % 210)
  rw [Nat.div_add_mod] at h
  have := base (n % 210) (Nat.mod_lt _ (by norm_num))
  change 8 * n ≤ 35 * c210 n + 53
  omega

/-- T(n) = Σ_{m < n, (m, 210) = 1} m. -/
private abbrev t210 (n : ℕ) : ℕ := ∑ m ∈ range n, if m.Coprime 210 then m else 0

/-- Abel summation: T(N+1) + Σ_{k<N} c(k+1) = N·c(N+1). -/
private theorem t210_abel (N : ℕ) :
    t210 (N + 1) + ∑ k ∈ range N, c210 (k + 1) = N * c210 (N + 1) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have ht : t210 (N + 1 + 1) = t210 (N + 1) + if (N + 1).Coprime 210 then N + 1 else 0 :=
      sum_range_succ _ _
    have hc : c210 (N + 1 + 1) = c210 (N + 1) + if (N + 1).Coprime 210 then 1 else 0 :=
      Nat.count_succ _ _
    rw [ht, hc, sum_range_succ]
    by_cases h : (N + 1).Coprime 210
    · rw [ite_eq_left h, ite_eq_left h]
      nlinarith [ih]
    · rw [ite_eq_right h, ite_eq_right h]
      nlinarith [ih]

private theorem t210_le (N : ℕ) : 35 * t210 (N + 1) ≤ 4 * N ^ 2 + 102 * N := by
  have h1 := t210_abel N
  have h2 : N * (35 * c210 (N + 1)) ≤ N * (8 * N + 53) :=
    Nat.mul_le_mul_left N (by have := c210_le (N + 1); omega)
  have h3 : 8 * ∑ k ∈ range N, (k + 1) ≤ 35 * ∑ k ∈ range N, c210 (k + 1) + 53 * N := by
    rw [mul_sum, mul_sum]
    calc ∑ k ∈ range N, 8 * (k + 1) ≤ ∑ k ∈ range N, (35 * c210 (k + 1) + 53) :=
          sum_le_sum fun k _ => c210_ge (k + 1)
      _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, Nat.mul_comm N 53]
  have g : (∑ k ∈ range N, (k + 1)) * 2 = N * (N + 1) := by
    clear h1 h2 h3
    induction N with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_mul, ih]; ring
  nlinarith [h1, h2, h3, g]

/-- Σ_{m < y, (m, 210) = 1} 1 ≤ (8/35) y + 53/35. -/
theorem count210_zero {y : ℝ} (hy : 0 ≤ y) :
    ∑ m ∈ range ⌈y⌉₊ with m.Coprime 210, (m : ℝ) ^ 0 ≤
      8 / 35 * y ^ (0 + 1) / ((0 : ℕ) + 1) + 53 / 35 * y ^ 0 := by
  have hc := c210_le ⌈y⌉₊
  have hn : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy
  simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one, Nat.cast_zero, zero_add, pow_one, div_one]
  rw [← Nat.count_eq_card_filter_range]
  have : (35 : ℝ) * Nat.count (fun m => m.Coprime 210) ⌈y⌉₊ ≤ 8 * ⌈y⌉₊ + 45 := by exact_mod_cast hc
  linarith

/-- Σ_{m < y, (m, 210) = 1} m ≤ (8/35) y²/2 + (102/35) y. -/
theorem count210_one {y : ℝ} (hy : 0 ≤ y) :
    ∑ m ∈ range ⌈y⌉₊ with m.Coprime 210, (m : ℝ) ^ 1 ≤
      8 / 35 * y ^ (1 + 1) / ((1 : ℕ) + 1) + 102 / 35 * y ^ 1 := by
  simp only [pow_one]
  rw [sum_filter]
  rcases Nat.eq_zero_or_eq_succ_pred ⌈y⌉₊ with h | h
  · rw [h, sum_range_zero]; positivity
  · have hN : ((⌈y⌉₊ - 1 : ℕ) : ℝ) < y := by
      have hn : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy
      have : ((⌈y⌉₊ - 1 : ℕ) : ℝ) = ⌈y⌉₊ - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have ht := t210_le (⌈y⌉₊ - 1)
    rw [Nat.sub_add_cancel (by omega)] at ht
    have e : ∑ m ∈ range ⌈y⌉₊, (if m.Coprime 210 then (m : ℝ) else 0) = (t210 ⌈y⌉₊ : ℝ) := by
      rw [t210, Nat.cast_sum]
      exact sum_congr rfl fun m _ => by split_ifs <;> simp
    rw [e]
    have ht' : (35 : ℝ) * t210 ⌈y⌉₊ ≤ 4 * ((⌈y⌉₊ - 1 : ℕ) : ℝ) ^ 2 + 102 * ((⌈y⌉₊ - 1 : ℕ) : ℝ) := by
      exact_mod_cast ht
    have h0 : (0 : ℝ) ≤ ((⌈y⌉₊ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith

/-- **Class masses modulo 210, j = 0.** -/
theorem classMass_zero_le {x : ℝ} (hx : 0 ≤ x) :
    classMass 0 210 x ≤ 8 / 35 * x * ∏ p ∈ classPrimes 210 x, (1 + excess 0 p / p) +
      53 / 35 * ∏ p ∈ classPrimes 210 x, (1 + excess 0 p) := by
  have h := classMass_le 0 210 (by norm_num) (by norm_num) (fun y hy => count210_zero hy) hx
  simpa using h

/-- **Class masses modulo 210, j = 1.** -/
theorem classMass_one_le {x : ℝ} (hx : 0 ≤ x) :
    classMass 1 210 x ≤ 4 / 35 * x ^ 2 * ∏ p ∈ classPrimes 210 x, (1 + excess 1 p / p) +
      102 / 35 * x * ∏ p ∈ classPrimes 210 x, (1 + excess 1 p) := by
  have h := classMass_le 1 210 (by norm_num) (by norm_num) (fun y hy => count210_one hy) hx
  norm_num at h
  convert h using 2
  ring

/-! ## Bounds for large x -/

theorem excess_eq (j : ℕ) {p : ℕ} (hp : p.Prime) :
    excess j p = (1 + (p : ℝ) ^ j) / (((p : ℝ) - 1) * (p : ℝ) ^ j) := by
  have h1 : (p : ℝ) - 1 ≠ 0 := by have := hp.one_lt; rw [sub_ne_zero]; exact_mod_cast this.ne'
  have h2 : (p : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  unfold excess amp
  field_simp
  ring

theorem excess_le_two (j : ℕ) {p : ℕ} (hp : p.Prime) : excess j p ≤ 2 / ((p : ℝ) - 1) := by
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by have := hp.one_lt; rw [sub_pos]; exact_mod_cast this
  have h2 : (1 : ℝ) ≤ (p : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast hp.one_le)
  rw [excess_eq j hp, div_le_div_iff₀ (by positivity) h1]
  nlinarith

/-- The error sum of `classMass_le_sums` is at most G(x)², through
Π_{p ∣ d} 2/(p − 1) = Σ_{a ∣ d} 1/(φ(a) φ(d/a)) on squarefree d. -/
theorem sum_excess_le_gram (j P : ℕ) (x : ℝ) :
    ∑ d ∈ support x x with d.Coprime P, ∏ p ∈ d.primeFactors, excess j p ≤
      gram (support x x) ^ 2 := by
  set S := support x x
  set f : ArithmeticFunction ℝ := prodPrimeFactors fun p => 1 / ((p : ℝ) - 1)
  have hf : f.IsMultiplicative := IsMultiplicative.prodPrimeFactors _
  have hfp : ∀ {p : ℕ}, p.Prime → f p = 1 / ((p : ℝ) - 1) := fun hp => by
    rw [prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
  have hf0 : ∀ a, 0 ≤ f a := fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · simp [f]
    · rw [prodPrimeFactors_apply ha]
      exact prod_nonneg fun p hp => by
        have := (Nat.prime_of_mem_primeFactors hp).one_lt
        have : (1 : ℝ) < p := by exact_mod_cast this
        exact div_nonneg zero_le_one (by linarith)
  have hfS : ∀ a ∈ S, f a = 1 / (a.totient : ℝ) := fun a ha => by
    have hsq := support_squarefree _ ha
    rw [prodPrimeFactors_apply hsq.ne_zero, totient_eq_prod hsq, one_div, ← prod_inv_distrib]
    exact prod_congr rfl fun p _ => one_div _
  have hF : (f * f).IsMultiplicative := hf.mul hf
  -- Π_{p ∣ d} 2/(p − 1) = (f * f)(d)
  have hFd : ∀ d ∈ S, ∏ p ∈ d.primeFactors, 2 / ((p : ℝ) - 1) =
      ∑ i ∈ d.divisors, f i * f (d / i) := fun d hd => by
    have hsq := support_squarefree _ hd
    rw [← Nat.sum_divisorsAntidiagonal (fun a b => f a * f b), ← mul_apply,
      ← Nat.prod_primeFactors_of_squarefree hsq,
      IsMultiplicative.map_prod_of_prime hF _ fun p hp => Nat.prime_of_mem_primeFactors hp,
      Nat.prod_primeFactors_of_squarefree hsq]
    refine prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * f b), hpr.divisors,
      sum_pair hpr.ne_one.symm, Nat.div_one, Nat.div_self hpr.pos, hf.map_one, hfp hpr]
    ring
  calc ∑ d ∈ S with d.Coprime P, ∏ p ∈ d.primeFactors, excess j p
      ≤ ∑ d ∈ S, ∏ p ∈ d.primeFactors, 2 / ((p : ℝ) - 1) := by
        refine (sum_le_sum fun d _ => prod_le_prod₀ (fun p hp =>
          excess_nonneg j (Nat.prime_of_mem_primeFactors hp))
          fun p hp => excess_le_two j (Nat.prime_of_mem_primeFactors hp)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ =>
          prod_nonneg fun p hp => by
            have : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
            exact div_nonneg zero_le_two (by linarith)
    _ = ∑ d ∈ S, ∑ i ∈ d.divisors, f i * f (d / i) := sum_congr rfl hFd
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, f a * f b := by
        rw [sum_sigma', ← sum_product']
        have hinj : Set.InjOn (fun y : (_ : ℕ) × ℕ => (y.2, y.1 / y.2))
            (S.sigma fun d => d.divisors : Set _) := by
          rintro ⟨d₁, i₁⟩ h₁ ⟨d₂, i₂⟩ h₂ he
          simp only [mem_coe, mem_sigma, Nat.mem_divisors, Prod.mk.injEq] at h₁ h₂ he
          obtain ⟨hi, hq⟩ := he
          subst hi
          rw [Sigma.mk.injEq]
          refine ⟨?_, HEq.rfl⟩
          rw [← Nat.div_mul_cancel h₁.2.1, ← Nat.div_mul_cancel h₂.2.1, hq]
        rw [← sum_image (f := fun y : ℕ × ℕ => f y.1 * f y.2) hinj]
        refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ =>
          mul_nonneg (hf0 _) (hf0 _)
        obtain ⟨⟨d, i⟩, hdi, rfl⟩ := mem_image.mp hy
        simp only [mem_sigma, Nat.mem_divisors] at hdi
        obtain ⟨hdS, hid, -⟩ := hdi
        exact mem_product.mpr ⟨support_closed d hdS i hid,
          support_closed d hdS (d / i) (Nat.div_dvd_of_dvd hid)⟩
    _ = gram S ^ 2 := by
        rw [sq, gram, sum_mul_sum]
        exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => by rw [hfS a ha, hfS b hb]

/-- Wheel through 31; below 37² = 1369 it passes exactly the primes. -/
private def wheel31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

/-- n ≥ 2 passes the wheel and does not divide 210. -/
private def keep (n : ℕ) : Bool :=
  decide (2 ≤ n) && wheel31.all (fun q => n == q || n % q != 0) && n % 2 != 0 && n % 3 != 0 &&
    n % 5 != 0 && n % 7 != 0

private theorem keep_of_prime {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ 210) : keep p = true := by
  have h2 : ¬ p ∣ 2 := fun h' => h (h'.trans (by norm_num))
  have h3 : ¬ p ∣ 3 := fun h' => h (h'.trans (by norm_num))
  have h5 : ¬ p ∣ 5 := fun h' => h (h'.trans (by norm_num))
  have h7 : ¬ p ∣ 7 := fun h' => h (h'.trans (by norm_num))
  have hq : ∀ q, q.Prime → p ≠ q → p % q ≠ 0 := fun q hq hpq hd =>
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero hd)).symm
  have e2 := hq 2 Nat.prime_two (fun e => h2 (by subst e; exact dvd_refl _))
  have e3 := hq 3 Nat.prime_three (fun e => h3 (by subst e; exact dvd_refl _))
  have e5 := hq 5 Nat.prime_five (fun e => h5 (by subst e; exact dvd_refl _))
  have e7 := hq 7 (by norm_num) (fun e => h7 (by subst e; exact dvd_refl _))
  simp only [keep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    Bool.or_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨hp.two_le, fun q hq' => ?_⟩, e2⟩, e3⟩, e5⟩, e7⟩
  by_cases hpq : p = q
  · exact Or.inl hpq
  · refine Or.inr (hq q ?_ hpq)
    simp only [wheel31, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- 1 + ε_j(n)/n in closed form. -/
private def term (j n : ℕ) : ℚ := 1 + (1 + (n : ℚ) ^ j) / (((n : ℚ) - 1) * (n : ℚ) ^ j * n)

private theorem term_eq (j : ℕ) {p : ℕ} (hp : p.Prime) :
    1 + excess j p / p = ((term j p : ℚ) : ℝ) := by
  rw [excess_eq j hp, term]
  push_cast
  rw [div_div]

private theorem one_le_term (j : ℕ) {n : ℕ} (hn : 2 ≤ n) : 1 ≤ ((term j n : ℚ) : ℝ) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [term]
  push_cast
  have : (0 : ℝ) ≤ (1 + (n : ℝ) ^ j) / (((n : ℝ) - 1) * (n : ℝ) ^ j * n) :=
    div_nonneg (by positivity) (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith))
  linarith

/-- Σ_{a ≤ n < b} 2/((n − 1) n) ≤ 2/(a − 1) for a ≥ 2. -/
private theorem sum_tail_le {a : ℕ} (ha : 2 ≤ a) (b : ℕ) :
    ∑ n ∈ Ico a b, 2 / (((n : ℝ) - 1) * n) ≤ 2 / ((a : ℝ) - 1) := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have key : ∀ m, a ≤ m → ∑ n ∈ Ico a m, 2 / (((n : ℝ) - 1) * n) =
      2 / ((a : ℝ) - 1) - 2 / ((m : ℝ) - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Ico_succ_top hm, ih]
      have hm' : (2 : ℝ) ≤ m := by exact_mod_cast ha.trans hm
      have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (m : ℝ) ≠ 0 := by linarith
      have key2 : 2 / ((m : ℝ) - 1) - 2 / (m : ℝ) = 2 / (((m : ℝ) - 1) * m) := by
        field_simp
        ring
      push_cast
      rw [show (m : ℝ) + 1 - 1 = m by ring]
      linarith
  rcases le_or_gt b a with hb | hb
  · rw [Ico_eq_empty_of_le hb, sum_empty]
    exact div_nonneg zero_le_two (by linarith)
  · rw [key b hb.le]
    have : (a : ℝ) ≤ b := by exact_mod_cast hb.le
    have : 0 ≤ 2 / ((b : ℝ) - 1) := div_nonneg zero_le_two (by linarith)
    linarith

/-- The prime product of the main term, from a finite product below 1000 and
the tail Σ_{n ≥ 1000} 2/((n − 1) n) = 2/999. -/
private theorem prod_excess_le (j : ℕ) (x : ℝ) {B : ℚ} (hB0 : 0 ≤ B)
    (hB : ∏ n ∈ (range 1000).filter (keep · = true), term j n ≤ B) :
    ∏ p ∈ classPrimes 210 x, (1 + excess j p / p) ≤ (B : ℝ) * (999 / 997) := by
  set Q := classPrimes 210 x
  have hQ : ∀ p ∈ Q, p.Prime ∧ ¬ p ∣ 210 ∧ p < ⌈x⌉₊ := fun p hp => by
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesBelow.mp hp1).2, hp2, (Nat.mem_primesBelow.mp hp1).1⟩
  have hfac : ∀ p ∈ Q, 0 ≤ 1 + excess j p / p := fun p hp =>
    add_nonneg zero_le_one (div_nonneg (excess_nonneg j (hQ p hp).1) (Nat.cast_nonneg p))
  rw [← prod_filter_mul_prod_filter_not Q (· < 1000)]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun p hp => hfac p (mem_filter.mp hp).1)
    (by exact_mod_cast hB0)
  · -- below 1000: the kernel-checked rational product
    calc ∏ p ∈ Q with p < 1000, (1 + excess j p / p)
        = ∏ p ∈ Q with p < 1000, ((term j p : ℚ) : ℝ) :=
          prod_congr rfl fun p hp => term_eq j (hQ p (mem_filter.mp hp).1).1
      _ ≤ ∏ n ∈ (range 1000).filter (keep · = true), ((term j n : ℚ) : ℝ) := by
          refine prod_le_prod_of_subset_of_one_le₀ (fun p hp => ?_) (fun p hp => ?_) fun n hn _ => ?_
          · obtain ⟨hpQ, hp1000⟩ := mem_filter.mp hp
            obtain ⟨hpr, hp210, -⟩ := hQ p hpQ
            exact mem_filter.mpr ⟨mem_range.mpr hp1000, keep_of_prime hpr hp210⟩
          · exact (zero_le_one.trans (one_le_term j (hQ p (mem_filter.mp hp).1).1.two_le))
          · have hk := (mem_filter.mp hn).2
            simp only [keep, Bool.and_eq_true, decide_eq_true_eq] at hk
            exact one_le_term j hk.1.1.1.1.1
      _ = ((∏ n ∈ (range 1000).filter (keep · = true), term j n : ℚ) : ℝ) := by push_cast; rfl
      _ ≤ (B : ℝ) := by exact_mod_cast hB
  · -- from 1000 on: Π (1 + a_p) ≤ exp (Σ 2/((n − 1) n)) ≤ exp (2/999) ≤ 999/997
    set g : ℕ → ℝ := fun n => 2 / (((n : ℝ) - 1) * n)
    have hg0 : ∀ n, 0 ≤ g n := fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [g]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact div_nonneg zero_le_two (mul_nonneg (by linarith) (by linarith))
    calc ∏ p ∈ Q with ¬ p < 1000, (1 + excess j p / p)
        ≤ ∏ p ∈ Q with ¬ p < 1000, (1 + g p) := by
          refine prod_le_prod₀ (fun p hp => hfac p (mem_filter.mp hp).1) fun p hp => ?_
          have hpr := (hQ p (mem_filter.mp hp).1).1
          have h1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
          have := excess_le_two j hpr
          have : excess j p / p ≤ 2 / ((p : ℝ) - 1) / p :=
            div_le_div_of_nonneg_right this (Nat.cast_nonneg p)
          simp only [g, div_div] at this ⊢
          linarith
      _ ≤ Real.exp (∑ p ∈ Q with ¬ p < 1000, g p) := Real.prod_one_add_le_exp_sum _ hg0
      _ ≤ Real.exp (2 / 999) := by
          refine Real.exp_le_exp.mpr ((sum_le_sum_of_subset_of_nonneg (t := Ico 1000 ⌈x⌉₊)
            (fun p hp => ?_) fun n _ _ => hg0 n).trans ?_)
          · obtain ⟨hpQ, hp⟩ := mem_filter.mp hp
            exact mem_Ico.mpr ⟨not_lt.mp hp, (hQ p hpQ).2.2⟩
          · have := sum_tail_le (a := 1000) (by norm_num) ⌈x⌉₊
            norm_num at this ⊢
            exact this
      _ ≤ 999 / 997 := by
          have he := Real.add_one_le_exp (-(2 / 999 : ℝ))
          rw [Real.exp_neg] at he
          have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < -(2 / 999) + 1)
            (Real.exp_pos (2 / 999))).mp he
          norm_num at this ⊢
          linarith

/-- **Main-term product, j = 0.** Π_{p < x, p ∤ 210} (1 + ε₀(p)/p) ≤ 1.072. -/
theorem prod_excess_zero_le (x : ℝ) :
    ∏ p ∈ classPrimes 210 x, (1 + excess 0 p / p) ≤ 1.072 := by
  have h := prod_excess_le 0 x (B := 10670 / 10000) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  linarith

/-- **Main-term product, j = 1.** Π_{p < x, p ∤ 210} (1 + ε₁(p)/p) ≤ 1.04. -/
theorem prod_excess_one_le (x : ℝ) :
    ∏ p ∈ classPrimes 210 x, (1 + excess 1 p / p) ≤ 1.04 := by
  have h := prod_excess_le 1 x (B := 10351 / 10000) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  linarith

/-- **Class masses modulo 210 for large x, j = 0.** F₀(x) ≤ (8/35)·1.072·x + (53/35)·G(x)². -/
theorem classMass_zero_large {x : ℝ} (hx : 0 ≤ x) :
    classMass 0 210 x ≤ 8 / 35 * 1.072 * x + 53 / 35 * gram (support x x) ^ 2 := by
  have h := classMass_le_sums 0 210 (fun y hy => count210_zero hy) hx
  have h1 := (sum_le_prod 210 x _ fun p hp =>
    div_nonneg (excess_nonneg 0 hp) (Nat.cast_nonneg p)).trans (prod_excess_zero_le x)
  have h2 := sum_excess_le_gram 0 210 x
  simp only [zero_add, pow_one, Nat.cast_zero, div_one, pow_zero, mul_one] at h
  have a := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 / 35 * x)
  have b := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 53 / 35)
  linarith

/-- **Class masses modulo 210 for large x, j = 1.**
F₁(x) ≤ (4/35)·1.04·x² + (102/35)·x·G(x)². -/
theorem classMass_one_large {x : ℝ} (hx : 0 ≤ x) :
    classMass 1 210 x ≤ 4 / 35 * 1.04 * x ^ 2 + 102 / 35 * x * gram (support x x) ^ 2 := by
  have h := classMass_le_sums 1 210 (fun y hy => count210_one hy) hx
  have h1 := (sum_le_prod 210 x _ fun p hp =>
    div_nonneg (excess_nonneg 1 hp) (Nat.cast_nonneg p)).trans (prod_excess_one_le x)
  have h2 := sum_excess_le_gram 1 210 x
  simp only [Nat.cast_one, pow_one, one_add_one_eq_two] at h
  have a := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 / 35 * x ^ 2 / 2)
  have b := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 102 / 35 * x)
  linarith

end Legendre.P2.Selberg
