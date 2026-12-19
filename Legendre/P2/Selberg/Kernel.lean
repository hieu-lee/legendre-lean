import Legendre.P2.Selberg.Gram

/-!
# The pair mass as a quadratic form over residue classes

`moment` bounds the Selberg remainder by the pair mass
M_j = Σ_{k₁, k₂ ∈ D} w_j(k₁, k₂)/(φ(k₁) φ(k₂)). On squarefree k₁, k₂ the summand
is f_j(k₁) f_j(k₂) times c_j(p) for each prime p of both, where
f_j(k) = Π_{p ∣ k} (1 + p^{j+1})/(p − 1) (`ampProd`) and
c_j(p) = (1 + p^{j+1}(p − 2))/(1 + p^{j+1})² ≤ 1 (`share`). Keeping c_j only at
the primes of a squarefree modulus P loses little when P holds the small
primes (`pairWeight_div_le`). Writing k = s·u with s = (k, P) and u coprime to P
then bounds M_j by a quadratic form over the divisors of P in the class masses
F_j(x) = Σ_{u < x squarefree, (u, P) = 1} f_j(u) (`pairMass_le_classes`).
-/

open Finset

namespace Legendre.P2.Selberg

/-- The factor (1 + p^{j+1})/(p − 1) of a prime dividing one of k₁, k₂. -/
noncomputable def amp (j p : ℕ) : ℝ := (1 + (p : ℝ) ^ (j + 1)) / (p - 1)

/-- f_j(k) = Π_{p ∣ k} (1 + p^{j+1})/(p − 1). -/
noncomputable def ampProd (j k : ℕ) : ℝ := ∏ p ∈ k.primeFactors, amp j p

/-- The saving c_j(p) = (1 + p^{j+1}(p − 2))/(1 + p^{j+1})² at a prime p of both. -/
noncomputable def share (j p : ℕ) : ℝ :=
  (1 + (p : ℝ) ^ (j + 1) * (p - 2)) / (1 + (p : ℝ) ^ (j + 1)) ^ 2

/-- The class mass F_j(x) = Σ_{u < x squarefree, (u, P) = 1} f_j(u). -/
noncomputable def classMass (j P : ℕ) (x : ℝ) : ℝ :=
  ∑ u ∈ support x x with u.Coprime P, ampProd j u

/-- The bound f_j(k₁) f_j(k₂) Π_{p ∣ (k₁, k₂, P)} c_j(p) on one pair-mass summand. -/
noncomputable def pairKernel (j P k₁ k₂ : ℕ) : ℝ :=
  ampProd j k₁ * ampProd j k₂ * ∏ p ∈ (Nat.gcd (Nat.gcd k₁ k₂) P).primeFactors, share j p

/-- The kernel f_j(s₁) f_j(s₂) Π_{p ∣ (s₁, s₂)} c_j(p) between two classes. -/
noncomputable def classKernel (j s₁ s₂ : ℕ) : ℝ :=
  ampProd j s₁ * ampProd j s₂ * ∏ p ∈ (Nat.gcd s₁ s₂).primeFactors, share j p

theorem amp_pos (j : ℕ) {p : ℕ} (hp : p.Prime) : 0 < amp j p := by
  have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold amp
  exact div_pos (by positivity) (by linarith)

theorem ampProd_nonneg (j k : ℕ) : 0 ≤ ampProd j k :=
  prod_nonneg fun _ hp => (amp_pos j (Nat.prime_of_mem_primeFactors hp)).le

theorem share_nonneg (j : ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ share j p := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold share
  exact div_nonneg (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ p) (j + 1)]) (by positivity)

/-- φ(k) = Π_{p ∣ k} (p − 1) on squarefree k. -/
theorem totient_eq_prod {k : ℕ} (hk : Squarefree k) :
    (k.totient : ℝ) = ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors k
  rw [Nat.prod_primeFactors_of_squarefree hk, mul_comm] at h
  rw [Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk.ne_zero) h, Nat.cast_prod]
  refine prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

/-- A product over the primes of k, extended by ones to a larger set. -/
private theorem prod_extend {k : ℕ} {U : Finset ℕ} (h : k.primeFactors ⊆ U) (f : ℕ → ℝ) :
    ∏ p ∈ k.primeFactors, f p = ∏ p ∈ U, if p ∈ k.primeFactors then f p else 1 := by
  rw [prod_ite_mem, inter_eq_right.mpr h]

/-- **Pointwise kernel.** On squarefree k₁, k₂ the pair-mass summand is at most
f_j(k₁) f_j(k₂) times c_j(p) at each prime p of k₁, k₂ and P. -/
theorem pairWeight_div_le (j P : ℕ) {k₁ k₂ : ℕ} (h₁ : Squarefree k₁) (h₂ : Squarefree k₂) :
    pairWeight j k₁ k₂ / ((k₁.totient : ℝ) * k₂.totient) ≤ pairKernel j P k₁ k₂ := by
  set U := k₁.primeFactors ∪ k₂.primeFactors
  have hk₁ := h₁.ne_zero
  have hk₂ := h₂.ne_zero
  have hg : (Nat.gcd (Nat.gcd k₁ k₂) P).primeFactors ⊆ U := fun p hp =>
    mem_union_left _ (Nat.primeFactors_mono ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      hk₁ hp)
  rw [pairKernel, totient_eq_prod h₁, totient_eq_prod h₂, ampProd, ampProd,
    prod_extend (subset_union_left (s₂ := k₂.primeFactors)) (fun p => (p : ℝ) - 1),
    prod_extend (subset_union_right (s₁ := k₁.primeFactors)) (fun p => (p : ℝ) - 1),
    prod_extend (subset_union_left (s₂ := k₂.primeFactors)) (amp j),
    prod_extend (subset_union_right (s₁ := k₁.primeFactors)) (amp j), prod_extend hg (share j),
    pairWeight, ← prod_mul_distrib, ← prod_div_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
  · have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast ((mem_union.mp hp).elim Nat.prime_of_mem_primeFactors
        Nat.prime_of_mem_primeFactors).two_le
    have hX : 0 ≤ (p : ℝ) ^ (j + 1) := by positivity
    refine div_nonneg ?_ (mul_nonneg ?_ ?_)
    · split_ifs
      · exact add_nonneg zero_le_one (mul_nonneg hX (by linarith))
      · positivity
    · split_ifs
      · linarith
      · exact zero_le_one
    · split_ifs
      · linarith
      · exact zero_le_one
  have hpr : p.Prime :=
    (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have hX : (p : ℝ) ≤ (p : ℝ) ^ (j + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero j)
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hX1 : 1 + (p : ℝ) ^ (j + 1) ≠ 0 := by linarith
  have e₁ : p ∈ k₁.primeFactors ↔ p ∣ k₁ := by
    rw [Nat.mem_primeFactors_of_ne_zero hk₁]; exact and_iff_right hpr
  have e₂ : p ∈ k₂.primeFactors ↔ p ∣ k₂ := by
    rw [Nat.mem_primeFactors_of_ne_zero hk₂]; exact and_iff_right hpr
  have e₃ : p ∈ ((k₁.gcd k₂).gcd P).primeFactors ↔ p ∣ k₁ ∧ p ∣ k₂ ∧ p ∣ P := by
    rw [Nat.mem_primeFactors_of_ne_zero (Nat.gcd_pos_of_pos_left _
      (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hk₁))).ne', Nat.dvd_gcd_iff,
      Nat.dvd_gcd_iff, and_iff_right hpr, and_assoc]
  simp only [e₁, e₂, e₃]
  by_cases a : p ∣ k₁
  · by_cases b : p ∣ k₂
    · by_cases c : p ∣ P
      · simp only [a, b, c, and_self, ite_true]
        refine le_of_eq ?_
        unfold amp share
        field_simp
      · simp only [a, b, c, and_self, and_false, ite_true, ite_false, mul_one]
        unfold amp
        rw [div_mul_div_comm]
        exact div_le_div_of_nonneg_right (by nlinarith) (by nlinarith)
    · simp only [a, b, and_false, false_and, ite_true, ite_false, mul_one]
      exact le_of_eq (by unfold amp; ring)
  · have b : p ∣ k₂ := by
      rcases mem_union.mp hp with h | h
      · exact absurd (Nat.dvd_of_mem_primeFactors h) a
      · exact Nat.dvd_of_mem_primeFactors h
    simp only [a, b, false_and, ite_true, ite_false, one_mul, mul_one]
    exact le_of_eq (by unfold amp; ring)

/-- f_j is multiplicative on coprime arguments. -/
theorem ampProd_mul (j : ℕ) {a b : ℕ} (h : a.Coprime b) :
    ampProd j (a * b) = ampProd j a * ampProd j b := by
  rw [ampProd, Nat.Coprime.primeFactors_mul h, prod_union h.disjoint_primeFactors]; rfl

/-- (s·u, P) = s for s ∣ P and u coprime to P. -/
private theorem gcd_mul_coprime {s u P : ℕ} (hs : s ∣ P) (hu : u.Coprime P) :
    Nat.gcd (s * u) P = s := by
  rw [Nat.Coprime.gcd_mul_right_cancel s hu, Nat.gcd_eq_left hs]

/-- Every squarefree k < R is s·u with s = (k, P) and u < R/s squarefree and
coprime to P. -/
private theorem sum_split {P : ℕ} (hP : P ≠ 0) {R : ℝ} (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    ∑ k ∈ support R R, g k ≤
      ∑ s ∈ P.divisors, ∑ u ∈ support (R / s) (R / s) with u.Coprime P, g (s * u) := by
  rw [sum_sigma']
  have hinj : Set.InjOn (fun x : (_ : ℕ) × ℕ => x.1 * x.2)
      (P.divisors.sigma fun s => (support (R / s) (R / s)).filter (·.Coprime P) : Set _) := by
    rintro ⟨s₁, u₁⟩ h₁ ⟨s₂, u₂⟩ h₂ he
    simp only [mem_coe, mem_sigma, mem_filter, Nat.mem_divisors] at h₁ h₂ he
    have hs : s₁ = s₂ := by
      rw [← gcd_mul_coprime h₁.1.1 h₁.2.2, ← gcd_mul_coprime h₂.1.1 h₂.2.2, he]
    subst hs
    rw [Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos h₁.1.1 (Nat.pos_of_ne_zero hP)) he]
  rw [← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => hg _
  obtain ⟨hR, hsq, -⟩ := mem_support.mp hk
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left k P
  have hs0 : 0 < Nat.gcd k P := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hP)
  have hs0' : (0 : ℝ) < Nat.gcd k P := by exact_mod_cast hs0
  have huk : u ∣ k := Dvd.intro_left _ hu.symm
  have hu0 : u ≠ 0 := fun h => hsq.ne_zero (by rw [hu, h, mul_zero])
  have hukR : (u : ℝ) < R / Nat.gcd k P := by
    rw [lt_div_iff₀ hs0']
    have : (k : ℝ) = Nat.gcd k P * u := by exact_mod_cast hu
    linarith
  refine mem_image.mpr ⟨⟨Nat.gcd k P, u⟩, ?_, hu.symm⟩
  simp only [mem_sigma, mem_filter, Nat.mem_divisors]
  refine ⟨⟨Nat.gcd_dvd_right k P, hP⟩, mem_support.mpr ⟨hukR, hsq.squarefree_of_dvd huk,
    fun r hr => lt_of_le_of_lt ?_ hukR⟩, Nat.coprime_of_dvd fun r hr hru hrP => ?_⟩
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) (Nat.dvd_of_mem_primeFactors hr)
  · have hrs : r ∣ Nat.gcd k P := Nat.dvd_gcd (hru.trans huk) hrP
    have := hsq r (by rw [hu]; exact Nat.mul_dvd_mul hrs hru)
    exact hr.ne_one (Nat.isUnit_iff.mp this)

/-- **Class form of the pair mass.** For a positive modulus P, M_j on the
squarefree d < R with primes below z is at most
Σ_{s₁, s₂ ∣ P} f_j(s₁) f_j(s₂) Π_{p ∣ (s₁, s₂)} c_j(p) · F_j(R/s₁) F_j(R/s₂). -/
theorem pairMass_le_classes (j : ℕ) {P : ℕ} (hP : P ≠ 0) (R z : ℝ) :
    pairMass (support R z) j ≤ ∑ s₁ ∈ P.divisors, ∑ s₂ ∈ P.divisors,
      classKernel j s₁ s₂ * classMass j P (R / s₁) * classMass j P (R / s₂) := by
  have hH : ∀ k₁ k₂, 0 ≤ pairKernel j P k₁ k₂ := fun k₁ k₂ =>
    mul_nonneg (mul_nonneg (ampProd_nonneg _ _) (ampProd_nonneg _ _))
      (prod_nonneg fun p hp => share_nonneg j (Nat.prime_of_mem_primeFactors hp))
  have hsub := support_subset R z
  calc pairMass (support R z) j
      ≤ ∑ k₁ ∈ support R z, ∑ k₂ ∈ support R z, pairKernel j P k₁ k₂ :=
        sum_le_sum fun k₁ h₁ => sum_le_sum fun k₂ h₂ =>
          pairWeight_div_le j P (support_squarefree _ h₁) (support_squarefree _ h₂)
    _ ≤ ∑ k₁ ∈ support R R, ∑ k₂ ∈ support R R, pairKernel j P k₁ k₂ := by
        refine (sum_le_sum fun k₁ _ => sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ => hH _ _).trans ?_
        exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sum_nonneg fun _ _ => hH _ _
    _ ≤ ∑ k₁ ∈ support R R, ∑ s₂ ∈ P.divisors,
          ∑ u₂ ∈ support (R / s₂) (R / s₂) with u₂.Coprime P, pairKernel j P k₁ (s₂ * u₂) :=
        sum_le_sum fun k₁ _ => sum_split hP _ fun _ => hH _ _
    _ ≤ ∑ s₁ ∈ P.divisors, ∑ u₁ ∈ support (R / s₁) (R / s₁) with u₁.Coprime P,
          ∑ s₂ ∈ P.divisors, ∑ u₂ ∈ support (R / s₂) (R / s₂) with u₂.Coprime P,
            pairKernel j P (s₁ * u₁) (s₂ * u₂) :=
        sum_split hP _ fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hH _ _
    _ = _ := by
        refine sum_congr rfl fun s₁ hs₁ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun s₂ hs₂ => ?_
        unfold classMass
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun u₂ hu₂ => sum_congr rfl fun u₁ hu₁ => ?_
        have d₁ := (Nat.mem_divisors.mp hs₁).1
        have d₂ := (Nat.mem_divisors.mp hs₂).1
        have c₁ := (mem_filter.mp hu₁).2
        have c₂ := (mem_filter.mp hu₂).2
        have hgcd : Nat.gcd (Nat.gcd (s₁ * u₁) (s₂ * u₂)) P = Nat.gcd s₁ s₂ := by
          rw [Nat.gcd_assoc, gcd_mul_coprime d₂ c₂,
            Nat.Coprime.gcd_mul_right_cancel s₁ (Nat.Coprime.coprime_dvd_right d₂ c₁)]
        rw [pairKernel, hgcd, ampProd_mul j (Nat.Coprime.coprime_dvd_left d₁ c₁.symm),
          ampProd_mul j (Nat.Coprime.coprime_dvd_left d₂ c₂.symm), classKernel]
        ring

end Legendre.P2.Selberg
