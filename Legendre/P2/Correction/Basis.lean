import Legendre.P2.Selberg.Quadratic

/-!
# Selberg pairing on a divisor-closed support

We use the divisor monomials as coordinates. The basis coefficients at
(d \mid k) are (d\mu(d)), the coefficients of the product of (1-pX_p).
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Legendre.P2.Correction
noncomputable section

open Selberg

/-- The bilinear form with divisibility density (1/[d,e]). -/
def pairing (S T : Finset ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ d ∈ S, ∑ e ∈ T, f d * g e / (d.lcm e : ℝ)

/-- Divisor-sum coordinates for the bilinear form. -/
def transform (S : Finset ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ S with k ∣ d, f d / (d : ℝ)

/-- The common divisors give the polarized Selberg diagonalization, the
two-weight form of `Selberg.quadratic_diagonal` by the same expansion. -/
theorem pairing_diagonal (S T U : Finset ℕ)
    (hS : ∀ d ∈ S, d ≠ 0) (hT : ∀ d ∈ T, d ≠ 0)
    (hU : ∀ a ∈ S, ∀ b ∈ T, ∀ k, k ∣ a.gcd b → k ∈ U) (f g : ℕ → ℝ) :
    pairing S T f g =
      ∑ k ∈ U, (k.totient : ℝ) * transform S f k * transform T g k := by
  unfold pairing
  calc
    _ = ∑ a ∈ S, ∑ b ∈ T, ∑ k ∈ U, if k ∣ a.gcd b then
        (k.totient : ℝ) * (f a / a) * (g b / b) else 0 := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      have hg0 := Nat.gcd_ne_zero_left (n := b) (hS a ha)
      have hfilter : U.filter (· ∣ a.gcd b) = (a.gcd b).divisors := by
        ext d
        simp only [mem_filter, Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2, hg0⟩, fun h => ⟨hU a ha b hb d h.1, h.1⟩⟩
      rw [← sum_filter, ← sum_mul, ← sum_mul, hfilter]
      have hφ : (∑ k ∈ (a.gcd b).divisors, (k.totient : ℝ)) = a.gcd b := by
        exact_mod_cast Nat.sum_totient (a.gcd b)
      rw [hφ]
      have he : (a.gcd b : ℝ) * (a.lcm b : ℝ) = (a : ℝ) * (b : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm a b
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast hS a ha
      have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hT b hb
      have hl0 : (a.lcm b : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero (hS a ha) (hT b hb)
      field_simp
      linear_combination -(f a * g b) * he
    _ = ∑ k ∈ U, ∑ a ∈ S, ∑ b ∈ T, if k ∣ a.gcd b then
        (k.totient : ℝ) * (f a / a) * (g b / b) else 0 := by
      rw [eq_comm, sum_comm, sum_congr rfl fun _ _ => sum_comm]
    _ = _ := by
      refine sum_congr rfl fun k _ => ?_
      symm
      rw [mul_assoc, transform, transform, sum_mul]
      simp_rw [mul_sum, sum_filter, ite_sum_zero, ← ite_and, Nat.dvd_gcd_iff, mul_assoc]

/-- The coefficient at one is the Möbius-weighted sum of the transformed coordinates. -/
theorem sum_transform (S : Finset ℕ)
    (h1 : 1 ∈ S) (hclosed : ∀ k ∈ S, ∀ d, d ∣ k → d ∈ S)
    (hpos : ∀ k ∈ S, k ≠ 0) (f : ℕ → ℝ) :
    (∑ k ∈ S, (μ k : ℝ) * transform S f k) = f 1 := by
  calc
    _ = ∑ d ∈ S, (∑ k ∈ S with k ∣ d, (μ k : ℝ)) * (f d / (d : ℝ)) := by
      simp_rw [transform, mul_sum, sum_mul, sum_filter]
      exact sum_comm
    _ = ∑ d ∈ S, (if d = 1 then (1 : ℝ) else 0) * (f d / (d : ℝ)) := by
      refine sum_congr rfl fun d hd => ?_
      rw [filter_dvd_eq_divisors S hclosed hd (hpos d hd), sum_moebius_divisors_real]
    _ = _ := by simp [ite_mul, h1]

/-- Pairing against the optimum evaluates the constant coefficient divided by the Gram sum. -/
theorem pairing_weight (S : Finset ℕ) (h1 : 1 ∈ S)
    (hclosed : ∀ k ∈ S, ∀ d, d ∣ k → d ∈ S)
    (hsq : ∀ k ∈ S, Squarefree k) (f : ℕ → ℝ) :
    pairing S S (weight S) f = f 1 / gram S := by
  have hpos (k : ℕ) (hk : k ∈ S) := (hsq k hk).ne_zero
  rw [pairing_diagonal S S S hpos hpos
    (fun a ha b _ k hk => hclosed a ha k (hk.trans (Nat.gcd_dvd_left a b))), ← sum_transform S h1 hclosed hpos f,
    sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hφ : (k.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hpos k hk))).ne'
  have hG := (gram_pos S h1).ne'
  rw [transform, weight_transform S hclosed hsq hk, dual]
  field_simp

/-- The coefficients of the squarefree product of the linear factors (1-pX_p). -/
def basis (k d : ℕ) : ℝ := if d ∣ k then (d : ℝ) * μ d else 0

/-- Evaluating the coefficients at the prime-divisibility bits gives the stated product. -/
theorem basis_eval {k : ℕ} (hk : Squarefree k) (m : ℕ) :
    (∑ d ∈ k.divisors with d ∣ m, basis k d) =
      ∏ p ∈ k.primeFactors, (1 - if p ∣ m then (p : ℝ) else 0) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => if d ∣ m then (d : ℝ) else 0, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], ?_⟩
    intro a b hab
    have h : a * b ∣ m ↔ a ∣ m ∧ b ∣ m :=
      ⟨fun h => ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩,
        fun h => hab.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    change (if a * b ∣ m then ((a * b : ℕ) : ℝ) else 0) =
      (if a ∣ m then (a : ℝ) else 0) * (if b ∣ m then (b : ℝ) else 0)
    by_cases ha : a ∣ m <;> by_cases hb : b ∣ m <;> simp [h, ha, hb]
  change _ = ∏ p ∈ k.primeFactors, (1 - f p)
  rw [IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree f hf hk, sum_filter]
  refine sum_congr rfl fun d hd => ?_
  simp only [basis, Nat.dvd_of_mem_divisors hd, ite_true]
  change _ = (μ d : ℝ) * (if d ∣ m then (d : ℝ) else 0)
  rw [mul_ite, mul_zero, mul_comm (μ d : ℝ)]

private theorem basis_eq_inverse {k d : ℕ} (hsq : Squarefree k) :
    basis k d = if d ∣ k then (d : ℝ) * μ (k / d) * μ k else 0 := by
  by_cases hd : d ∣ k
  · have hs : Squarefree (d * (k / d)) := by rwa [Nat.mul_div_cancel' hd]
    have hμ : (μ (k / d) : ℝ) ^ 2 = 1 := by
      exact_mod_cast moebius_sq_eq_one_of_squarefree hs.of_mul_right
    have hm : (μ k : ℝ) = (μ d : ℝ) * (μ (k / d) : ℝ) := by
      have h := isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hs)
      rw [Nat.mul_div_cancel' hd] at h
      exact_mod_cast h
    simp only [basis, hd, ite_true]
    rw [hm]
    calc
      _ = (d : ℝ) * μ d * 1 := by ring
      _ = _ := by rw [← hμ]; ring
  · simp [basis, hd]

private theorem transform_basis (S : Finset ℕ)
    (hclosed : ∀ k ∈ S, ∀ d, d ∣ k → d ∈ S)
    {k t : ℕ} (hk : k ∈ S) (hsq : Squarefree k) :
    transform S (basis k) t = if t = k then (μ k : ℝ) else 0 := by
  have ht : transform S (basis k) t =
      (∑ d ∈ k.divisors, if t ∣ d then (μ (k / d) : ℝ) else 0) * μ k := by
    rw [transform, sum_filter, sum_mul, ← filter_dvd_eq_divisors S hclosed hk hsq.ne_zero,
      sum_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : d ∣ k
    · have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero hsq.ne_zero hd
      simp [basis_eq_inverse hsq, hd, hd0, mul_assoc, ite_mul]
    · simp [basis_eq_inverse hsq, hd]
  rw [ht]
  by_cases htk : t ∣ k
  · have htest : k / t = 1 ↔ t = k := by
      constructor
      · intro h
        simpa [h] using Nat.mul_div_cancel' htk
      · rintro rfl
        exact Nat.div_self (Nat.pos_of_ne_zero hsq.ne_zero)
    have hs : (∑ d ∈ k.divisors, if t ∣ d then (μ (k / d) : ℝ) else 0) =
        ∑ d ∈ (k / t).divisors, (μ d : ℝ) := by
      calc
        _ = ∑ d ∈ k.divisors, (fun e => if e ∣ k / t then (μ e : ℝ) else 0) (k / d) := by
          refine sum_congr rfl fun d hd => ?_
          simp [Nat.div_dvd_div_iff_left (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_divisors hd) htk]
        _ = _ := by
          rw [Nat.sum_div_divisors k (fun e => if e ∣ k / t then (μ e : ℝ) else 0),
            ← sum_filter, Nat.divisors_filter_dvd_of_dvd hsq.ne_zero
            (Nat.div_dvd_of_dvd htk)]
    rw [hs, sum_moebius_divisors_real]
    simp only [htest]
    split <;> simp
  · have hne : t ≠ k := fun h => htk (h ▸ dvd_rfl)
    rw [ite_eq_right hne, sum_eq_zero, zero_mul]
    intro d hd
    exact ite_eq_right fun h => htk (h.trans (Nat.dvd_of_mem_divisors hd))

/-- The squarefree product basis is orthogonal with squared norm `φ(k)`. -/
theorem pairing_basis (S : Finset ℕ)
    (hclosed : ∀ k ∈ S, ∀ d, d ∣ k → d ∈ S)
    (hsq : ∀ k ∈ S, Squarefree k) {k j : ℕ} (hk : k ∈ S) (hj : j ∈ S) :
    pairing S S (basis k) (basis j) = if k = j then (k.totient : ℝ) else 0 := by
  rw [pairing_diagonal S S S (fun a ha => (hsq a ha).ne_zero) (fun a ha => (hsq a ha).ne_zero)
    (fun a ha b _ l hl => hclosed a ha l (hl.trans (Nat.gcd_dvd_left a b)))]
  simp_rw [transform_basis S hclosed hk (hsq k hk), transform_basis S hclosed hj (hsq j hj)]
  rw [sum_eq_single_of_mem k hk]
  · have hμ : (μ k : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree (hsq k hk)
    by_cases h : k = j
    · subst j
      simp only [eq_self, ite_true]
      rw [mul_assoc, ← sq, hμ, mul_one]
    · simp [h]
  · intro b _ hb
    simp [hb]

/-- The normalized Selberg weight expands as the sum of the basis vectors over the Gram sum. -/
theorem weight_eq_sum_basis (S : Finset ℕ) (hsq : ∀ k ∈ S, Squarefree k) (d : ℕ) :
    weight S d = (∑ k ∈ S, basis k d / (k.totient : ℝ)) / gram S := by
  rw [weight, mul_sum, sum_div, sum_filter]
  refine sum_congr rfl fun k hk => ?_
  rw [basis_eq_inverse (hsq k hk)]
  by_cases hd : d ∣ k
  · simp only [hd, ite_true, dual]
    ring
  · simp [hd]

end
end Legendre.P2.Correction
