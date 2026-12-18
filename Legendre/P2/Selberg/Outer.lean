import Legendre.P2.Selberg.Shifts
import Legendre.P2.Greaves.Ledger
import Legendre.P2.Greaves.Singleton

/-!
# Selberg's square for the outer primes

Bound the charges of one outer prime q of the Greaves ledger, summed over S
translates (a+s, b+s], by one Selberg square on a divisor-closed support D
whose primes lie below a cut c ≤ m(q), where m(q) = `P.cut q`
(`charge_le_square`, the joint lemma of the Greaves weights):

* the square summed over the multiples of q in the translates is
  S·(b − a)/(q·G) plus Σ λ_{d₁} λ_{d₂} times the summed floor error for the
  modulus q·[d₁, d₂] (`outer_square_sub`), so at most
  Σ |λ_{d₁} λ_{d₂}|·q·[d₁, d₂]/4 away (`outer_square`);
* each marked prime p < c that the square underpays costs
  [w(p) − K(1 + λ_p)²]₊ times the summed count of the cofactors of q·p free
  of the primes below q (`outer_charge`). Marked primes in [c, m(q)) cost
  nothing, since λ_p = 0 there and w(p) < C_q.

Here λ_d = μ(d)·d/G · Σ_{k ∈ D, d ∣ k} 1/φ(k) (`weight_eq`), so
λ_p = −(p/G) Σ_{k ∈ D, p ∣ k} 1/φ(k) (`weight_prime`).
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Legendre.P2.Selberg

/-- Off a divisor-closed support the weight vanishes. -/
theorem weight_eq_zero (D : Finset ℕ) (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) {d : ℕ}
    (hd : d ∉ D) : weight D d = 0 := by
  unfold weight
  rw [filter_false_of_mem (fun k hk h => hd (hclosed k hk d h)), sum_empty, mul_zero]

/-- At a positive integer the divisor sum of the weights only sees the support. -/
theorem sum_divisors_weight (D : Finset ℕ) (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) {v : ℕ}
    (hv : v ≠ 0) : ∑ d ∈ v.divisors, weight D d = ∑ d ∈ D with d ∣ v, weight D d := by
  symm
  refine sum_subset (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hv⟩) fun d hd hn => ?_
  exact weight_eq_zero D hclosed fun hD => hn (mem_filter.mpr ⟨hD, (Nat.mem_divisors.mp hd).1⟩)

/-- On a squarefree support, λ_d = μ(d)·d/G · Σ_{k ∈ D, d ∣ k} 1/φ(k). -/
theorem weight_eq (D : Finset ℕ) (hsq : ∀ k ∈ D, Squarefree k) (d : ℕ) :
    weight D d = (μ d : ℝ) * d / gram D * ∑ k ∈ D with d ∣ k, 1 / (k.totient : ℝ) := by
  unfold weight dual
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hkD, j, rfl⟩ := mem_filter.mp hk
  have hj := hsq _ hkD
  have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hj.ne_zero)
  have hμ : (μ j : ℝ) ^ 2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree (Squarefree.of_mul_right hj)
  rw [Nat.mul_div_cancel_left j hd,
    isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hj)]
  push_cast
  linear_combination ((d : ℝ) * μ d / (gram D * ((d * j).totient : ℝ))) * hμ

/-- The weight at a prime: λ_p = −(p/G) Σ_{k ∈ D, p ∣ k} 1/φ(k). -/
theorem weight_prime (D : Finset ℕ) (hsq : ∀ k ∈ D, Squarefree k) {p : ℕ} (hp : p.Prime) :
    weight D p = -((p : ℝ) / gram D * ∑ k ∈ D with p ∣ k, 1 / (k.totient : ℝ)) := by
  rw [weight_eq D hsq, moebius_apply_prime hp]
  push_cast
  ring

/-- Every weight off zero has its primes below the cut of the support. -/
theorem weight_support (D : Finset ℕ) (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) {c : ℝ}
    (hc : ∀ k ∈ D, ∀ r ∈ k.primeFactors, (r : ℝ) < c) :
    ∀ d, weight D d ≠ 0 → ∀ r ∈ d.primeFactors, (r : ℝ) < c := fun d hd =>
  hc d (by by_contra h; exact hd (weight_eq_zero D hclosed h))

private theorem square_sum (I D : Finset ℕ) (w : ℕ → ℝ) :
    ∑ v ∈ I, (∑ d ∈ D with d ∣ v, w d) ^ 2 =
      ∑ a ∈ D, ∑ b ∈ D, w a * w b * ((I.filter (Nat.lcm a b ∣ ·)).card : ℝ) := by
  have key : ∀ v, (∑ d ∈ D with d ∣ v, w d) ^ 2 =
      ∑ a ∈ D, ∑ b ∈ D, if Nat.lcm a b ∣ v then w a * w b else 0 := by
    intro v
    rw [sq, sum_mul]
    simp_rw [mul_sum, sum_filter, ite_sum_zero, ← ite_and, Nat.lcm_dvd_iff]
  simp_rw [key]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [card_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

/-- The summed floor error of S translates (a+s, b+s] for the modulus m. -/
noncomputable def shiftRemainder (a b S m : ℕ) : ℝ :=
  ((∑ s ∈ range S, ((b + s) / m - (a + s) / m) : ℕ) : ℝ) - S * (b - a : ℕ) / (m : ℝ)

/-- The summed floor error is at most m/4 (`shift_error`). -/
theorem shiftRemainder_le (a b S m : ℕ) (hab : a ≤ b) : |shiftRemainder a b S m| ≤ (m : ℝ) / 4 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [shiftRemainder]
  have he := (Rat.cast_le (K := ℝ)).mpr (Legendre.P2.Shifts.shift_error a b S m hab hm)
  unfold shiftRemainder
  push_cast at he ⊢
  exact he

/-- **The square on the multiples of q, signed.** Summed over the integers v
of the S translates (a+s, b+s]/q, Selberg's square minus S·(b − a)/(q·G) is
Σ λ_{d₁} λ_{d₂} times the summed floor error for the modulus q·[d₁, d₂]. -/
theorem outer_square_sub (D : Finset ℕ) (h1 : 1 ∈ D) (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (hsq : ∀ k ∈ D, Squarefree k) {q : ℕ} (hq : 0 < q) {a b : ℕ} (hab : a ≤ b) (S : ℕ) :
    ∑ s ∈ range S, ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q), (∑ d ∈ v.divisors, weight D d) ^ 2
        - S * (b - a : ℕ) / (q * gram D) =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, weight D d₁ * weight D d₂ * shiftRemainder a b S (q * Nat.lcm d₁ d₂) := by
  -- the count of multiples of q·[d₁, d₂] in one translate
  have count : ∀ s d₁ d₂, (((Ioc ((a + s) / q) ((b + s) / q)).filter
      (Nat.lcm d₁ d₂ ∣ ·)).card : ℝ) =
        (((b + s) / (q * Nat.lcm d₁ d₂) - (a + s) / (q * Nat.lcm d₁ d₂) : ℕ) : ℝ) := by
    intro s d₁ d₂
    rw [card_multiples _ _ _ (Nat.div_le_div_right (by omega)), Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul]
  have hsum : ∑ s ∈ range S, ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q),
      (∑ d ∈ v.divisors, weight D d) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, weight D d₁ * weight D d₂ *
          ((∑ s ∈ range S, ((b + s) / (q * Nat.lcm d₁ d₂) - (a + s) / (q * Nat.lcm d₁ d₂) : ℕ) :
            ℕ) : ℝ) := by
    have hv : ∀ s, ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q), (∑ d ∈ v.divisors, weight D d) ^ 2 =
        ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q), (∑ d ∈ D with d ∣ v, weight D d) ^ 2 := fun s =>
      sum_congr rfl fun v hv => by
        rw [sum_divisors_weight D hclosed (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hv).1).ne']
    simp_rw [hv, square_sum, count]
    rw [sum_comm]
    refine sum_congr rfl fun d₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d₂ _ => ?_
    rw [← mul_sum, Nat.cast_sum]
  have hmain : (S * (b - a : ℕ) / (q * gram D) : ℝ) =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, weight D d₁ * weight D d₂ *
        (S * (b - a : ℕ) / ((q * Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hG := quadratic_eq D h1 hclosed hsq
    calc (S * (b - a : ℕ) / (q * gram D) : ℝ) = S * (b - a : ℕ) / q * (1 / gram D) := by
          field_simp
      _ = _ := by
        rw [← hG, mul_sum]
        refine sum_congr rfl fun d₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun d₂ _ => ?_
        push_cast
        field_simp
  rw [hsum, hmain, ← sum_sub_distrib]
  refine sum_congr rfl fun d₁ _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d₂ _ => ?_
  rw [← mul_sub, shiftRemainder]

/-- **The square on the multiples of q.** Summed over the integers v of the S
translates (a+s, b+s]/q, Selberg's square is S·(b − a)/(q·G) up to
Σ |λ_{d₁} λ_{d₂}|·q·[d₁, d₂]/4. -/
theorem outer_square (D : Finset ℕ) (h1 : 1 ∈ D) (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (hsq : ∀ k ∈ D, Squarefree k) {q : ℕ} (hq : 0 < q) {a b : ℕ} (hab : a ≤ b) (S : ℕ) :
    |∑ s ∈ range S, ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q), (∑ d ∈ v.divisors, weight D d) ^ 2
        - S * (b - a : ℕ) / (q * gram D)| ≤
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, |weight D d₁ * weight D d₂| * ((q * Nat.lcm d₁ d₂ : ℕ) : ℝ) / 4 := by
  rw [outer_square_sub D h1 hclosed hsq hq hab S]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d₁ _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d₂ _ => ?_)
  rw [abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (shiftRemainder_le a b S _ hab) (abs_nonneg _)

end Legendre.P2.Selberg

namespace Legendre.P2.Greaves
open Legendre.P2.Selberg

/-- A marked prime below the cut m(q) = `P.cut q` is paid in full by C_q ≤ K:
there p²q < D, so w(p) < (U − t_q)/2 ≤ C_q. -/
theorem w_lt_of_lt_cut (P : Params) (h : P.Admissible) {p q : ℕ} (hp : p.Prime) (hzp : P.z ≤ p)
    (hpc : (p : ℝ) < P.cut q) (hq : q.Prime) (hqy : (q : ℝ) < P.y) {K : ℝ}
    (hK : P.C q ≤ K) : P.w p < K := by
  have hD := h.one_lt_D
  have hlogD := Real.log_pos hD
  obtain ⟨-, hpq⟩ := (P.lt_cut_iff h hzp hq.pos).mp hpc
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  -- 2 t_p + t_q < 1
  have h2 : 2 * P.t p + P.t q < 1 := by
    have := Real.log_lt_log (by positivity) hpq
    rw [Real.log_mul (by positivity) hq0.ne', Real.log_pow] at this
    have h3 : (2 * Real.log p + Real.log q) / Real.log P.D < 1 :=
      (div_lt_one hlogD).mpr (by push_cast at this; linarith)
    unfold Params.t
    calc 2 * (Real.log p / Real.log P.D) + Real.log q / Real.log P.D
        = (2 * Real.log p + Real.log q) / Real.log P.D := by ring
      _ < 1 := h3
  -- t_q < U
  have hU : P.t q < P.U := by
    have := Real.log_lt_log hq0 hqy
    rw [Params.y, Real.log_rpow (by linarith)] at this
    exact (div_lt_iff₀ hlogD).mpr this
  have hwq : P.C q ≥ P.U - P.t q := by
    unfold Params.C Params.W
    linarith [P.w_le_linear q]
  have hbal := h.balance
  linarith [P.w_le_linear p]

/-- **Outer charges by one Selberg square.** For an outer prime q and a
divisor-closed squarefree support D with every prime below c ≤ m(q), the
charges of q summed over the translates (a+s, b+s]/q are at most K times the
square's main term plus any bound E for its remainder (`outer_square`, or
`outer_square_moment`), plus the underpaid marked primes p < c. -/
theorem outer_charge (P : Params) (h : P.Admissible) {q : ℕ} (hq : q.Prime) (hzq : P.z ≤ q)
    (hqy : (q : ℝ) < P.y) (D : Finset ℕ) (h1 : 1 ∈ D) (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (hsq : ∀ k ∈ D, Squarefree k) {c : ℝ} (hcD : ∀ k ∈ D, ∀ r ∈ k.primeFactors, (r : ℝ) < c)
    (hc : c ≤ P.cut q) {K : ℝ} (hK : P.C q ≤ K) (a b S : ℕ) {E : ℝ}
    (hE : |∑ s ∈ range S, ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q),
      (∑ d ∈ v.divisors, weight D d) ^ 2 - S * (b - a : ℕ) / (q * gram D)| ≤ E) :
    ∑ s ∈ range S, ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q), P.charge v q ≤
      K * (S * (b - a : ℕ) / (q * gram D) + E) +
      ∑ p ∈ primesIn P.z c, max 0 (P.w p - K * (1 + weight D p) ^ 2) *
        ∑ s ∈ range S,
          ((Legendre.Rough.sift (primesBelow q) ((a + s) / (q * p)) ((b + s) / (q * p))).card : ℝ) := by
  set f : ℕ → ℝ := fun p => max 0 (P.w p - K * (1 + weight D p) ^ 2)
  have hK0 : 0 ≤ K := (P.C_nonneg q).trans hK
  have hl := weight_support D hclosed hcD
  -- pointwise joint lemma, then sum over v and over the translates
  have step : ∀ s, ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q), P.charge v q ≤
      K * ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q), (∑ d ∈ v.divisors, weight D d) ^ 2 +
      ∑ p ∈ primesIn P.z (P.cut q), f p *
        ((Legendre.Rough.sift (primesBelow q) ((a + s) / (q * p)) ((b + s) / (q * p))).card : ℝ) := by
    intro s
    have hf := sum_factors ((a + s) / q) ((b + s) / q) P.z (P.cut q) (fun p r => f p * I r q)
    calc ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q), P.charge v q
        ≤ ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q), (K * (∑ d ∈ v.divisors, weight D d) ^ 2 +
            ∑ p ∈ factorsBetween v P.z (P.cut q), f p * I (v / p) q) :=
          sum_le_sum fun v hv => charge_le_square P v q
            (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hv).1) hzq
            K hK c hc (weight D) (weight_one D h1 hsq) hl
      _ = _ := by
          rw [sum_add_distrib, ← mul_sum, hf]
          congr 1
          refine sum_congr rfl fun p _ => ?_
          rw [← mul_sum, sum_I, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  -- marked primes in [c, m(q)) cost nothing
  have hdrop : ∀ s, ∑ p ∈ primesIn P.z (P.cut q), f p *
      ((Legendre.Rough.sift (primesBelow q) ((a + s) / (q * p)) ((b + s) / (q * p))).card : ℝ) =
      ∑ p ∈ primesIn P.z c, f p *
        ((Legendre.Rough.sift (primesBelow q) ((a + s) / (q * p)) ((b + s) / (q * p))).card : ℝ) := by
    intro s
    symm
    refine sum_subset (fun p hp => ?_) fun p hp hn => ?_
    · obtain ⟨hpp, hzp, hpc⟩ := mem_primesIn.mp hp
      exact mem_primesIn.mpr ⟨hpp, hzp, hpc.trans_le hc⟩
    · obtain ⟨hpp, hzp, hpc⟩ := mem_primesIn.mp hp
      have hcp : c ≤ p := le_of_not_gt fun hlt => hn (mem_primesIn.mpr ⟨hpp, hzp, hlt⟩)
      have hw0 : weight D p = 0 := by
        by_contra hne
        exact (hl p hne p (Nat.mem_primeFactors_of_ne_zero hpp.ne_zero |>.mpr
          ⟨hpp, dvd_rfl⟩)).not_ge hcp
      have hw := w_lt_of_lt_cut P h hpp hzp hpc hq hqy hK
      simp only [f, hw0, add_zero, one_pow, mul_one, max_eq_left (by linarith : P.w p - K ≤ 0),
        zero_mul]
  calc ∑ s ∈ range S, ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q), P.charge v q
      ≤ ∑ s ∈ range S, (K * ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q),
          (∑ d ∈ v.divisors, weight D d) ^ 2 +
          ∑ p ∈ primesIn P.z c, f p *
            ((Legendre.Rough.sift (primesBelow q) ((a + s) / (q * p)) ((b + s) / (q * p))).card :
              ℝ)) := sum_le_sum fun s _ => (step s).trans_eq (by rw [hdrop])
    _ = K * ∑ s ∈ range S, ∑ v ∈ Ioc ((a + s) / q) ((b + s) / q),
          (∑ d ∈ v.divisors, weight D d) ^ 2 +
        ∑ p ∈ primesIn P.z c, f p * ∑ s ∈ range S,
          ((Legendre.Rough.sift (primesBelow q) ((a + s) / (q * p)) ((b + s) / (q * p))).card :
            ℝ) := by
        rw [sum_add_distrib, ← mul_sum, sum_comm]
        simp_rw [mul_sum]
    _ ≤ _ := by
        gcongr
        linarith [(abs_le.mp hE).2]

end Legendre.P2.Greaves
