import Legendre.Research
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals

/-!
# A positive proportion of prime-rich square windows

This is an unconditional theorem about the same open windows as Legendre's
conjecture. It does not show that *every* window contains a prime.

The lower bound for the whole block comes from `Legendre.band_lower_bound`.
To upper-bound the number of primes in one window, use a quadratic sieve
weight over the rationals. For a cutoff `D` put

* `cₐ = ∑_{a ∣ d, d ≤ D} μ(d) μ(d/a) / d`, and
* `S(n) = ∑_{a ∣ n, a ≤ D} a cₐ`.

On primes greater than `D`, the score `S` equals `M = ∑_{d ≤ D} μ(d)²/d`.
Möbius inversion gives `∑_{k ∣ a, a ≤ D} cₐ = μ(k)/k`. Expanding the second
moment on any interval of length `H`, then using the divisor expansion of
the gcd, gives a main term at most `H M`. Rounding the counts of multiples
costs at most `(∑ |a cₐ|)² ≤ 4 D²`. A squarefree decomposition bounds `M`
below by half the harmonic sum.

With `D` a power of two on the scale of `√x`, this controls the largest
individual contribution to the block. The final counting argument and
explicit small cases yield `many_prime_rich_windows`.
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace Legendre.Density

/-- The diagonalizing coefficients of a finite upper-bound sieve. -/
private def coeff (D a : ℕ) : ℚ :=
  ∑ d ∈ Ioc 0 D, if a ∣ d then (μ d : ℚ) / d * μ (d / a) else 0

/-- Value of the sieve weight on a prime above the cutoff. -/
private def mass (D : ℕ) : ℚ :=
  ∑ d ∈ Ioc 0 D, (μ d : ℚ) ^ 2 / d

private def weight (D a : ℕ) : ℚ := a * coeff D a

private def score (D n : ℕ) : ℚ :=
  ∑ a ∈ Ioc 0 D, if a ∣ n then weight D a else 0

private lemma divisors_in_range {d D : ℕ} (hd : d ∈ Ioc 0 D) :
    {a ∈ Ioc 0 D | a ∣ d} = d.divisors := by
  obtain ⟨hd0, hD⟩ := mem_Ioc.mp hd
  ext a
  rw [mem_filter, mem_Ioc, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2, hd0.ne'⟩, fun h =>
    ⟨⟨Nat.pos_of_dvd_of_pos h.1 hd0, (Nat.le_of_dvd hd0 h.1).trans hD⟩, h.1⟩⟩

private lemma moebius_orthogonality {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (∑ a ∈ d.divisors, (μ (d / a) : ℚ) * (if k ∣ a then (1 : ℚ) else 0)) =
      if d = k then 1 else 0 := by
  have inv : ∀ n > 0, (∑ i ∈ n.divisors, if i = k then (1 : ℚ) else 0) =
      if k ∣ n then 1 else 0 := by
    intro n hn
    simp [Nat.mem_divisors, hn.ne']
  have T := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => if i = k then (1 : ℚ) else 0)
    (g := fun n => if k ∣ n then (1 : ℚ) else 0)).mp inv d hd
  rw [Nat.sum_divisorsAntidiagonal' (fun a b =>
    (μ a : ℚ) * (if k ∣ b then (1 : ℚ) else 0))] at T
  exact T

private lemma projected {k D : ℕ} (hk : k ∈ Ioc 0 D) :
    (∑ a ∈ Ioc 0 D, if k ∣ a then coeff D a else 0) = (μ k : ℚ) / k := by
  rw [← sum_filter]
  unfold coeff
  rw [sum_comm]
  calc
    _ = ∑ d ∈ Ioc 0 D, (μ d : ℚ) / d * (if d = k then 1 else 0) := by
      apply sum_congr rfl
      intro d hd
      rw [← moebius_orthogonality (mem_Ioc.mp hd).1 k,
        ← divisors_in_range hd, mul_sum, sum_filter, sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases h : k ∣ a <;> by_cases h' : a ∣ d <;> simp [h, h']
    _ = _ := by simp [mul_ite, hk]

private lemma weight_one (D : ℕ) : weight D 1 = mass D := by
  simp only [weight, coeff, mass, Nat.cast_one, one_mul, one_dvd, if_true, Nat.div_one]
  apply sum_congr rfl
  intro d hd
  ring

private lemma score_prime {p D : ℕ} (hD : 1 ≤ D) (hp : Nat.Prime p) (h : D < p) :
    score D p = mass D := by
  unfold score
  rw [sum_eq_single_of_mem 1 (mem_Ioc.mpr ⟨by decide, hD⟩)]
  · simp [weight_one]
  · intro a ha hne
    have han := (mem_Ioc.mp ha).2
    exact if_neg (by rw [Nat.dvd_prime hp]; omega)

private lemma main_diagonal (D : ℕ) :
    (∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 D,
      coeff D a * coeff D b * (a.gcd b : ℚ)) =
    ∑ k ∈ Ioc 0 D, ((μ k : ℚ) / k) ^ 2 * k.totient := by
  let f (k a : ℕ) := if k ∣ a then coeff D a else 0
  calc
    _ = ∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 D,
        ∑ k ∈ Ioc 0 D, f k a * f k b * (k.totient : ℚ) := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
      obtain ⟨ha0, haD⟩ := mem_Ioc.mp ha
      have hg : a.gcd b ∈ Ioc 0 D :=
        mem_Ioc.mpr ⟨Nat.gcd_pos_of_pos_left b ha0,
          (Nat.le_of_dvd ha0 (Nat.gcd_dvd_left a b)).trans haD⟩
      have ht : (a.gcd b : ℚ) = ∑ k ∈ (a.gcd b).divisors, (k.totient : ℚ) := by
        rw [← Nat.cast_sum, Nat.sum_totient]
      rw [ht, ← divisors_in_range hg, mul_sum, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : k ∣ a <;> by_cases h' : k ∣ b <;> simp [f, Nat.dvd_gcd_iff, h, h']
    _ = ∑ k ∈ Ioc 0 D, ∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 D,
        f k a * f k b * (k.totient : ℚ) := by
      conv_lhs =>
        arg 2
        ext a
        rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun k hk => ?_
      rw [← projected hk, pow_two, sum_mul_sum, sum_mul]
      simp only [f, sum_mul]

private lemma main_le_mass (D : ℕ) :
    (∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 D,
      coeff D a * coeff D b * (a.gcd b : ℚ)) ≤ mass D := by
  rw [main_diagonal]
  refine sum_le_sum fun k hk => ?_
  have hk0 : 0 < (k : ℚ) := by exact_mod_cast (mem_Ioc.mp hk).1
  calc
    _ ≤ ((μ k : ℚ) / k) ^ 2 * (k : ℚ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le k) (sq_nonneg _)
    _ = _ := by field_simp

private lemma count_multiples (x H l : ℕ) :
    #{n ∈ Ioc x (x + H) | l ∣ n} + x / l = (x + H) / l := by
  have hs := sum_Ioc_consecutive (fun n => if l ∣ n then (1 : ℕ) else 0)
    (Nat.zero_le x) (Nat.le_add_right x H)
  rw [add_comm]
  simpa only [← sum_filter, sum_const, smul_eq_mul, mul_one, Nat.Ioc_filter_dvd_card_eq_div] using hs

private lemma multiple_error (x H : ℕ) {l : ℕ} (hl : 0 < l) :
    |(#{n ∈ Ioc x (x + H) | l ∣ n} : ℚ) - H / (l : ℚ)| ≤ 1 := by
  have east := Nat.div_mul_le_self (x + H) l
  have west := Nat.div_mul_le_self x l
  have east' := Nat.lt_div_mul_add (a := x + H) hl
  have west' := Nat.lt_div_mul_add (a := x) hl
  rw [← count_multiples, Nat.add_mul] at east east'
  have hl' : 0 < (l : ℚ) := by exact_mod_cast hl
  rw [sub_div' hl'.ne', abs_le, le_div_iff₀ hl', div_le_iff₀ hl']
  have h1 : H ≤ #{n ∈ Ioc x (x + H) | l ∣ n} * l + l := by omega
  have h2 : #{n ∈ Ioc x (x + H) | l ∣ n} * l ≤ H + l := by omega
  constructor
  · have hc : (H : ℚ) ≤ (#{n ∈ Ioc x (x + H) | l ∣ n} : ℚ) * l + l := by exact_mod_cast h1
    linarith
  · have hc : (#{n ∈ Ioc x (x + H) | l ∣ n} : ℚ) * l ≤ H + (l : ℚ) := by exact_mod_cast h2
    linarith

private lemma pair_main (D H : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    weight D a * weight D b * (H / (a.lcm b : ℚ)) =
      H * (coeff D a * coeff D b * (a.gcd b : ℚ)) := by
  have hl : 0 < (a.lcm b : ℚ) := by exact_mod_cast Nat.lcm_pos ha hb
  have hgl : (a.gcd b : ℚ) * a.lcm b = (a : ℚ) * b := by exact_mod_cast Nat.gcd_mul_lcm a b
  unfold weight
  rw [← mul_div_assoc, div_eq_iff hl.ne']
  calc
    _ = H * (coeff D a * coeff D b) * ((a : ℚ) * b) := by ring
    _ = _ := by rw [← hgl]; ring

private lemma pair_bound (D x H : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∑ n ∈ Ioc x (x + H),
      (if a ∣ n then weight D a else 0) * (if b ∣ n then weight D b else 0)) ≤
    H * (coeff D a * coeff D b * (a.gcd b : ℚ)) + |weight D a| * |weight D b| := by
  let c : ℚ := #{n ∈ Ioc x (x + H) | a.lcm b ∣ n}
  have hw :
      (∑ n ∈ Ioc x (x + H),
        (if a ∣ n then weight D a else 0) * (if b ∣ n then weight D b else 0)) =
      weight D a * weight D b * c := by
    unfold c
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : a ∣ n <;> by_cases h' : b ∣ n <;> simp [h, h', Nat.lcm_dvd_iff]
  rw [hw, ← pair_main D H ha hb, ← sub_le_iff_le_add', ← mul_sub, ← abs_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (multiple_error x H (Nat.lcm_pos ha hb))

private lemma reciprocal_squares (D : ℕ) :
    (∑ a ∈ Ioc 0 D, 1 / (a : ℚ) ^ 2) ≤ 2 := by
  suffices (∑ a ∈ Ioc 0 D, 1 / (a : ℚ) ^ 2) ≤ 2 - 1 / (D : ℚ) from
    this.trans (sub_le_self _ (div_nonneg zero_le_one (Nat.cast_nonneg _)))
  induction D with
  | zero => norm_num
  | succ D ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le D)]
    by_cases hz : D = 0
    · subst D; norm_num
    have hD : 0 < (D : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    push_cast
    have hl : 1 / ((D : ℚ) + 1) ^ 2 ≤ 1 / (D : ℚ) - 1 / ((D : ℚ) + 1) := by
      field_simp
      linarith
    linarith

private lemma abs_weight_le (D a : ℕ) :
    |weight D a| ≤ ∑ d ∈ Ioc 0 D, if a ∣ d then (a : ℚ) / d else 0 := by
  unfold weight coeff
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  split
  · have hμ : |(μ d : ℚ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hμ' : |(μ (d / a) : ℚ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d / a)
    rw [show (a : ℚ) * ((μ d : ℚ) / d * μ (d / a)) =
        (a : ℚ) / d * ((μ d : ℚ) * μ (d / a)) by ring,
      abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg d))]
    exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_le_one₀ hμ (abs_nonneg _) hμ')
  · simp

private lemma reciprocal_divisors {d D : ℕ} (hd : d ∈ Ioc 0 D) :
    (∑ a ∈ Ioc 0 D, if a ∣ d then (a : ℚ) / d else 0) =
    ∑ a ∈ Ioc 0 D, if a ∣ d then 1 / (a : ℚ) else 0 := by
  rw [← sum_filter, ← sum_filter, divisors_in_range hd, ← Nat.sum_div_divisors d (fun a =>
    1 / (a : ℚ))]
  refine sum_congr rfl fun a ha => ?_
  have hd0 := (mem_Ioc.mp hd).1
  have had := (Nat.mem_divisors.mp ha).1
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd0
  have hdv : 0 < ((d / a : ℕ) : ℚ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hd0 had) (Nat.pos_of_mem_divisors ha)
  rw [div_eq_div_iff hd'.ne' hdv.ne', one_mul]
  exact_mod_cast Nat.mul_div_cancel' had

private lemma weight_error (D : ℕ) :
    (∑ a ∈ Ioc 0 D, |weight D a|) ≤ 2 * D := by
  calc
    _ ≤ ∑ a ∈ Ioc 0 D, ∑ d ∈ Ioc 0 D, if a ∣ d then (a : ℚ) / d else 0 :=
      sum_le_sum fun a _ => abs_weight_le D a
    _ = ∑ a ∈ Ioc 0 D, ∑ d ∈ Ioc 0 D, if a ∣ d then 1 / (a : ℚ) else 0 := by
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ hd => reciprocal_divisors hd
    _ ≤ (D : ℚ) * ∑ a ∈ Ioc 0 D, 1 / (a : ℚ) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
      have ha' : 0 < (a : ℚ) := by exact_mod_cast (mem_Ioc.mp ha).1
      field_simp
      exact_mod_cast Nat.div_mul_le_self D a
    _ ≤ _ := by
      rw [mul_comm (2 : ℚ)]
      exact mul_le_mul_of_nonneg_left (reciprocal_squares D) (by positivity)

private lemma energy (D x H : ℕ) :
    (∑ n ∈ Ioc x (x + H), score D n ^ 2) ≤ H * mass D + (2 * (D : ℚ)) ^ 2 := by
  let f (a n : ℕ) := if a ∣ n then weight D a else 0
  calc
    _ = ∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 D, ∑ n ∈ Ioc x (x + H), f a n * f b n := by
      simp only [score, pow_two, sum_mul_sum, f]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
    _ ≤ ∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 D,
        (H * (coeff D a * coeff D b * (a.gcd b : ℚ)) + |weight D a| * |weight D b|) := by
      exact sum_le_sum fun a ha => sum_le_sum fun b hb =>
        pair_bound D x H (mem_Ioc.mp ha).1 (mem_Ioc.mp hb).1
    _ = H * (∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 D, coeff D a * coeff D b * (a.gcd b : ℚ)) +
        (∑ a ∈ Ioc 0 D, |weight D a|) ^ 2 := by
      rw [pow_two, sum_mul_sum]
      simp only [sum_add_distrib, mul_sum]
    _ ≤ _ := by
      refine add_le_add (mul_le_mul_of_nonneg_left (main_le_mass D) (by positivity)) ?_
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (weight_error D) 2

/-- A second-moment sieve bound valid on every interval above the cutoff. -/
private lemma sifted {x H D : ℕ} (hD : 1 ≤ D) (hx : D ≤ x) :
    (#{p ∈ Ioc x (x + H) | Nat.Prime p} : ℚ) * mass D ^ 2 ≤
      H * mass D + (2 * (D : ℚ)) ^ 2 := by
  calc
    _ = ∑ p ∈ Ioc x (x + H) with Nat.Prime p, score D p ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hp', hpr⟩ := mem_filter.mp hp
      rw [score_prime hD hpr (hx.trans_lt (mem_Ioc.mp hp').1)]
    _ ≤ ∑ p ∈ Ioc x (x + H), score D p ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := energy D x H

private lemma dyadic_harmonic (k : ℕ) :
    ((k : ℚ) + 2) / 2 ≤ ∑ m ∈ Ioc 0 (2 ^ k : ℕ), 1 / (m : ℚ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hsplit : (2 : ℕ)^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← sum_Ioc_consecutive _ (Nat.zero_le _) hsplit]
    have hstep : (1 : ℚ) / 2 ≤ ∑ m ∈ Ioc (2 ^ k : ℕ) (2 ^ (k+1)), 1 / (m : ℚ) := by
      calc
        _ = ∑ _m ∈ Ioc (2 ^ k : ℕ) (2 ^ (k+1)), 1 / ((2 ^ (k+1) : ℕ) : ℚ) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, pow_succ,
            show (2 : ℕ)^k * 2 - 2^k = 2^k by omega]
          push_cast
          field_simp
        _ ≤ _ := by
          apply sum_le_sum
          intro m hm
          obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
          have hmpos : 0 < m := (Nat.zero_le _).trans_lt hl
          gcongr
    push_cast
    linarith

private lemma harmonic_le_mass_times_sq (D : ℕ) :
    (∑ m ∈ Ioc 0 D, 1 / (m : ℚ)) ≤
      mass D * (∑ b ∈ Ioc 0 D, 1 / (b : ℚ) ^ 2) := by
  classical
  have hex : ∀ m : ℕ, ∃ ab : ℕ × ℕ, ab.2 ^ 2 * ab.1 = m ∧ Squarefree ab.1 := by
    intro m
    obtain ⟨a,b,he,hf⟩ := Nat.sq_mul_squarefree m
    exact ⟨(a,b),he,hf⟩
  let f (m : ℕ) := Classical.choose (hex m)
  have hs (m : ℕ) : (f m).2 ^ 2 * (f m).1 = m ∧ Squarefree (f m).1 :=
    Classical.choose_spec (hex m)
  have hi : Set.InjOn f (↑(Ioc 0 D)) := by
    intro m _ n _ he
    calc
      m = (f m).2 ^ 2 * (f m).1 := (hs m).1.symm
      _ = (f n).2 ^ 2 * (f n).1 := by rw [he]
      _ = n := (hs n).1
  have hsub : (Ioc 0 D).image f ⊆ (Ioc 0 D ×ˢ Ioc 0 D) := by
    intro ab hab
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hab
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    rw [← (hs m).1] at hl hu
    have hp := Nat.pos_of_mul_pos_left hl
    have hq := Nat.pos_of_mul_pos_right hl
    have hb : 0 < (f m).2 := Nat.pos_of_ne_zero (fun he => by simp [he] at hq)
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hp, (Nat.le_mul_of_pos_left _ hq).trans hu⟩,
      mem_Ioc.mpr ⟨hb, (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
        ((Nat.le_mul_of_pos_right _ hp).trans hu)⟩⟩
  let w (ab : ℕ × ℕ) := (μ ab.1 : ℚ)^2 / ab.1 * (1 / (ab.2 : ℚ)^2)
  calc
    _ = ∑ ab ∈ (Ioc 0 D).image f, w ab := by
      rw [sum_image hi]
      refine sum_congr rfl fun m _ => ?_
      have he : (μ (f m).1 : ℚ)^2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hs m).2
      have hm : (m : ℚ) = ((f m).2 : ℚ)^2 * (f m).1 := by exact_mod_cast (hs m).1.symm
      dsimp only [w]
      rw [he, hm, ← mul_div_mul_comm, one_mul, mul_comm]
    _ ≤ ∑ ab ∈ (Ioc 0 D ×ˢ Ioc 0 D), w ab := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro ab _ _
      dsimp only [w]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (div_nonneg zero_le_one (sq_nonneg _))
    _ = _ := by rw [mass, sum_product, sum_mul_sum]

private lemma mass_lower (k : ℕ) : ((k : ℚ) + 2) / 4 ≤ mass (2 ^ k) := by
  have hmass : 0 ≤ mass (2 ^ k) := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have h := (dyadic_harmonic k).trans ((harmonic_le_mass_times_sq _).trans
    (mul_le_mul_of_nonneg_left (reciprocal_squares _) hmass))
  linarith


private lemma window_eq (n : ℕ) :
    windowPrimes n = {p ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) | Nat.Prime p} := by
  ext p
  have he : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  simp only [windowPrimes, mem_filter, mem_Ioo, mem_Ioc, he, Nat.lt_succ_iff]

private lemma window_scale_bound {x n k : ℕ} (hn : n ∈ Ico x (2 * x))
    (hk : 3 ≤ k) (hx : 4 ^ (k + 1) ≤ x) :
    (k + 2) * (windowPrimes n).card ≤ 20 * x := by
  obtain ⟨hn₁, hn₂⟩ := mem_Ico.mp hn
  have hm := mass_lower k
  have hD : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
  have he : (2 * (2 : ℕ) ^ k) ^ 2 = 4 ^ (k + 1) := by
    rw [← Nat.pow_succ', ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  have hDx : (2 * (2 : ℕ) ^ k) ^ 2 ≤ x := he.trans_le hx
  have hcut : (2 : ℕ) ^ k ≤ n ^ 2 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (2 * (2 : ℕ) ^ k)
    have := Nat.le_self_pow (by decide : 2 ≠ 0) n
    omega
  have hcount := sifted (H := 2 * n) hD hcut
  rw [← window_eq n] at hcount
  have hdx : (2 * ((2 ^ k : ℕ) : ℚ)) ^ 2 ≤ (x : ℚ) := by exact_mod_cast hDx
  have hm' : 1 ≤ mass (2 ^ k) := by
    have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  have hnon := le_trans zero_le_one hm'
  have hn' : 2 * (n : ℚ) ≤ 4 * x := by exact_mod_cast (show 2 * n ≤ 4 * x by omega)
  have hlinear : ((windowPrimes n).card : ℚ) * mass (2 ^ k) ≤ 5 * x := by
    apply le_of_mul_le_mul_right _ (lt_of_lt_of_le zero_lt_one hm')
    rw [mul_assoc, ← pow_two]
    have hprod := mul_le_mul_of_nonneg_right hn' hnon
    have hadd := mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg x : (0 : ℚ) ≤ x)
    push_cast only [Nat.cast_mul, Nat.cast_ofNat] at hcount
    linarith only [hcount, hdx, hprod, hadd]
  have hl := mul_le_mul_of_nonneg_left hm
    (Nat.cast_nonneg (windowPrimes n).card : (0 : ℚ) ≤ (windowPrimes n).card)
  have : ((k : ℚ) + 2) * (windowPrimes n).card ≤ 20 * x := by linarith only [hl, hlinear]
  exact_mod_cast this

/-- The nonempty prime windows counted below satisfy a quantitative
lower bound, rather than merely containing one prime. -/
def richWindows (x : ℕ) : Finset ℕ :=
  {n ∈ Ico x (2 * x) | x ≤ 4 * (Nat.log 2 x + 2) * (windowPrimes n).card}

theorem holdsAt_of_mem_richWindows {x n : ℕ} (h : n ∈ richWindows x) : HoldsAt n := by
  obtain ⟨hmem, hcard⟩ := mem_filter.mp h
  have hn := mem_Ico.mp hmem
  apply holdsAt_iff_windowPrimes_nonempty.mpr
  apply card_pos.mp
  by_contra hc
  rw [show (windowPrimes n).card = 0 by omega, Nat.mul_zero] at hcard
  omega

private lemma scale {x : ℕ} (hx : 256 ≤ x) :
    ∃ k : ℕ, 3 ≤ k ∧ 4 ^ (k + 1) ≤ x ∧ Nat.log 2 x + 2 ≤ 2 * k + 5 := by
  have hxl : 4 ≤ Nat.log 4 x := Nat.le_log_of_pow_le (by decide)
    ((by decide : (4 : ℕ) ^ 4 ≤ 256).trans hx)
  let k := Nat.log 4 x - 1
  have hke : k + 1 = Nat.log 4 x := by dsimp [k]; omega
  have hu : x < 2 ^ (2 * (k + 2)) := by
    rw [Nat.pow_mul, show k + 2 = (Nat.log 4 x).succ by omega]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 4) x
  have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) hu
  refine ⟨k, by omega, ?_, by omega⟩
  rw [hke]
  exact Nat.pow_log_le_self _ (by omega)

private lemma threshold (k : ℕ) (hk : 3 ≤ k) :
    16 * (2 * k + 5) + 1 ≤ 4 ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [Nat.pow_succ]
    omega

private lemma large_band_estimates {x : ℕ} (hx : 256 ≤ x) :
    16 * ((Nat.log 2 x + 2) * (1 + x)) ≤ x ^ 2 ∧
      ∀ n ∈ Ico x (2 * x), (Nat.log 2 x + 2) * (windowPrimes n).card ≤ 44 * x := by
  obtain ⟨k, hk, hpow, hr⟩ := scale hx
  have ht := (threshold k hk).trans hpow
  constructor
  · have h := Nat.mul_le_mul_right (1 + x)
      (by omega : 16 * (Nat.log 2 x + 2) + 1 ≤ x)
    nlinarith only [h]
  · intro n hn
    have hc := window_scale_bound hn hk hpow
    have hm := Nat.mul_le_mul_right (windowPrimes n).card
      (by omega : 5 * (Nat.log 2 x + 2) ≤ 11 * (k + 2))
    nlinarith only [hc, hm]

private lemma medium_band_estimates {x : ℕ} (hx : 64 ≤ x) (hsmall : x < 256) :
    16 * ((Nat.log 2 x + 2) * (1 + x)) ≤ 3 * x ^ 2 ∧
      ∀ n ∈ Ico x (2 * x), (Nat.log 2 x + 2) * (windowPrimes n).card ≤ 36 * x := by
  have hr : Nat.log 2 x < 8 :=
    Nat.log_lt_of_lt_pow (by omega) (by exact hsmall : x < 2 ^ 8)
  constructor
  · have h := Nat.mul_le_mul_right (1 + x) (show Nat.log 2 x + 2 ≤ 9 by omega)
    nlinarith
  · intro n hn
    have hc : (windowPrimes n).card ≤ 2 * n := by
      rw [window_eq]
      exact (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    have hlt := (mem_Ico.mp hn).2
    exact (Nat.mul_le_mul (by omega : Nat.log 2 x + 2 ≤ 9)
      (by omega : (windowPrimes n).card ≤ 4 * x)).trans (by omega)

private lemma aggregate {x c : ℕ}
    (h : ∀ n ∈ Ico x (2 * x), (Nat.log 2 x + 2) * (windowPrimes n).card ≤ c * x) :
    4 * (Nat.log 2 x + 2) * (bandPrimes x).card ≤
      x ^ 2 + (richWindows x).card * (4 * (c * x)) := by
  rw [band_card_eq_sum, mul_sum]
  calc
    _ ≤ ∑ n ∈ Ico x (2 * x),
        (x + if x ≤ 4 * (Nat.log 2 x + 2) * (windowPrimes n).card then 4 * (c * x) else 0) := by
      refine sum_le_sum fun n hn => ?_
      split
      · rw [Nat.mul_assoc]
        have := h n hn
        omega
      · omega
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ico,
        show 2 * x - x = x by omega, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, Nat.pow_two]
      rfl

private lemma rich_many_large {x : ℕ} (hx : 64 ≤ x) : x < 64 * (richWindows x).card := by
  have hl := band_lower_bound (by omega : 2 ≤ x)
    (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x))
  change x ^ 2 < (Nat.log 2 x + 2) * (1 + x + (bandPrimes x).card) at hl
  apply Nat.lt_of_mul_lt_mul_right (a := x)
  by_cases hlarge : 256 ≤ x
  · obtain ⟨hover, hupper⟩ := large_band_estimates hlarge
    have hag := aggregate hupper
    nlinarith only [hover, hl, hag]
  · obtain ⟨hover, hupper⟩ := medium_band_estimates hx (by omega)
    have hag := aggregate hupper
    nlinarith only [hover, hl, hag]

private lemma tiny_window {x : ℕ} (hx : 0 < x) (hs : x < 10) :
    (richWindows x).Nonempty := by
  have hex : ∃ n ∈ Ico x (2 * x), HoldsAt n := by
    by_cases h1 : x = 1
    · exact ⟨1, mem_Ico.mpr (by omega), 2, Nat.prime_two, by decide, by decide⟩
    by_cases h2 : x = 2
    · exact ⟨2, mem_Ico.mpr (by omega), 5, Nat.prime_five, by decide, by decide⟩
    by_cases h4 : x ≤ 4
    · exact ⟨4, mem_Ico.mpr (by omega), 17, by decide, by decide, by decide⟩
    exact ⟨9, mem_Ico.mpr (by omega), 83, by decide, by decide, by decide⟩
  obtain ⟨n, hn, hprime⟩ := hex
  have hcard := card_pos.mpr (holdsAt_iff_windowPrimes_nonempty.mp hprime)
  have he : x ≤ 4 * (Nat.log 2 x + 2) := by
    by_cases h : x < 2
    · omega
    have := Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ x)
    omega
  exact ⟨n, mem_filter.mpr ⟨hn, he.trans (Nat.le_mul_of_pos_right _ hcard)⟩⟩

private lemma rich_nonempty_small {x : ℕ} (hx : 0 < x) (hsm : x < 64) :
    (richWindows x).Nonempty := by
  by_cases ht : x < 10
  · exact tiny_window hx ht
  let r := Nat.log 2 x + 1
  let k := x / (4 * (r + 1))
  have hr : r + 1 ≤ 7 := by
    have := Nat.log_lt_of_lt_pow hx.ne' (by exact hsm : x < 2 ^ 6)
    dsimp [r]
    omega
  have hks : k * (4 * (r + 1)) ≤ x := Nat.div_mul_le_self x _
  have hk : (k + 1) * (r + 1) < x := by nlinarith
  have hxr : x ≤ 2 ^ r := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le
  obtain ⟨n, lo, hi, hmany⟩ := many_primes_in_some_window (by omega : 2 ≤ x) hxr hk
  refine ⟨n, mem_filter.mpr ⟨mem_Ico.mpr ⟨lo, hi⟩, ?_⟩⟩
  have hnext : x < k * (4 * (r + 1)) + 4 * (r + 1) := Nat.lt_div_mul_add (by omega)
  change x ≤ 4 * (r + 1) * (windowPrimes n).card
  exact (by rw [Nat.mul_succ, Nat.mul_comm _ k]; exact hnext.le :
    x ≤ 4 * (r + 1) * (k + 1)).trans (Nat.mul_le_mul_left _ hmany)

/-- **Uniform positive proportion of prime-rich square windows.**
For every `x`, at least `x/64` of the indices `x ≤ n < 2*x` have at least
`x/(4(⌊log₂ x⌋ + 2))` distinct primes strictly between `n²` and `(n+1)²`.
All constants apply without an asymptotic threshold or prime-gap hypothesis. -/
theorem many_prime_rich_windows (x : ℕ) : x ≤ 64 * (richWindows x).card := by
  by_cases h : 64 ≤ x
  · exact (rich_many_large h).le
  by_cases hx : 0 < x
  · have := card_pos.mpr (rich_nonempty_small hx (by omega))
    omega
  omega

/-- A pointwise upper bound for every window in a dyadic block. -/
theorem window_upper_in_band {x n : ℕ} (hn : n ∈ Ico x (2 * x)) :
    (Nat.log 2 x + 2) * (windowPrimes n).card ≤ 44 * x := by
  by_cases hx : 256 ≤ x
  · exact (large_band_estimates hx).2 n hn
  by_cases h0 : x = 0
  · subst x
    simp at hn
  have hr : Nat.log 2 x < 8 :=
    Nat.log_lt_of_lt_pow h0 (by omega : x < 2 ^ 8)
  have hc : (windowPrimes n).card ≤ 2 * n := by
    rw [window_eq]
    exact (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
  have hlt := (mem_Ico.mp hn).2
  exact (Nat.mul_le_mul (by omega : Nat.log 2 x + 2 ≤ 9)
    (by omega : (windowPrimes n).card ≤ 4 * x)).trans (by omega)

private lemma reciprocal_squares_sharp (D : ℕ) :
    (∑ a ∈ Ioc 0 D, 1 / (a : ℚ) ^ 2) ≤ 5/3 := by
  have large : ∀ M : ℕ, 5 ≤ M →
      (∑ a ∈ Ioc 0 M, 1 / (a : ℚ) ^ 2) ≤ 5/3 - 1 / (M : ℚ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => decide +kernel
    | succ M hM ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le M)]
      have hM' : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
      push_cast
      have hl : 1 / ((M : ℚ) + 1) ^ 2 ≤ 1 / (M : ℚ) - 1 / ((M : ℚ) + 1) := by
        field_simp
        linarith
      linarith
  calc
    _ ≤ ∑ a ∈ Ioc 0 (max D 5), 1 / (a : ℚ) ^ 2 := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
        exact mem_Ioc.mpr ⟨hl,hu.trans (le_max_left _ _)⟩
      · exact fun _ _ _ => div_nonneg zero_le_one (sq_nonneg _)
    _ ≤ _ := (large _ (le_max_right _ _)).trans
      (sub_le_self _ (div_nonneg zero_le_one (Nat.cast_nonneg _)))

private lemma reciprocal_pair {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    4 / ((m : ℚ)+n) ≤ 1 / (m : ℚ) + 1 / (n : ℚ) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  field_simp
  nlinarith [sq_nonneg ((m : ℚ) - n)]

private lemma shell_lower {a : ℕ} (ha : 0 < a) :
    (2 : ℚ)/3 - 1 / (4 * a) ≤ ∑ m ∈ Ioc a (2*a), 1 / (m : ℚ) := by
  let f (m : ℕ) := 3*a+1-m
  have hmap : ∀ m ∈ Ioc a (2*a), f m ∈ Ioc a (2*a) := by
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    apply mem_Ioc.mpr
    dsimp [f]
    omega
  have hinv : ∀ m ∈ Ioc a (2*a), f (f m) = m := by
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    dsimp [f]
    omega
  have he : (∑ m ∈ Ioc a (2*a), 1 / (f m : ℚ)) =
      ∑ m ∈ Ioc a (2*a), 1 / (m : ℚ) :=
    sum_nbij' f f hmap hmap hinv hinv (fun _ _ => rfl)
  have hsum : (∑ _m ∈ Ioc a (2*a), (4 : ℚ) / (3*a+1)) ≤
      (∑ m ∈ Ioc a (2*a), 1 / (m : ℚ)) + ∑ m ∈ Ioc a (2*a), 1 / (f m : ℚ) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    have hc : (m : ℚ) + (f m : ℚ) = 3*a+1 := by
      exact_mod_cast (show m + f m = 3*a+1 by dsimp [f]; omega)
    rw [← hc]
    exact reciprocal_pair (ha.trans hl) (ha.trans (mem_Ioc.mp (hmap m hm)).1)
  rw [he, sum_const, Nat.card_Ioc, show 2*a-a = a by omega, nsmul_eq_mul] at hsum
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have haux : 2 * ((2 : ℚ)/3 - 1/(4*a)) ≤ (a : ℚ) * (4 / (3*a+1)) := by
    field_simp
    linarith
  linarith

private lemma dyadic_harmonic_sharp (k : ℕ) :
    2 * (k : ℚ) / 3 + 1/2 ≤ ∑ m ∈ Ioc 0 (2 ^ k : ℕ), 1 / (m : ℚ) := by
  suffices 2 * (k : ℚ) / 3 + 1/2 + 1/(2 * (2 : ℚ)^k) ≤
      ∑ m ∈ Ioc 0 (2 ^ k : ℕ), 1 / (m : ℚ) from
    (le_add_of_nonneg_right (show (0 : ℚ) ≤ 1/(2 * (2 : ℚ)^k) from div_nonneg zero_le_one (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) k)))).trans this
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hsplit : (2 : ℕ)^k ≤ 2*2^k := by omega
    rw [pow_succ' (2 : ℕ) k, ← sum_Ioc_consecutive _ (Nat.zero_le _) hsplit]
    have h := shell_lower (show 0 < (2 : ℕ)^k by positivity)
    push_cast at h ⊢
    rw [pow_succ' (2 : ℚ) k, ← mul_assoc, show (2 : ℚ) * 2 = 4 by norm_num]
    have he : 1 / (2 * (2 : ℚ)^k) = 2 * (1 / (4 * (2 : ℚ)^k)) := by ring
    rw [he] at ih
    linarith


private lemma mass_lower_sharp (k : ℕ) :
    (4 * (k : ℚ) + 3) / 10 ≤ mass (2 ^ k) := by
  have hmass : 0 ≤ mass (2 ^ k) := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have h := (dyadic_harmonic_sharp k).trans ((harmonic_le_mass_times_sq _).trans
    (mul_le_mul_of_nonneg_left (reciprocal_squares_sharp _) hmass))
  linarith

/-- Uniform interval bound with the cutoff scale exposed, for use on
cofactor slices of the common square-window labels. -/
theorem short_interval_upper {x H k : ℕ} (hk : 10 ≤ k)
    (hx : 2 ^ k ≤ x) (hH : 4 ^ (k + 1) ≤ H) :
    k * #{p ∈ Ioc x (x + H) | Nat.Prime p} ≤ 3 * H := by
  have hm := mass_lower_sharp k
  have hD : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
  have hcount := sifted (H := H) hD hx
  have he : (2 * (2 : ℕ) ^ k) ^ 2 = 4 ^ (k + 1) := by
    rw [← Nat.pow_succ', ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  have hdx : (2 * ((2 ^ k : ℕ) : ℚ)) ^ 2 ≤ (H : ℚ) := by exact_mod_cast he.trans_le hH
  let M := mass (2 ^ k)
  have hk' : (10 : ℚ) ≤ k := by exact_mod_cast hk
  have hm' : (43 : ℚ) / 10 ≤ M := by dsimp [M]; linarith
  have hm0 : 0 < M := by linarith
  have hratio : (k : ℚ) * (M + 1) ≤ 3 * M ^ 2 := by
    change (4 * (k : ℚ) + 3) / 10 ≤ M at hm
    nlinarith only [mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ M + 1), hm',
      sq_nonneg (M - 43/10)]
  have he' : (#{p ∈ Ioc x (x + H) | Nat.Prime p} : ℚ) * M ^ 2 ≤ (H : ℚ) * (M + 1) := by
    dsimp only [M]
    linarith only [hcount, hdx]
  have hkey : (k : ℚ) * #{p ∈ Ioc x (x + H) | Nat.Prime p} ≤ 3 * (H : ℚ) := by
    apply le_of_mul_le_mul_right _ (pow_pos hm0 2)
    nlinarith only [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg k : (0 : ℚ) ≤ k),
      mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg H : (0 : ℚ) ≤ H)]
  exact_mod_cast hkey

end Legendre.Density
