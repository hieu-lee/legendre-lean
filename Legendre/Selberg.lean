import Legendre.Rough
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
# A quadratic upper sieve with optimized diagonal weights

For a cutoff `D`, put `M = ∑_{d ≤ D} μ(d)²/φ(d)` and
`cₐ = ∑_{a ∣ d, d ≤ D} μ(d) μ(d/a)/φ(d)`.
On every label avoiding primes up to `D`, the score `∑_{a ∣ n, a ≤ D} a cₐ`
equals `M`. Möbius inversion diagonalizes its second moment with main
term exactly `x M` on any interval of length `x`.

Two finite comparisons avoid asymptotic estimates. Grouping by radical
shows that `M` dominates the harmonic sum; mapping each squarefree multiple
`d` of `a` and divisor `e ∣ a` to `e(d/a)` shows `|a cₐ| ≤ M`. Thus the
normalized rounding loss is at most `D²`. Pairing reciprocals in sixteen
equal pieces of each dyadic shell gives the stated rational constant.
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace Legendre.Density

/-- The diagonalizing coefficients of a finite upper-bound sieve. -/
private def coeff (D a : ℕ) : ℚ :=
  ∑ d ∈ Ioc 0 D, if a ∣ d then (μ d : ℚ) / d.totient * μ (d / a) else 0

/-- Value of the sieve weight on a prime above the cutoff. -/
def mass (D : ℕ) : ℚ :=
  ∑ d ∈ Ioc 0 D, (μ d : ℚ) ^ 2 / d.totient

theorem mass_mono : Monotone mass := by
  intro d e h
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h)
    (fun _ _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]

theorem mass_nonneg (d : ℕ) : 0 ≤ mass d :=
  mass_zero.symm.le.trans (mass_mono (Nat.zero_le d))

/-- Coefficient attached to testing divisibility by `a` in the sieve. -/
def weight (D a : ℕ) : ℚ := a * coeff D a

/-- Unsquared Selberg score of the integer `n`. -/
def score (D n : ℕ) : ℚ :=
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
    (∑ a ∈ Ioc 0 D, if k ∣ a then coeff D a else 0) = (μ k : ℚ) / k.totient := by
  rw [← sum_filter]
  unfold coeff
  rw [sum_comm]
  calc
    _ = ∑ d ∈ Ioc 0 D, (μ d : ℚ) / d.totient * (if d = k then 1 else 0) := by
      apply sum_congr rfl
      intro d hd
      rw [← moebius_orthogonality (mem_Ioc.mp hd).1 k,
        ← divisors_in_range hd, mul_sum, sum_filter, sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases h : k ∣ a <;> by_cases h' : a ∣ d <;> simp [h, h']
    _ = _ := by simp [mul_ite, hk]

private lemma weight_one (D : ℕ) : weight D 1 = mass D := by
  simp only [weight, coeff, mass, Nat.cast_one, one_mul, one_dvd, ite_true, Nat.div_one]
  apply sum_congr rfl
  intro d hd
  ring

/-- A number surviving all small primes attains the full sieve mass. -/
theorem score_rough {m D : ℕ} (hD : 1 ≤ D)
    (h : ∀ p ∈ Rough.through D, ¬p ∣ m) : score D m = mass D := by
  unfold score
  rw [sum_eq_single_of_mem 1 (mem_Ioc.mpr ⟨by decide, hD⟩)]
  · simp [weight_one]
  · intro a ha hne
    obtain ⟨hp0, hD⟩ := mem_Ioc.mp ha
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd hne
    have hm := h p (mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨hp.pos, (Nat.le_of_dvd hp0 hpa).trans hD⟩,hp⟩)
    exact ite_eq_right fun hd => hm (hpa.trans hd)

private lemma main_diagonal (D E : ℕ) :
    (∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 E,
      coeff D a * coeff E b * (a.gcd b : ℚ)) =
    ∑ k ∈ Ioc 0 (min D E), ((μ k : ℚ) / k.totient) ^ 2 * k.totient := by
  let f (D k a : ℕ) := if k ∣ a then coeff D a else 0
  calc
    _ = ∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 E,
        ∑ k ∈ Ioc 0 (min D E), f D k a * f E k b * (k.totient : ℚ) := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      obtain ⟨ha0, haD⟩ := mem_Ioc.mp ha
      obtain ⟨hb0, hbE⟩ := mem_Ioc.mp hb
      have hg : a.gcd b ∈ Ioc 0 (min D E) :=
        mem_Ioc.mpr ⟨Nat.gcd_pos_of_pos_left b ha0,le_min
          ((Nat.le_of_dvd ha0 (Nat.gcd_dvd_left a b)).trans haD)
          ((Nat.le_of_dvd hb0 (Nat.gcd_dvd_right a b)).trans hbE)⟩
      have ht : (a.gcd b : ℚ) = ∑ k ∈ (a.gcd b).divisors, (k.totient : ℚ) := by
        rw [← Nat.cast_sum, Nat.sum_totient]
      rw [ht, ← divisors_in_range hg, mul_sum, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : k ∣ a <;> by_cases h' : k ∣ b <;> simp [f, Nat.dvd_gcd_iff, h, h']
    _ = ∑ k ∈ Ioc 0 (min D E), ∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 E,
        f D k a * f E k b * (k.totient : ℚ) := by
      conv_lhs =>
        arg 2
        ext a
        rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hk0,hk⟩ := mem_Ioc.mp hk
      have hd : (∑ a ∈ Ioc 0 D, f D k a) = (μ k:ℚ)/k.totient :=
        projected (mem_Ioc.mpr ⟨hk0,hk.trans (min_le_left _ _)⟩)
      have he : (∑ b ∈ Ioc 0 E, f E k b) = (μ k:ℚ)/k.totient :=
        projected (mem_Ioc.mpr ⟨hk0,hk.trans (min_le_right _ _)⟩)
      rw [← show (∑ a ∈ Ioc 0 D, f D k a) * (∑ b ∈ Ioc 0 E, f E k b) =
        ((μ k:ℚ)/k.totient)^2 by rw [hd,he,pow_two],sum_mul_sum,sum_mul]
      simp only [sum_mul]

private lemma main_eq_mass (D E : ℕ) :
    (∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 E,
      coeff D a * coeff E b * (a.gcd b : ℚ)) = mass (min D E) := by
  rw [main_diagonal]
  refine sum_congr rfl fun k hk => ?_
  have hk0 : 0 < (k.totient : ℚ) := by
    exact_mod_cast Nat.totient_pos.mpr (mem_Ioc.mp hk).1
  field_simp

private lemma count_multiples (x H l : ℕ) :
    #{n ∈ Ioc x (x + H) | l ∣ n} + x / l = (x + H) / l := by
  have hs := sum_Ioc_consecutive (fun n => if l ∣ n then (1 : ℕ) else 0)
    (Nat.zero_le x) (Nat.le_add_right x H)
  rw [add_comm]
  simpa only [← sum_filter, sum_const, smul_eq_mul, mul_one, Nat.Ioc_filter_dvd_card_eq_div] using hs

/-- The error in the count of multiples of one modulus is at most one. -/
theorem multiple_error (x H : ℕ) {l : ℕ} (hl : 0 < l) :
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

private lemma pair_main (D E H : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    weight D a * weight E b * (H / (a.lcm b : ℚ)) =
      H * (coeff D a * coeff E b * (a.gcd b : ℚ)) := by
  have hl : 0 < (a.lcm b : ℚ) := by exact_mod_cast Nat.lcm_pos ha hb
  have hgl : (a.gcd b : ℚ) * a.lcm b = (a : ℚ) * b := by exact_mod_cast Nat.gcd_mul_lcm a b
  unfold weight
  rw [← mul_div_assoc, div_eq_iff hl.ne']
  calc
    _ = H * (coeff D a * coeff E b) * ((a : ℚ) * b) := by ring
    _ = _ := by rw [← hgl]; ring

/-- Two Selberg cutoffs have mixed main term equal to the smaller mass. -/
theorem weight_mean (D E H : ℕ) :
    (∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 E,
      weight D a * weight E b * (H / (a.lcm b : ℚ))) = H * mass (min D E) := by
  rw [← main_eq_mass D E,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b hb => pair_main D E H (mem_Ioc.mp ha).1 (mem_Ioc.mp hb).1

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
  rw [hw, ← pair_main D D H ha hb, ← sub_le_iff_le_add', ← mul_sub, ← abs_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (multiple_error x H (Nat.lcm_pos ha hb))

/-- Collapse all positive exponents to one. -/
private def radical (n : ℕ) := ∏ p ∈ n.primeFactors, p

private lemma radical_dvd (n : ℕ) : radical n ∣ n := Nat.prod_primeFactors_dvd n

private lemma radical_sf (n : ℕ) : Squarefree (radical n) := by
  suffices ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → Squarefree (∏ p ∈ S, p) from
    this _ fun _ hp => Nat.prime_of_mem_primeFactors hp
  intro S hs
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp' := hs p (mem_insert_self _ _)
    have hS : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    rw [prod_insert hp, Nat.squarefree_mul_iff]
    refine ⟨hp'.coprime_iff_not_dvd.mpr ?_, hp'.squarefree, ih hS⟩
    intro hd
    have := hp'.mem_primeFactors hd (ih hS).ne_zero
    rw [Nat.primeFactors_prod hS] at this
    exact hp this

private lemma reciprocal_totient {d : ℕ} (hd : Squarefree d) :
    (∑ e ∈ d.divisors, (1 : ℚ) / e.totient) = d / (d.totient : ℚ) := by
  have hd0 : 0 < (d.totient : ℚ) := by exact_mod_cast Nat.totient_pos.mpr hd.ne_zero.bot_lt
  rw [eq_div_iff hd0.ne', sum_mul]
  calc
    _ = ∑ e ∈ d.divisors, ((d/e).totient : ℚ) := by
      refine sum_congr rfl fun e he => ?_
      have he0 : 0 < (e.totient : ℚ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors he)
      have hdv := Nat.dvd_of_mem_divisors he
      have hmul := Nat.totient_mul (Nat.coprime_of_squarefree_mul
        (show Squarefree (e * (d/e)) by rw [Nat.mul_div_cancel' hdv]; exact hd))
      rw [Nat.mul_div_cancel' hdv] at hmul
      rw [hmul, Nat.cast_mul]
      field_simp
    _ = _ := by
      rw [Nat.sum_div_divisors d (fun m => (m.totient : ℚ)), ← Nat.cast_sum, Nat.sum_totient]

private def fiberSum (D d : ℕ) : ℚ :=
  ∑ n ∈ Ioc 0 D with radical n = d, 1 / (n : ℚ)

/-- In a fiber of radical d, division by d lands in fibers over divisors of d. -/
private lemma fiber_bound (D : ℕ) {d : ℕ} (hd : Squarefree d) :
    fiberSum D d ≤ 1 / (d.totient : ℚ) := by
  induction D using Nat.strong_induction_on generalizing d with
  | h D ih =>
    by_cases hz : D = 0
    · subst D
      simp only [fiberSum, Ioc_self, filter_empty, sum_empty]
      exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    by_cases h1 : d = 1
    · subst d
      have sub : {n ∈ Ioc 0 D | radical n = 1} ⊆ {1} := by
        intro n hn
        obtain ⟨hn', he⟩ := mem_filter.mp hn
        apply mem_singleton.mpr
        by_contra hne
        obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hne
        have hpr : p ∣ radical n := Finset.dvd_prod_of_mem _
          (hp.mem_primeFactors hpn (mem_Ioc.mp hn').1.ne')
        rw [he] at hpr
        exact hp.ne_one (Nat.eq_one_of_dvd_one hpr)
      refine (sum_le_sum_of_subset_of_nonneg sub (f := fun n : ℕ => 1 / (n : ℚ))
        (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))).trans ?_
      simp
    have hd0 : 0 < d := hd.ne_zero.bot_lt
    let T := {n ∈ Ioc 0 D | radical n = d}
    have hdv (n : ℕ) (hn : n ∈ T) : d ∣ n :=
      (mem_filter.mp hn).2 ▸ radical_dvd n
    have hnd (n : ℕ) (hn : n ∈ T) : 0 < n / d :=
      Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp (mem_filter.mp hn).1).1 (hdv n hn)) hd0
    have hinj : Set.InjOn (fun n => n / d) (↑T) := by
      intro m hm n hn he
      exact (Nat.div_mul_cancel (hdv m hm)).symm.trans
        ((congrArg (· * d) he).trans (Nat.div_mul_cancel (hdv n hn)))
    let U := T.image (· / d)
    have hsub : U ⊆ Ioc 0 (D/d) := by
      intro m hm
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      exact mem_Ioc.mpr ⟨hnd n hn, Nat.div_le_div_right (mem_Ioc.mp (mem_filter.mp hn).1).2⟩
    have hmap (m : ℕ) (hm : m ∈ U) : radical m ∈ d.divisors := by
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      obtain ⟨hn',he⟩ := mem_filter.mp hn
      have hh := Nat.primeFactors_mono (Nat.div_dvd_of_dvd (hdv n hn)) (mem_Ioc.mp hn').1.ne'
      refine Nat.mem_divisors.mpr ⟨?_,hd.ne_zero⟩
      exact (show radical (n / d) ∣ radical n from prod_dvd_prod_of_subset _ _ _ hh).trans
        (dvd_of_eq he)
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < d by exact_mod_cast hd0)
    calc
      _ = ∑ m ∈ U, 1 / (m : ℚ) := by
        unfold fiberSum U
        rw [sum_image hinj, mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have hq : (n : ℚ) = (d : ℚ) * (n/d : ℕ) := by
          exact_mod_cast (Nat.mul_div_cancel' (hdv n hn)).symm
        have hdp : 0 < (d : ℚ) := by exact_mod_cast hd0
        rw [hq]
        field_simp
      _ = ∑ e ∈ d.divisors, ∑ m ∈ U with radical m = e, 1 / (m : ℚ) :=
        (sum_fiberwise_of_maps_to hmap _).symm
      _ ≤ ∑ e ∈ d.divisors, 1 / (e.totient : ℚ) := by
        refine sum_le_sum fun e he => ?_
        refine le_trans ?_ (ih (D / d) (Nat.div_lt_self (by omega) (by omega))
          (hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)))
        exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
          (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
      _ = _ := by rw [reciprocal_totient hd, mul_one_div]

private lemma harmonic_le_mass (D : ℕ) :
    (∑ n ∈ Ioc 0 D, 1 / (n:ℚ)) ≤ mass D := by
  have hmap (n : ℕ) (hn : n ∈ Ioc 0 D) : radical n ∈ Ioc 0 D :=
    mem_Ioc.mpr ⟨(radical_sf n).ne_zero.bot_lt,
      (Nat.le_of_dvd (mem_Ioc.mp hn).1 (radical_dvd n)).trans (mem_Ioc.mp hn).2⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun d hd => ?_
  by_cases hs : Squarefree d
  · rw [show (μ d : ℚ)^2 = 1 by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs]
    exact fiber_bound D hs
  · have hh : {n ∈ Ioc 0 D | radical n = d} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      exact hs ((mem_filter.mp hn).2 ▸ radical_sf n)
    rw [hh, sum_empty]
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)



private lemma multiple_mass {a d : ℕ} (h : a ∣ d) (hd : Squarefree d) :
    (a : ℚ) / d.totient =
      ∑ e ∈ a.divisors, (μ (e * (d/a)) : ℚ)^2 / (e * (d/a)).totient := by
  have ha := hd.squarefree_of_dvd h
  have hc : Nat.Coprime a (d/a) := Nat.coprime_of_squarefree_mul (by
    rw [Nat.mul_div_cancel' h]; exact hd)
  have he := Nat.totient_mul hc
  rw [Nat.mul_div_cancel' h] at he
  rw [he, Nat.cast_mul, div_mul_eq_div_div, ← reciprocal_totient ha, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun e he => ?_
  have hdv := Nat.dvd_of_mem_divisors he
  have hs : Squarefree (e * (d/a)) := hd.squarefree_of_dvd
    ((mul_dvd_mul_right hdv _).trans (dvd_of_eq (Nat.mul_div_cancel' h)))
  rw [show (μ (e * (d/a)) : ℚ)^2 = 1 by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs,
    Nat.totient_mul (hc.of_dvd_left hdv), Nat.cast_mul]
  rw [← div_eq_mul_inv, div_div]

/-- The complementary parts can be recovered using gcd with a, so no mass is reused. -/
private lemma multiple_upper (D a : ℕ) :
    (∑ d ∈ Ioc 0 D with a ∣ d ∧ Squarefree d, (a : ℚ) / d.totient) ≤
      mass D := by
  let T := {d ∈ Ioc 0 D | a ∣ d ∧ Squarefree d}
  let U := T ×ˢ a.divisors
  let f (z : ℕ × ℕ) := z.2 * (z.1/a)
  have recover (z : ℕ × ℕ) (hz : z ∈ U) :
      (f z).gcd a = z.2 ∧ a * (z.1/a) = z.1 ∧ 0 < z.2 := by
    obtain ⟨hu,he⟩ := mem_product.mp hz
    obtain ⟨hdv,hs⟩ := (mem_filter.mp hu).2
    have hc : Nat.Coprime (z.1/a) a := Nat.coprime_of_squarefree_mul (by
      rw [Nat.div_mul_cancel hdv]; exact hs)
    exact ⟨(Nat.Coprime.gcd_mul_right_cancel z.2 hc).trans
      (Nat.gcd_eq_left (Nat.dvd_of_mem_divisors he)), Nat.mul_div_cancel' hdv,
      Nat.pos_of_mem_divisors he⟩
  have hi : Set.InjOn f (↑U) := by
    intro x hx y hy he
    obtain ⟨hg,hm,hp⟩ := recover x hx
    obtain ⟨hg',hm',_⟩ := recover y hy
    have he2 := hg.symm.trans ((congrArg (fun m => Nat.gcd m a) he).trans hg')
    dsimp only [f] at he
    rw [← he2] at he
    have he1 := Nat.eq_of_mul_eq_mul_left hp he
    exact Prod.ext (hm.symm.trans ((congrArg (a * ·) he1).trans hm')) he2
  have sub : U.image f ⊆ Ioc 0 D := by
    intro m hm
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
    obtain ⟨hu,he⟩ := mem_product.mp hz
    obtain ⟨h0,hD⟩ := mem_Ioc.mp (mem_filter.mp hu).1
    have hdv := (mem_filter.mp hu).2.1
    have hs : f z ∣ z.1 := (mul_dvd_mul_right (Nat.dvd_of_mem_divisors he) _).trans
      (dvd_of_eq (Nat.mul_div_cancel' hdv))
    exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hs h0, (Nat.le_of_dvd h0 hs).trans hD⟩
  calc
    _ = ∑ m ∈ U.image f, (μ m : ℚ)^2 / m.totient := by
      rw [sum_image hi, show U = T ×ˢ a.divisors from rfl, sum_product]
      refine sum_congr rfl fun d hd => ?_
      exact multiple_mass (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
      div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- All sieve coefficients are bounded by the mass before normalization. -/
theorem abs_weight_le (D a : ℕ) : |weight D a| ≤ mass D := by
  apply le_trans _ (multiple_upper D a)
  unfold weight coeff
  rw [mul_sum, sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  by_cases hdv : a ∣ d
  · by_cases hs : Squarefree d
    · have hμ : |(μ d : ℚ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hμ' : |(μ (d / a) : ℚ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d / a)
      rw [ite_eq_left hdv, ite_eq_left ⟨hdv,hs⟩, show
          (a : ℚ) * ((μ d : ℚ) / d.totient * μ (d / a)) =
          (a : ℚ) / d.totient * ((μ d : ℚ) * μ (d / a)) by ring,
        abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg _))]
      exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        ((mul_le_of_le_one_left (abs_nonneg _) hμ).trans hμ')
    · simp [hdv, hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
  · simp [hdv]

private lemma weight_error (D : ℕ) :
    (∑ a ∈ Ioc 0 D, |weight D a|) ≤ D * mass D := by
  simpa only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] using
    sum_le_sum (s := Ioc 0 D) (fun a _ => abs_weight_le D a)

private lemma energy (D x H : ℕ) :
    (∑ n ∈ Ioc x (x + H), score D n ^ 2) ≤ H * mass D + (D * mass D) ^ 2 := by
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
      rw [main_eq_mass,min_self]
      refine add_le_add le_rfl ?_
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (weight_error D) 2

/-- The diagonalized Selberg inequality on any translated interval. -/
private lemma sifted {x H D : ℕ} (hD : 1 ≤ D) :
    ((Rough.sift (Rough.through D) x (x + H)).card : ℚ) * mass D ^ 2 ≤
      H * mass D + (D * mass D) ^ 2 := by
  calc
    _ = ∑ m ∈ Rough.sift (Rough.through D) x (x + H), score D m ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun m hm => ?_
      rw [score_rough hD (mem_filter.mp hm).2]
    _ ≤ ∑ m ∈ Ioc x (x + H), score D m ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := energy D x H

private lemma reciprocal_pair {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    4 / ((m : ℚ)+n) ≤ 1 / (m : ℚ) + 1 / (n : ℚ) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  field_simp
  nlinarith [sq_nonneg ((m : ℚ) - n)]

private lemma paired_sum {a b : ℕ} (h : a ≤ b) :
    2 * ((b:ℚ) - a) / (a + b + 1 : ℚ) ≤ ∑ m ∈ Ioc a b, 1 / (m : ℚ) := by
  let f (m : ℕ) := a+b+1-m
  have hmap : ∀ m ∈ Ioc a b, f m ∈ Ioc a b := by
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    apply mem_Ioc.mpr
    dsimp [f]
    omega
  have hinv : ∀ m ∈ Ioc a b, f (f m) = m := by
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    dsimp [f]
    omega
  have he : (∑ m ∈ Ioc a b, 1 / (f m : ℚ)) =
      ∑ m ∈ Ioc a b, 1 / (m : ℚ) :=
    sum_nbij' f f hmap hmap hinv hinv (fun _ _ => rfl)
  have hsum : (∑ _m ∈ Ioc a b, (4 : ℚ) / (a+b+1)) ≤
      (∑ m ∈ Ioc a b, 1 / (m : ℚ)) + ∑ m ∈ Ioc a b, 1 / (f m : ℚ) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    have hc : (m : ℚ) + (f m : ℚ) = a+b+1 := by
      exact_mod_cast (show m + f m = a+b+1 by dsimp [f]; omega)
    rw [← hc]
    exact reciprocal_pair (by omega) ((Nat.zero_le a).trans_lt (mem_Ioc.mp (hmap m hm)).1)
  rw [he, sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub h] at hsum
  rw [show ((b:ℚ) - a) * (4 / (a + b + 1)) =
    2 * (2 * ((b:ℚ) - a) / (a + b + 1)) by ring] at hsum
  linarith only [hsum]

private lemma slab {a b : ℕ} (ha : 16 ≤ a) (hb : 0 < b) :
    2/(2*(a:ℚ)+1) - 1/(512*b) ≤
      ∑ m ∈ Ioc (a*b) ((a+1)*b), 1 / (m:ℚ) := by
  apply le_trans _ (paired_sum (Nat.mul_le_mul_right b (Nat.le_succ a)))
  push_cast
  have ha' : (16 : ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hh : (1024:ℚ) ≤ (2*(a:ℚ)+1)^2 := by nlinarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hh hb'.le, ha']

private lemma slabs {b : ℕ} (hb : 0 < b) (r : ℕ) :
    (∑ j ∈ range r, 2 / (2 * ((16:ℚ) + j) + 1)) - (r:ℚ) * (1/(512*b)) ≤
      ∑ m ∈ Ioc (16*b) ((16+r)*b), 1 / (m:ℚ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ← Nat.add_assoc, ← sum_Ioc_consecutive _
      (Nat.mul_le_mul_right b (show 16 ≤ 16+r by omega))
      (Nat.mul_le_mul_right b (Nat.le_succ _))]
    have h := slab (a := 16+r) (by omega) hb
    push_cast at h ⊢
    linarith only [ih,h]

private lemma shell_lower {a : ℕ} (ha : 0 < a) (hd : 16 ∣ a) :
    693/1000 - 1 / (2 * (a:ℚ)) ≤ ∑ m ∈ Ioc a (2*a), 1 / (m:ℚ) := by
  obtain ⟨b, rfl⟩ := hd
  have h := slabs (b := b) (by omega) 16
  have he : (693:ℚ)/1000 ≤ ∑ j ∈ range 16, 2 / (2 * ((16:ℚ) + j) + 1) := by
    decide +kernel
  rw [show 2 * (16 * b) = (16 + 16) * b by ring]
  apply le_trans _ h
  push_cast
  have hh : 1 / (2 * (16 * (b:ℚ))) = 16 * (1/(512*b)) := by ring
  rw [hh]
  exact sub_le_sub_right he _

private lemma dyadic_harmonic {k : ℕ} (hk : 4 ≤ k) :
    693 * (k : ℚ) / 1000 + 1/2 ≤ ∑ m ∈ Ioc 0 (2 ^ k : ℕ), 1 / (m : ℚ) := by
  suffices 693 * (k : ℚ) / 1000 + 1/2 + 1/(2 : ℚ)^k ≤
      ∑ m ∈ Ioc 0 (2 ^ k : ℕ), 1 / (m : ℚ) from
    (le_add_of_nonneg_right (show (0 : ℚ) ≤ 1/(2 : ℚ)^k from
      div_nonneg zero_le_one (pow_nonneg (by norm_num) k))).trans this
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have hsplit : (2 : ℕ)^k ≤ 2*2^k := by omega
    rw [pow_succ' (2 : ℕ) k, ← sum_Ioc_consecutive _ (Nat.zero_le _) hsplit]
    have h := shell_lower (show 0 < (2 : ℕ)^k by positivity) (pow_dvd_pow 2 hk)
    push_cast at h ⊢
    rw [pow_succ' (2 : ℚ) k]
    have he : 1 / (2 : ℚ)^k = 2 * (1 / (2 * (2 : ℚ)^k)) := by ring
    rw [he] at ih
    linarith

/-- The dyadic harmonic lower bound transferred to the sieve mass. -/
theorem mass_lower {k : ℕ} (hk : 4 ≤ k) :
    693 * (k:ℚ) / 1000 + 1/2 ≤ mass (2^k) :=
  (dyadic_harmonic hk).trans (harmonic_le_mass _)

/-- A Selberg upper bound for sifted counts on any translated interval.
Only the cutoff scale `2^k ≤ z` is required. -/
theorem selberg_bound (a x : ℕ) {k z : ℕ} (hk : 4 ≤ k) (hz : 2^k ≤ z) :
    ((Rough.sift (Rough.through z) a (a+x)).card : ℚ) * (693*k+500) ≤
      1000*x + (4:ℚ)^k * (693*k+500) := by
  let D := 2^k
  let M := mass D
  let S := Rough.sift (Rough.through z) a (a+x)
  have hsub : S ⊆ Rough.sift (Rough.through D) a (a+x) := by
    intro m hm
    obtain ⟨hm,hs⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hm,fun p hp => hs p ?_⟩
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans hz⟩,hpr⟩
  have hm : 693 * (k:ℚ) / 1000 + 1/2 ≤ M :=
    mass_lower hk
  have hpos : (0:ℚ) < M := by linarith [Nat.cast_nonneg (α := ℚ) k]
  have hw : (S.card : ℚ) * M ≤ x + (4:ℚ)^k * M := by
    have hc : (S.card:ℚ) * M ^ 2 ≤ x * M + (D * M)^2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (sq_nonneg _)).trans
        (sifted (Nat.one_le_pow _ _ (by decide)))
    have hd : (D : ℚ)^2 = (4:ℚ)^k := by
      unfold D
      push_cast
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    apply le_of_mul_le_mul_right _ hpos
    rw [mul_pow, hd] at hc
    linarith only [hc]
  change (S.card : ℚ) * _ ≤ _
  by_cases hh : (4:ℚ)^k ≤ S.card
  · have hc := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hh)
    linarith only [hw,hc]
  · nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hh)
      (show (0:ℚ) ≤ 693*k+500 by positivity), Nat.cast_nonneg (α := ℚ) x]

private lemma scaled {a x k z L p q r : ℕ} (hk : 4 ≤ k) (hz : 2^k ≤ z)
    (hm : 1000*q*L ≤ p*(693*k+500)) (he : q*L*4^k ≤ r*x) :
    q*L*(Rough.sift (Rough.through z) a (a+x)).card ≤ (p+r)*x := by
  have hs : (Rough.sift (Rough.through z) a (a+x)).card * (693*k+500) ≤
      1000*x + 4^k * (693*k+500) := by
    exact_mod_cast selberg_bound a x hk hz
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 693*k+500 by omega)
  nlinarith only [Nat.mul_le_mul_left (q*L) hs, Nat.mul_le_mul_right x hm,
    Nat.mul_le_mul_right (693*k+500) he]

private lemma exponent_budget {r : ℕ} (hr : 32 ≤ r) : 5000000*r ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ]
    omega

/-- A translated interval of length at least `2^L`, sifted by primes up to
`z ≥ 2^(L/2)`, retains at most `2.89 x/L` labels when `L ≥ 10^6`. -/
theorem sifted_upper {L x z : ℕ} (a : ℕ) (hL : 1000000 ≤ L)
    (hx : 2^L ≤ x) (hz : 2^L ≤ z^2) :
    (L:ℚ) * (Rough.sift (Rough.through z) a (a+x)).card ≤ 289/100 * (x:ℚ) := by
  let k := 4999*L/10000
  let r := L-2*k
  have hk : 4 ≤ k := by unfold k; omega
  have hr : 32 ≤ r := by unfold r k; omega
  have hkl : 2*k ≤ L := by unfold k; omega
  have hz' : 2^k ≤ z := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← Nat.pow_mul, Nat.mul_comm]
    exact (Nat.pow_le_pow_right (by decide) hkl).trans hz
  have hm : 1000*1000*L ≤ 2889 * (693*k+500) := by unfold k; omega
  have he : 1000*L*4^k ≤ 1*x := by
    have hc : 1000*L ≤ 2^r := by
      have hh := exponent_budget hr
      have : L ≤ 5000*r := by unfold r k; omega
      omega
    calc
      _ ≤ 2^r * 4^k := Nat.mul_le_mul_right _ hc
      _ = 2^L := by
        rw [show (4:ℕ) = 2^2 by decide, ← Nat.pow_mul, ← Nat.pow_add]
        exact congrArg (2^·) (Nat.sub_add_cancel hkl)
      _ ≤ 1*x := by simpa using hx
  have h := scaled (a := a) hk hz' hm he
  have hh : 1000 * (L:ℚ) * (Rough.sift (Rough.through z) a (a+x)).card ≤
      (2889+1) * (x:ℚ) := by exact_mod_cast h
  linarith only [hh]

private lemma power_budget {r : ℕ} (hr : 2 ≤ r) : 125*r ≤ 4*4^(r+1) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ _ (r+1)]
    omega

/-- A bound for primes in an interval above the cutoff, uniform down to
small dyadic scales as needed for square-window applications. -/
theorem short_interval_upper {x H k : ℕ} (hk : 10 ≤ k)
    (hx : 2 ^ k ≤ x) (hH : 4 ^ (k + 1) ≤ H) :
    k * #{p ∈ Ioc x (x + H) | Nat.Prime p} ≤ 2 * H := by
  let m := 4*k/5
  let r := k-m
  have hm : 4 ≤ m := by unfold m; omega
  have hm' : m ≤ k := by unfold m; omega
  have hr : 2 ≤ r := by unfold r m; omega
  have he : 25*k*4^m ≤ 4*H := by
    have hh := power_budget hr
    have hk' : k ≤ 5*r := by unfold r m; omega
    calc
      _ ≤ 4 * 4^(r+1) * 4^m := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * 4^(k+1) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, show r+1+m = k+1 by unfold r; omega]
      _ ≤ _ := Nat.mul_le_mul_left _ hH
  have hs := scaled (a := x) hm (Nat.pow_le_pow_right (by decide : 0 < 2) hm')
    (p := 46) (by unfold m; omega : 1000*25*k ≤ 46*(693*m+500)) he
  have hsub : {p ∈ Ioc x (x + H) | Nat.Prime p} ⊆
      Rough.sift (Rough.through (2^k)) x (x+H) := by
    intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hp, fun q hq hdiv => ?_⟩
    obtain ⟨hq,hqr⟩ := mem_filter.mp hq
    have heq := (Nat.dvd_prime hpr).mp hdiv
    have hlt := ((mem_Ioc.mp hq).2.trans hx).trans_lt (mem_Ioc.mp hp).1
    exact hqr.ne_one (heq.resolve_right hlt.ne)
  have hc := Nat.mul_le_mul_left k (card_le_card hsub)
  nlinarith only [hs,hc]

end Legendre.Density
