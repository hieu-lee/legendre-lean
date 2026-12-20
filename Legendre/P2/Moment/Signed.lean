import Legendre.P2.Moment.Window
import Legendre.P2.Selberg.Kernel

/-!
# Signed discrepancies of the optimum

The local identities from `Selberg.Moment` leave the 210-prime part inside the
periodic primitive and take absolute values only for the remaining primes.
-/

namespace Legendre.P2.Moment

open Finset Selberg ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

/-- The translate-averaged discrepancy on multiples of `q * m`. -/
def discrepancy (X A B q : ℝ) (m : ℕ) : ℝ :=
  residueError X A B (q * m) 0

/-- An antiderivative of the centered signed count attached to a dual-label pair,
with the sign chosen as in `residueError`. -/
def pairPrimitive (s t : ℕ) (x : ℝ) : ℝ :=
  pairSum s t fun m => (m : ℝ) * primitive (x / m)

theorem pairSum_discrepancy_eq (s t : ℕ) (X A B : ℝ) {q : ℝ} (hq : 0 < q) :
    pairSum s t (discrepancy X A B q) = q / B *
      (pairPrimitive s t ((X+B)/q) - pairPrimitive s t (X/q) -
        (pairPrimitive s t ((X+B+A)/q) - pairPrimitive s t ((X+A)/q))) := by
  unfold pairPrimitive pairSum
  simp only [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  have hde : 0 < d.lcm e :=
    Nat.lcm_pos (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he)
  have hm : (0 : ℝ) < (d.lcm e : ℕ) := by exact_mod_cast hde
  rw [discrepancy, residueError_eq_primitive X A B (mul_pos hq hm)]
  simp only [div_div]
  ring

private theorem pairSum_discrepancy_small (s t : ℕ) {ω : ℝ}
    (hω : ∀ x y : ℝ, |pairPrimitive s t x - pairPrimitive s t y| ≤ ω)
    (X A : ℝ) {B q : ℝ} (hB : 0 < B) (hq : 0 < q) :
    |pairSum s t (discrepancy X A B q)| ≤ q / (4 * B) * (8 * ω) := by
  rw [pairSum_discrepancy_eq s t X A B hq, abs_mul, abs_of_pos (div_pos hq hB)]
  calc
    _ ≤ q / B * (ω + ω) := by
      gcongr
      exact (abs_sub _ _).trans (add_le_add (hω _ _) (hω _ _))
    _ = _ := by ring

/-- The numerator in `Selberg.ampProd 1`. -/
def numerator (u : ℕ) : ℝ := ∏ p ∈ u.primeFactors, (1 + (p : ℝ)^2)

theorem numerator_nonneg (u : ℕ) : 0 ≤ numerator u :=
  prod_nonneg fun _ _ => by positivity

private theorem numerator_mul {u v : ℕ} (h : u.Coprime v) :
    numerator (u * v) = numerator u * numerator v := by
  unfold numerator
  rw [Nat.Coprime.primeFactors_mul h, prod_union h.disjoint_primeFactors]

private theorem numerator_prime {p : ℕ} (hp : p.Prime) : numerator p = 1 + (p : ℝ)^2 := by
  simp [numerator, hp.primeFactors]

/-- The numerator divided by the totient is the class weight. -/
theorem numerator_div_totient {u : ℕ} (hu : Squarefree u) :
    numerator u / (u.totient : ℝ) = ampProd 1 u := by
  rw [totient_eq_prod hu, numerator, ← prod_div_distrib]
  rfl

private theorem not_dvd_cofactor {p u : ℕ} (hp : p.Prime) (h : Squarefree (p * u)) :
    ¬ p ∣ u := fun hu => hp.ne_one (Nat.isUnit_iff.mp (h p (Nat.mul_dvd_mul_left p hu)))

/-- Remove primes outside 210 one at a time. The absolute-value loss from a shared
prime is bounded by the product of its two single-prime losses. -/
private theorem pairSum_discrepancy_split
    (s t : ℕ) (hs : s ∣ 210) (ht : t ∣ 210) {ω : ℝ}
    (hω : ∀ x y : ℝ, |pairPrimitive s t x - pairPrimitive s t y| ≤ ω)
    (X A : ℝ) {B : ℝ} (hB : 0 < B) (n : ℕ) :
    ∀ u v : ℕ, u * v = n → u.Coprime 210 → v.Coprime 210 →
      Squarefree (s * u) → Squarefree (t * v) → ∀ q : ℝ, 0 < q →
        |pairSum (s * u) (t * v) (discrepancy X A B q)| ≤
          q / (4 * B) * (8 * ω) * (numerator u * numerator v) := by
  have hω0 := (abs_nonneg _).trans (hω 0 0)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v hn hu hv hsu htv q hq
    have usq := Squarefree.of_mul_right hsu
    have vsq := Squarefree.of_mul_right htv
    have hu0 := Nat.pos_of_ne_zero usq.ne_zero
    have hv0 := Nat.pos_of_ne_zero vsq.ne_zero
    by_cases hone : u * v = 1
    · obtain ⟨rfl, rfl⟩ := mul_eq_one.mp hone
      simpa [numerator] using pairSum_discrepancy_small s t hω X A hB hq
    obtain ⟨p, hp, hpuv⟩ : ∃ p, p.Prime ∧ p ∣ u * v :=
      ⟨_, Nat.minFac_prime hone, Nat.minFac_dvd _⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hP : ¬ p ∣ 210 := by
      intro h
      rcases (hp.dvd_mul.mp hpuv) with heu | hev
      · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, heu, h⟩ hu
      · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hev, h⟩ hv
    have nps : ¬ p ∣ s := fun h => hP (h.trans hs)
    have npt : ¬ p ∣ t := fun h => hP (h.trans ht)
    have shifted : (fun m => discrepancy X A B q (p * m)) =
        discrepancy X A B (q * p) := by
      ext m
      simp [discrepancy, Nat.cast_mul, mul_assoc]
    by_cases hpu : p ∣ u <;> by_cases hpv : p ∣ v
    · obtain ⟨a, rfl⟩ := hpu
      obtain ⟨b, rfl⟩ := hpv
      have na := not_dvd_cofactor hp usq
      have nb := not_dvd_cofactor hp vsq
      have ha := Nat.Coprime.coprime_dvd_left (dvd_mul_left a p) hu
      have hb := Nat.Coprime.coprime_dvd_left (dvd_mul_left b p) hv
      have tsa : Squarefree (s * a) :=
        hsu.squarefree_of_dvd (by rw [mul_left_comm]; exact dvd_mul_left _ _)
      have ttb : Squarefree (t * b) :=
        htv.squarefree_of_dvd (by rw [mul_left_comm]; exact dvd_mul_left _ _)
      have hlt : a * b < n := by
        have hab : 0 < a * b := Nat.mul_pos
          (Nat.pos_of_ne_zero (Squarefree.of_mul_right tsa).ne_zero)
          (Nat.pos_of_ne_zero (Squarefree.of_mul_right ttb).ne_zero)
        rw [← hn, show p * a * (p * b) = p ^ 2 * (a*b) by ring]
        exact lt_mul_of_one_lt_left hab (by nlinarith [hp.two_le])
      have h₁ := ih _ hlt a b rfl ha hb tsa ttb q hq
      have h₂ := ih _ hlt a b rfl ha hb tsa ttb (q*p) (mul_pos hq hp0)
      have hc : (0 : ℝ) ≤ (p : ℝ)^2 - 2*p := by nlinarith
      have hfac : 1 + (p : ℝ) * ((p : ℝ)^2 - 2*p) ≤ (1+(p : ℝ)^2)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ (p : ℝ)^2 by positivity)
          (show 0 ≤ (p : ℝ)^2 - p by nlinarith)]
      rw [mul_left_comm s p a, mul_left_comm t p b,
        pairSum_prime_both hp (fun h => (hp.dvd_mul.mp h).elim nps na)
          (fun h => (hp.dvd_mul.mp h).elim npt nb), shifted,
        numerator_mul ((hp.coprime_iff_not_dvd).mpr na),
        numerator_mul ((hp.coprime_iff_not_dvd).mpr nb), numerator_prime hp]
      calc
        _ ≤ |pairSum (s*a) (t*b) (discrepancy X A B q)| +
              ((p : ℝ)^2-2*p) * |pairSum (s*a) (t*b) (discrepancy X A B (q*p))| := by
          rw [← abs_of_nonneg hc, ← abs_mul, abs_of_nonneg hc]
          exact abs_add_le _ _
        _ ≤ _ := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hc)
        _ = q / (4*B) * (8*ω) * (numerator a * numerator b) * (1+p*(p^2-2*p)) := by ring
        _ ≤ _ := by
          rw [show q / (4*B) * (8*ω) *
              ((1+(p : ℝ)^2)*numerator a*((1+(p : ℝ)^2)*numerator b)) =
              q / (4*B) * (8*ω) * (numerator a * numerator b) * (1+p^2)^2 by ring]
          exact mul_le_mul_of_nonneg_left hfac (mul_nonneg
            (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hω0))
            (mul_nonneg (numerator_nonneg a) (numerator_nonneg b)))
    · obtain ⟨a, rfl⟩ := hpu
      have na := not_dvd_cofactor hp usq
      have ha := Nat.Coprime.coprime_dvd_left (dvd_mul_left a p) hu
      have tsa : Squarefree (s * a) :=
        hsu.squarefree_of_dvd (by rw [mul_left_comm]; exact dvd_mul_left _ _)
      have hlt : a * v < n := by
        rw [← hn, mul_assoc]
        exact lt_mul_of_one_lt_left (Nat.mul_pos
          (Nat.pos_of_ne_zero (Squarefree.of_mul_right tsa).ne_zero) hv0) hp.one_lt
      have h₁ := ih _ hlt a v rfl ha hv tsa htv q hq
      have h₂ := ih _ hlt a v rfl ha hv tsa htv (q*p) (mul_pos hq hp0)
      rw [mul_left_comm s p a, pairSum_prime_left hp (fun h => (hp.dvd_mul.mp h).elim nps na)
        (fun h => (hp.dvd_mul.mp h).elim npt hpv), shifted,
        numerator_mul (hp.coprime_iff_not_dvd.mpr na), numerator_prime hp]
      calc
        _ ≤ |pairSum (s*a) (t*v) (discrepancy X A B q)| +
              p * |pairSum (s*a) (t*v) (discrepancy X A B (q*p))| := by
          simpa only [abs_mul, abs_of_pos hp0] using
            abs_sub (pairSum (s*a) (t*v) (discrepancy X A B q))
              ((p : ℝ) * pairSum (s*a) (t*v) (discrepancy X A B (q*p)))
        _ ≤ _ := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hp0.le)
        _ = _ := by ring
    · obtain ⟨b, rfl⟩ := hpv
      have nb := not_dvd_cofactor hp vsq
      have hb := Nat.Coprime.coprime_dvd_left (dvd_mul_left b p) hv
      have ttb : Squarefree (t * b) :=
        htv.squarefree_of_dvd (by rw [mul_left_comm]; exact dvd_mul_left _ _)
      have hlt : u * b < n := by
        rw [← hn, mul_left_comm u p b]
        exact lt_mul_of_one_lt_left (Nat.mul_pos hu0
          (Nat.pos_of_ne_zero (Squarefree.of_mul_right ttb).ne_zero)) hp.one_lt
      have h₁ := ih _ hlt u b rfl hu hb hsu ttb q hq
      have h₂ := ih _ hlt u b rfl hu hb hsu ttb (q*p) (mul_pos hq hp0)
      rw [pairSum_comm, mul_left_comm t p b,
        pairSum_prime_left hp (fun h => (hp.dvd_mul.mp h).elim npt nb)
          (fun h => (hp.dvd_mul.mp h).elim nps hpu),
        numerator_mul (hp.coprime_iff_not_dvd.mpr nb), numerator_prime hp]
      simp only [pairSum_comm (t*b) (s*u), shifted]
      calc
        _ ≤ |pairSum (s*u) (t*b) (discrepancy X A B q)| +
              p * |pairSum (s*u) (t*b) (discrepancy X A B (q*p))| := by
          simpa only [abs_mul, abs_of_pos hp0] using
            abs_sub (pairSum (s*u) (t*b) (discrepancy X A B q))
              ((p : ℝ) * pairSum (s*u) (t*b) (discrepancy X A B (q*p)))
        _ ≤ _ := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hp0.le)
        _ = _ := by ring
    · exact ((hp.dvd_mul.mp hpuv).elim hpu hpv).elim

/-- Signed pair bound for two classes of dual labels. -/
theorem pairSum_discrepancy_le (s t u v : ℕ)
    (hs : s ∣ 210) (ht : t ∣ 210) (hu : u.Coprime 210) (hv : v.Coprime 210)
    (hsu : Squarefree (s*u)) (htv : Squarefree (t*v)) {ω : ℝ}
    (hω : ∀ x y : ℝ, |pairPrimitive s t x - pairPrimitive s t y| ≤ ω)
    (X A : ℝ) {B q : ℝ} (hB : 0 < B) (hq : 0 < q) :
    |pairSum (s*u) (t*v) (discrepancy X A B q)| ≤
      q / (4 * B) * (8 * ω) * (numerator u * numerator v) :=
  pairSum_discrepancy_split s t hs ht hω X A hB (u*v) u v rfl hu hv hsu htv q hq

end
end Legendre.P2.Moment
