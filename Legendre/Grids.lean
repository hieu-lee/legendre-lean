import Legendre.Shared

/-!
# Growing grids of primes on nearby square windows

Choose a single integer q for the two side lengths, the common modulus and
the reciprocal of the allowed uncovered fraction. An elementary factorial
estimate keeps q on the scale log x / log log x while both spans are at
most √x. In particular q is not a fixed parameter.
-/

namespace Legendre.Shared
open Finset

/-- The order of the grid at scale x, using binary logarithms throughout. -/
def gridSide (x : ℕ) : ℕ :=
  let r := Nat.log 2 x
  r / (4 * Nat.log 2 r + 8)

private lemma grid_exp (u : ℕ) (hu : 7 ≤ u) : 2*u^2 ≤ 2^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [pow_succ 2 u]
    nlinarith

/-- Both dimensions tend to infinity through *all* bands. -/
theorem gridSide_grows (K : ℕ) : ∃ X : ℕ, ∀ x : ℕ, X ≤ x → K ≤ gridSide x := by
  refine ⟨2^(2^(4*K+7)),?_⟩
  intro x hx
  let r := Nat.log 2 x
  let u := Nat.log 2 r
  have hr : 2^(4*K+7) ≤ r := Nat.le_log_of_pow_le (by decide) hx
  have hu : 4*K+7 ≤ u := Nat.le_log_of_pow_le (by decide) hr
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  apply (Nat.le_div_iff_mul_le (show 0 < 4*u+8 by omega)).mpr
  calc
    _ ≤ u*(u+2) := by
      rw [show K*(4*u+8) = (4*K)*(u+2) by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2*u^2 := by nlinarith
    _ ≤ 2^u := grid_exp u (by omega)
    _ ≤ r := Nat.pow_log_le_self _ hrp.ne'

/-- The factorial gain comes from k^k ≤ (2k)!/k! and the binomial
coefficient bound choose(2k,k) ≤ 4^k. -/
private lemma grid_choose (k d : ℕ) (hk : 0 < k) :
    (k*d).choose k ≤ (4*d)^k := by
  have h : k^k ≤ k.factorial * 4^k := by
    calc
      _ ≤ (2*k+1-k)^k := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2*k).descFactorial k := Nat.pow_sub_le_descFactorial _ _
      _ = k.factorial * (2*k).choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
      _ ≤ k.factorial * 2^(2*k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ = _ := by rw [pow_mul]; rfl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k^k by positivity)
  calc
    _ ≤ k.factorial * 4^k * (k*d).choose k := Nat.mul_le_mul_right _ h
    _ = (k*d).descFactorial k * 4^k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ (k*d)^k * 4^k := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _)
    _ = k^k * (4*d)^k := by rw [mul_pow,mul_pow]; ring

private lemma grid_min (u : ℕ) (hu : 7 ≤ u) : 3*(4*u+8) ≤ 2^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih => rw [pow_succ 2 u]; omega

private lemma grid_bounds (x : ℕ) (hx : 2^128 ≤ x) :
    let q := gridSide x
    let L := 8*q*q*(Nat.log 2 x+2)
    3 ≤ q ∧ (2*q*L)^2 ≤ x ∧ (2*q*q*L.choose q)^2 ≤ x := by
  let r := Nat.log 2 x
  let u := Nat.log 2 r
  let q := gridSide x
  let L := 8*q*q*(r+2)
  have hr : 128 ≤ r := Nat.le_log_of_pow_le (by decide) hx
  have hu : 7 ≤ u := Nat.le_log_of_pow_le (by decide) hr
  have hq : 3 ≤ q := (Nat.le_div_iff_mul_le (show 0 < 4*u+8 by omega)).mpr
    ((grid_min u hu).trans (Nat.pow_log_le_self _ (by omega : r ≠ 0)))
  have hqu : q*(4*u+8) ≤ r := Nat.div_mul_le_self r _
  have hqr : 36*q ≤ r := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left q (by omega : 36 ≤ 4*u+8)).trans hqu
  have hqR : 32*q*(r+2) ≤ r^2 := by
    nlinarith only [Nat.mul_le_mul_right (r+2) hqr,hr, Nat.zero_le r]
  have hpow : (2^(2*q) * r^(2*q))^2 ≤ x := by
    calc
      _ ≤ (2^(2*q) * (2^(u+1))^(2*q))^2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le _)) _
      _ = 2^(q*(4*u+8)) := by
        rw [← pow_mul,← pow_add,← pow_mul]
        congr 1
        ring
      _ ≤ 2^r := Nat.pow_le_pow_right (by decide) hqu
      _ ≤ x := Nat.pow_log_le_self _ (by omega)
  refine ⟨hq,?_,?_⟩
  · have hrow : 2*q*L ≤ r^(2*q) := by
      calc
        _ = q*q*(16*q*(r+2)) := by dsimp [L]; ring
        _ ≤ r*r*r^2 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
          ((Nat.mul_le_mul_right (r+2) (by omega : 16*q ≤ 32*q)).trans hqR)
        _ = r^4 := by ring
        _ ≤ r^(2*q) := Nat.pow_le_pow_right (by omega) (by omega)
    exact (Nat.pow_le_pow_left (hrow.trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(2*q)))) 2).trans hpow
  · have hcol : L.choose q ≤ r^(2*q) := by
      have hl : L = q*(8*q*(r+2)) := by dsimp [L]; ring
      rw [hl, pow_mul]
      apply (grid_choose q _ (by omega)).trans
      apply Nat.pow_le_pow_left
      rw [show 4*(8*q*(r+2)) = 32*q*(r+2) by ring]
      exact hqR
    have hqq : 2*q*q ≤ 2^(2*q) := by
      have he : q ≤ 2^(q-1) := by have := Nat.lt_two_pow_self (n := q-1); omega
      calc
        _ ≤ 2*2^(q-1)*2^(q-1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ he) he
        _ = 2^(1+(q-1)+(q-1)) := by conv_rhs => rw [pow_add,pow_add,pow_one]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul hqq hcol) 2).trans hpow

/-- In every band above the explicit threshold, all but a fraction less
than 1/q of the primes are covered by pairwise disjoint q × q grids.
Every grid has one residue modulo q, and both its row and offset spans
are strictly below √x. The residue can vary from grid to grid. -/
theorem growing_prime_grids (x : ℕ) (hx : 2^128 ≤ x) :
    let q := gridSide x
    let L := 8*q*q*(Nat.log 2 x+2)
    3 ≤ q ∧ (2*q*L)^2 ≤ x ∧ (2*q*q*L.choose q)^2 ≤ x ∧
    ∃ F : Finset (Finset ℕ), (∀ V ∈ F, V ⊆ bandPrimes x ∧ IsPrimeRectangle x q q q q V) ∧
      (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) ∧
      q * (bandPrimes x \ F.biUnion id).card < (bandPrimes x).card := by
  let q := gridSide x
  let L := 8*q*q*(Nat.log 2 x+2)
  obtain ⟨hq,hrow,hcol⟩ := grid_bounds x hx
  have hp : 0 < q := by omega
  refine ⟨hq,hrow,hcol,rectangle_packing x q q q q hp hp hp hp ?_ ?_⟩
  · rw [show 16*q*q*q*(Nat.log 2 x+2) = 2*q*L by dsimp [L]; ring]
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hrow
  · have h : 2*q*q*L.choose q ≤ x := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hcol
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ 2*q))).trans h

end Legendre.Shared
