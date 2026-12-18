import Legendre.EulerProfile
import Legendre.P2.ShiftError

/-!
# Shift-averaged intervals

Sum the counts of S translates (a+s, b+s] of one interval before taking
any absolute value: by `shift_error` the summed floor error for a modulus m
is at most m/4, against up to S for the S separate intervals.

As a sieve family the averaged intervals keep the Euler-scale bounds of a
single interval, with the floor error of each label m ≤ D costing d₀·m/4
for the root modulus d₀ instead of 1. A positive weighted sum over the translates puts a
witness in one of them.
-/

open Finset
namespace Legendre.P2.Shifts
open Legendre.Rough Legendre.EulerSieve Legendre.LinearSieve

/-- The multiples of d₀ in S translates (a+s, b+s] of one interval, as a sieve
family on the cofactors: the label e counts the multiples of d₀·e whose
cofactor avoids the mask. The root d₀ = 1 gives the plain translates, and
d₀ = p or p·q the marked and outer terms of the Greaves ledger. The loss is
the summed floor error of every label up to D. -/
def shifts (a b S d₀ D : ℕ) : Family where
  mass := S * (b - a : ℕ) / d₀
  budget := D
  count e P := ∑ s ∈ range S, ((sift P ((a + s)/(d₀*e)) ((b + s)/(d₀*e))).card : ℚ)
  loss := expense D (fun m => ∑ s ∈ range S,
    ((sift ∅ ((a + s)/(d₀*m)) ((b + s)/(d₀*m))).card : ℚ) - S * (b - a : ℕ) / ((d₀*m : ℕ) : ℚ))
  mass_nonneg := by positivity
  count_nonneg _ _ := sum_nonneg fun _ _ => Nat.cast_nonneg _
  loss_nonneg _ _ := sum_nonneg fun _ _ => abs_nonneg _
  split e _ hP p hp hf := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [show d₀ * (e * p) = d₀ * e * p from (mul_assoc _ _ _).symm,
      ← Nat.div_div_eq_div_mul (a + s) (d₀ * e) p, ← Nat.div_div_eq_div_mul (b + s) (d₀ * e) p]
    exact_mod_cast sift_insert hP hp hf ((a + s)/(d₀*e)) ((b + s)/(d₀*e))
  separate e _ _ _ hp hf := expense_separate _ _ e hp hf

private theorem sift_empty_card (u v : ℕ) : (sift ∅ u v).card = v - u := by
  simp [sift]

/-- Empty masks: the label's own floor error is one term of its loss. -/
theorem shifts_leaf (a b S d₀ D : ℕ) : Leaf (shifts a b S d₀ D) := by
  intro e he hb
  have hb' : (e:ℚ) ≤ D := hb
  have h₁ : 1 ∈ labels D e ∅ := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le he).mpr ?_⟩, ?_⟩
    · rw [one_mul]; exact_mod_cast hb'
    · simp
  have hc := single_le_sum (f := fun m => |∑ s ∈ range S,
    ((sift ∅ ((a + s)/(d₀*(e*m))) ((b + s)/(d₀*(e*m)))).card : ℚ) -
      S * (b - a : ℕ) / ((d₀*(e*m) : ℕ) : ℚ)|)
    (fun _ _ => abs_nonneg _) h₁
  simpa only [mul_one, shifts, expense, Nat.cast_mul, div_div] using hc

/-- The averaged floor errors of the labels up to D cost at most d₀·D²/4. -/
theorem shifts_loss (a b S d₀ D : ℕ) (hab : a ≤ b) (hd₀ : 0 < d₀) (P : Finset ℕ) :
    (shifts a b S d₀ D).loss 1 P ≤ d₀ * (D:ℚ)^2 / 4 := by
  simp only [shifts]
  unfold expense
  have hR : ∀ m ∈ labels D 1 P, |∑ s ∈ range S,
      ((sift ∅ ((a + s)/(d₀*(1*m))) ((b + s)/(d₀*(1*m)))).card : ℚ) -
        S * (b - a : ℕ) / ((d₀*(1*m) : ℕ) : ℚ)| ≤ d₀ * D / 4 := by
    intro m hm
    have hm0 : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
    have hmD : m ≤ D := by simpa using (mem_Icc.mp (mem_filter.mp hm).1).2
    have h := shift_error a b S (d₀*m) hab (Nat.mul_pos hd₀ hm0)
    simp only [one_mul, sift_empty_card]
    have e : ∑ s ∈ range S, (((b + s) / (d₀*m) - (a + s) / (d₀*m) : ℕ) : ℚ) =
        ((∑ s ∈ range S, ((b + s) / (d₀*m) - (a + s) / (d₀*m) : ℕ) : ℕ) : ℚ) := by
      push_cast; rfl
    rw [e]
    refine h.trans ?_
    have : ((d₀*m : ℕ) : ℚ) ≤ d₀ * D := by push_cast; gcongr
    linarith
  have hcard : (labels D 1 P).card ≤ D := (card_filter_le _ _).trans (by simp)
  calc ∑ m ∈ labels D 1 P, _ ≤ ∑ _m ∈ labels D 1 P, (d₀ * D : ℚ) / 4 := sum_le_sum hR
    _ = (labels D 1 P).card * ((d₀ * D : ℚ) / 4) := by simp
    _ ≤ D * ((d₀ * D : ℚ) / 4) := by gcongr
    _ = d₀ * (D:ℚ)^2 / 4 := by ring

/-- **Shift-averaged Euler sieve.** For the multiples of d₀ in S translates of
(a, b] and a mask of primes up to 2^k, the summed sifted count of the
cofactors is within the fee of S·(b − a)/d₀·density, up to d₀·D²/4 for the
level D. -/
theorem shifts_euler {k s : ℕ} (sc : Scale k) (hs : 0 < s) {a b S d₀ D : ℕ} (hab : a ≤ b)
    (hd₀ : 0 < d₀) (hD : (2:ℝ)^(phi sc.κ sc.c s) ≤ D) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ 2^k) :
    (1 - Legendre.EulerSieve.fee true s) * (S * (b - a : ℕ) / d₀ * density P) - d₀ * (D:ℚ)^2 / 4
        ≤ ∑ t ∈ range S, ((sift P ((a + t)/d₀) ((b + t)/d₀)).card : ℚ) ∧
      ∑ t ∈ range S, ((sift P ((a + t)/d₀) ((b + t)/d₀)).card : ℚ) ≤
        (1 + Legendre.EulerSieve.fee false s) * (S * (b - a : ℕ) / d₀ * density P)
          + d₀ * (D:ℚ)^2 / 4 := by
  have he := family_euler (shifts a b S d₀ D) (shifts_leaf a b S d₀ D) sc (P := P)
    (fun p h => (hP p h).1) (fun p h => (hP p h).2) (s := (s:ℚ)) (by exact_mod_cast hs)
    (by simpa [shifts] using hD)
  have hc := shifts_loss a b S d₀ D hab hd₀ P
  obtain ⟨lo, hi⟩ := he
  simp only [shifts, mul_one] at lo hi hc
  constructor <;> linarith

end Legendre.P2.Shifts
