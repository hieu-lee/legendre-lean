import Legendre.P2.Tree.AnchorGrid
import Legendre.P2.Tree.AnchorWitnessData

/-!
# Soundness of the odd block witnesses

A nonzero witness proves compositeness by division. Every zero-marked
integer divides the final block product. Coprimality of that product with
the cached divisor mask proves all zero markers prime simultaneously.
-/

namespace Legendre.P2.Tree.Anchor

private theorem scan_dvd (p : ℕ) (ws : List ℕ) (v : WitnessScan) :
    v.primeProduct ∣ (scanWitnesses p ws v).primeProduct := by
  induction ws generalizing p v with
  | nil => exact dvd_rfl
  | cons w ws ih =>
    rw [scanWitnesses]
    split
    · exact (dvd_mul_right v.primeProduct p).trans (ih _ _)
    · exact ih _ _

private theorem not_prime_even {n : ℕ} (hn : 2 < n) (he : n % 2 = 0) : ¬n.Prime := by
  intro hp
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  omega

private theorem prefix_two {a : ℕ} (ha : 2 ≤ a) (hae : a % 2 = 0) :
    prefixProduct (a + 2) =
      if (a + 1).Prime then (1 - 1 / ((a + 1 : ℕ) : ℝ)) * prefixProduct a
      else prefixProduct a := by
  have hnot : ¬(a + 1 + 1).Prime := not_prime_even (by omega) (by omega)
  have hh : ¬((a + 1 + 1).Prime ∧ 3 ≤ a + 1 + 1) := fun h => hnot h.1
  rw [show a + 2 = a + 1 + 1 by omega, prefix_succ (a + 1), ite_eq_right hh, prefix_succ a]
  simp only [show 3 ≤ a + 1 by omega, and_true]

private theorem rounded_mul {a : ℕ} (ha : 2 ≤ a) (v : ℕ) :
    ((v * a : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) =
      (1 - 1 / ((a + 1 : ℕ) : ℝ)) * (v : ℝ) := by
  have h : (a : ℝ) / ((a + 1 : ℕ) : ℝ) = 1 - 1 / ((a + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [Nat.cast_mul, mul_div_assoc, h, mul_comm]

private theorem round_pair {a lo hi : ℕ} (ha : 2 ≤ a) (hae : a % 2 = 0)
    (hp : (a + 1).Prime) (hv : Encloses a (lo, hi)) :
    Encloses (a + 2) (lo * a / (a + 1), (hi * a + a) / (a + 1)) := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hf : 0 ≤ 1 - 1 / ((a + 1 : ℕ) : ℝ) := by
    push_cast
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  unfold Encloses at hv ⊢
  rw [prefix_two ha hae, ite_eq_left hp]
  constructor
  · refine (round_down (lo*a) (a+1) (by omega)).trans ?_
    rw [rounded_mul ha, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv.1 hf
  · have h := round_up (hi*a) (a+1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    refine le_trans ?_ h
    rw [rounded_mul ha, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv.2 hf

private theorem scan_encloses {b a : ℕ} {ws : List ℕ} {v : WitnessScan}
    (hb : 1 ≤ b) (ha : 2 ≤ a) (hae : a % 2 = 0) (hlab : b ≤ a)
    (hu : a + 2 * ws.length ≤ b^2) (hv : Encloses a (v.lower, v.upper))
    (hgood : (scanWitnesses (a + 1) ws v).divisorsValid = true)
    (hcop : (scanWitnesses (a + 1) ws v).primeProduct.Coprime (Primes.divisorMask b)) :
    let r := scanWitnesses (a + 1) ws v
    Encloses (a + 2 * ws.length) (r.lower, r.upper) := by
  induction ws generalizing a v with
  | nil => simpa [scanWitnesses] using hv
  | cons w ws ih =>
    have he : a + 2 * (w :: ws).length = (a + 2) + 2 * ws.length := by
      simp only [List.length_cons]
      omega
    by_cases hw : w = 0
    · let next : WitnessScan :=
        { v with primeProduct := v.primeProduct * (a + 1)
                 lower := v.lower * a / (a + 1)
                 upper := (v.upper * a + a) / (a + 1) }
      have hscan : scanWitnesses (a + 1) (w :: ws) v = scanWitnesses (a + 2 + 1) ws next := by
        simp only [scanWitnesses, ite_eq_left hw, next, Nat.add_sub_cancel]
      rw [hscan] at hgood hcop ⊢
      have hd : a + 1 ∣ (scanWitnesses (a + 2 + 1) ws next).primeProduct :=
        (dvd_mul_left (a + 1) v.primeProduct).trans (scan_dvd _ _ next)
      have hcp := hcop.coprime_dvd_left hd
      have hp : (a + 1).Prime := by
        apply (Primes.blockPrime_correct hb (show a + 1 ≤ b^2 by omega)).mp
        have hlt : ¬ a + 1 ≤ b := by omega
        have hg : (a + 1).gcd (Primes.divisorMask b) = 1 := hcp
        simp [Primes.blockPrime, hlt, hg]
      rw [he]
      exact ih (by omega) (by omega) (by omega) (by omega)
        (round_pair ha hae hp hv) hgood hcop
    · let next : WitnessScan :=
        { v with divisorsValid :=
            v.divisorsValid && decide (1 < w ∧ w < a + 1) && ((a + 1) % w == 0) }
      have hscan : scanWitnesses (a + 1) (w :: ws) v = scanWitnesses (a + 2 + 1) ws next := by
        simp only [scanWitnesses, ite_eq_right hw, next]
      rw [hscan] at hgood hcop ⊢
      have good_before (p : ℕ) (xs : List ℕ) (u : WitnessScan)
          (hu : (scanWitnesses p xs u).divisorsValid = true) : u.divisorsValid = true := by
        induction xs generalizing p u with
        | nil => exact hu
        | cons w xs ih =>
          rw [scanWitnesses] at hu
          split at hu
          · have hh := ih _ _ hu
            exact hh
          · have hh := ih _ _ hu
            exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1
      have hn := good_before _ _ next hgood
      simp only [next, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn
      have hp : ¬(a + 1).Prime := Nat.not_prime_of_dvd_of_ne
        (Nat.dvd_of_mod_eq_zero hn.2) (by omega) (by omega)
      have hh : Encloses (a + 2) (next.lower, next.upper) := by
        change Encloses (a + 2) (v.lower, v.upper)
        unfold Encloses at hv ⊢
        rw [prefix_two ha hae, ite_eq_right hp]
        exact hv
      rw [he]
      exact ih (by omega) (by omega) (by omega) (by omega) hh hgood hcop

/-- A successful block check transports the rounded prefix enclosure. -/
theorem checkWitnesses_spec {a b mask lo hi L U : ℕ} {ws : List ℕ}
    (hm : Primes.divisorMask b = mask)
    (hb : 1 ≤ b) (ha : 2 ≤ a) (hae : a % 2 = 0) (hab : b ≤ a)
    (hu : a + 2 * ws.length ≤ b^2) (hv : Encloses a (lo, hi))
    (h : checkWitnesses a mask lo hi ws = ((L, U), true)) :
    Encloses (a + 2 * ws.length) (L, U) := by
  subst mask
  unfold checkWitnesses at h
  simp only [Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hl, hh⟩, hgood, hcop⟩ := h
  have hs := scan_encloses hb ha hae hab hu hv hgood hcop
  dsimp only at hs
  rwa [hl, hh] at hs

end Legendre.P2.Tree.Anchor
