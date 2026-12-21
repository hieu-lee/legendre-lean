import Legendre.P2.Tree.AnchorBandData
import Legendre.P2.Tree.AnchorWitnessSound
import Legendre.P2.Tree.AnchorReciprocalLog

namespace Legendre.P2.Tree.Anchor
open Finset Real

/-- The band log quote is the upper fixed-point logarithm bound at a dyadic endpoint. -/
theorem bandLogUpper_spec {k b : ℕ} (hb : 2^k ≤ b) :
    log (b : ℝ) ≤ (bandLogUpper k b : ℝ) / 10^9 := by
  have h := (reciprocalLog_endpoint hb).2
  have e : bandLogUpper k b = (reciprocalLogBounds k b (2^k)).2 := rfl
  have hq : ((reciprocalLogScale : ℕ) : ℝ) = 10^9 := by norm_num [reciprocalLogScale]
  rw [hq] at h
  rw [e]
  exact h

theorem productBand_window {k a b lo hi : ℕ} (hka : 2^k ≤ a) (ha₂ : 2 ≤ a)
    (hab : a ≤ b) (hv : Encloses a (lo, hi))
    (hc : bandLogUpper k b * hi * 10^4 ≤ 11266 * 10^9 * 10^15)
    {z : ℝ} (ha : (a : ℝ) < z) (hb : z ≤ b) :
    log z * oddDensity z ≤ 1.1266 := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha₂
  have hz₀ : 0 < z := by linarith only [haR, ha]
  have hlz : 0 ≤ log z := log_nonneg (by linarith only [haR, ha])
  have hu : prefixProduct a ≤ (hi : ℝ) / 10^15 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    simpa only [Encloses, scale, Nat.cast_pow, Nat.cast_ofNat, mul_comm (prefixProduct a)] using hv.2
  have hlu := bandLogUpper_spec (hka.trans hab)
  have hlog : log z ≤ (bandLogUpper k b : ℝ) / 10^9 := (log_le_log hz₀ hb).trans hlu
  have hcheck : ((bandLogUpper k b : ℝ)/10^9) * ((hi : ℝ)/10^15) ≤ 1.1266 := by
    have ht : (bandLogUpper k b : ℝ) * hi * 10^4 ≤ 11266 * 10^9 * 10^15 := by exact_mod_cast hc
    linarith only [ht]
  calc
    _ ≤ log z * prefixProduct a := mul_le_mul_of_nonneg_left (oddDensity_le_prefix ha) hlz
    _ ≤ (bandLogUpper k b : ℝ)/10^9 * ((hi : ℝ)/10^15) :=
      mul_le_mul hlog hu (prefix_pos _).le (hlz.trans hlog)
    _ ≤ _ := hcheck

/-- The independent numeric receipts transport the enclosure and certify their cells. -/
theorem checkProductBand_spec {k b a : ℕ} {rows : List (List ℕ)} {seed w : ℕ × ℕ}
    (hb : 1 ≤ b) (hka : 2^k ≤ a) (ha : 2 ≤ a) (hae : a % 2 = 0) (hab : b ≤ a)
    (hu : productBandEnd a rows ≤ b^2) (hv : Encloses a seed)
    (h : checkProductBand k (Primes.divisorMask b) a seed rows = (w, true)) :
    Encloses (productBandEnd a rows) w ∧ ∀ z : ℝ, (a : ℝ) < z →
      z ≤ productBandEnd a rows → log z * oddDensity z ≤ 1.1266 := by
  induction rows generalizing a seed w with
  | nil =>
    simp only [checkProductBand, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    refine ⟨?_, fun z hz hz' => ?_⟩
    · simpa [productBandEnd] using hv
    · exact (not_lt_of_ge (by simpa [productBandEnd] using hz') hz).elim
  | cons row rows ih =>
    let c := a + 2 * row.length
    let r := checkWitnesses a (Primes.divisorMask b) seed.1 seed.2 row
    let n := checkProductBand k (Primes.divisorMask b) c r.1 rows
    change (n.1, r.2 && decide (bandLogUpper k c * seed.2 * 10^4 ≤ 11266 * 10^9 * 10^15) &&
      n.2) = (w, true) at h
    simp only [Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hn₁, ⟨hr, hc⟩, hn₂⟩ := h
    have hR : checkWitnesses a (Primes.divisorMask b) seed.1 seed.2 row =
        ((r.1.1, r.1.2), true) := Prod.ext (by cases r.1; rfl) hr
    have hEnd : productBandEnd a (row :: rows) = productBandEnd c rows := by
      simp only [productBandEnd, List.map_cons, List.sum_cons, c]
      omega
    rw [hEnd] at hu ⊢
    have hc₀ : a ≤ c := by dsimp [c]; omega
    have hc₁ : c ≤ productBandEnd c rows := by unfold productBandEnd; omega
    have hrState := checkWitnesses_spec (b := b) rfl hb ha hae hab (hc₁.trans hu) hv hR
    have ht := ih (a := c) (hka.trans hc₀) (ha.trans hc₀) (by dsimp [c]; omega)
      (hab.trans hc₀) hu hrState (Prod.ext hn₁ hn₂)
    refine ⟨ht.1, fun z hz hz' => ?_⟩
    rcases le_or_gt z (c : ℝ) with hzc | hzc
    · exact productBand_window hka ha hc₀ hv hc hz hzc
    · exact ht.2 z hzc hz'

end Legendre.P2.Tree.Anchor
