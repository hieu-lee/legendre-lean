import Legendre.P2.Moment.Euler
import Legendre.P2.Capacity.PrimeTable

/-! Fixed-point receipts for the Euler prefix, linked to the verified prime table. -/

namespace Legendre.P2.Moment

open Finset

def eulerReceiptScale : ℕ := 10^12

def eulerQuote (x : ℕ) : ℚ := (x : ℚ) / eulerReceiptScale

/-- The fixed-point carry for one factor and a witness for its lower root. -/
structure EulerRow where
  prime : ℕ
  root : ℕ
  exit : ℕ

private def EulerRow.den (row : EulerRow) : ℕ :=
  (row.prime - 1)*row.prime*row.root

private def EulerRow.extra (row : EulerRow) : ℕ :=
  (row.prime+1)*rootScale

private def checkEulerRows (n out : ℕ) : ℕ → List EulerRow → Bool
  | enter, [] => enter == out
  | enter, row :: rows =>
    decide (1 < row.prime ∧ 0 < row.root ∧ row.root^n ≤ row.prime*rootScale^n ∧
      enter*(row.den+row.extra) ≤ row.exit*row.den) &&
      checkEulerRows n out row.exit rows

/-- The reference labels for a half-open slice of the verified prime table. -/
noncomputable def eulerLabels (oddWheel : Bool) (a b : ℕ) : List ℕ :=
  (Capacity.primeList a b).filter fun p => decide (oddWheel = true → ¬ p ∣ 210)

/-- Check the labels and integers against the supplied prime slice. -/
def checkEulerBlock (n enter out : ℕ) (labels : List ℕ) (rows : List EulerRow) : Bool :=
  decide (rows.map EulerRow.prime = labels) && checkEulerRows n out enter rows

private theorem primeFactor_nonneg {p : ℕ} (hp : 1 < p) (n : ℕ) :
    0 ≤ primeFactor n p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold primeFactor rootLower
  positivity

private theorem factor_le_row {n : ℕ} (hn : n ≠ 0) (row : EulerRow)
    (hp : 1 < row.prime) (hr : 0 < row.root)
    (hpow : row.root^n ≤ row.prime*rootScale^n) :
    primeFactor n row.prime ≤ ((row.den+row.extra : ℕ) : ℚ) / row.den := by
  have hp' : (1 : ℚ) < row.prime := by exact_mod_cast hp
  have hscale : (0 : ℚ) < rootScale := by norm_num [rootScale]
  have hr' : (0 : ℚ) < row.root := by exact_mod_cast hr
  have hroot : (row.root : ℚ) / rootScale ≤ rootLower n row.prime := by
    unfold rootLower
    apply div_le_div_of_nonneg_right _ hscale.le
    exact_mod_cast (Nat.le_nthRoot_iff hn).mpr hpow
  calc
    _ ≤ 1 + ((row.prime : ℚ)+1) / (((row.prime : ℚ)-1)*row.prime) /
          ((row.root : ℚ) / rootScale) := by
      unfold primeFactor
      have hnum : (0 : ℚ) ≤ ((row.prime : ℚ)+1) / (((row.prime : ℚ)-1)*row.prime) := by
        positivity
      exact add_le_add (le_refl 1) (div_le_div_of_nonneg_left hnum (div_pos hr' hscale) hroot)
    _ = _ := by
      unfold EulerRow.den EulerRow.extra
      push_cast [Nat.cast_sub (show 1 ≤ row.prime by omega)]
      field_simp

private theorem checkEulerRows_sound (n out : ℕ) (hn : n ≠ 0) (rows : List EulerRow)
    {enter : ℕ} (h : checkEulerRows n out enter rows = true) :
    0 ≤ (rows.map (fun row => primeFactor n row.prime)).prod ∧
      eulerQuote enter * (rows.map (fun row => primeFactor n row.prime)).prod ≤ eulerQuote out := by
  induction rows generalizing enter with
  | nil =>
    simp only [checkEulerRows, beq_iff_eq] at h
    simp [h]
  | cons row rows ih =>
    simp only [checkEulerRows, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, hr, hpow, hcross⟩, hs⟩ := h
    obtain ⟨hpos, htail⟩ := ih hs
    have hd : (0 : ℚ) < row.den := by
      unfold EulerRow.den
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0 < row.prime - 1) (by omega : 0 < row.prime)) hr
    have hstep : eulerQuote enter * primeFactor n row.prime ≤ eulerQuote row.exit := by
      calc
        _ ≤ eulerQuote enter * (((row.den+row.extra : ℕ) : ℚ) / row.den) :=
          mul_le_mul_of_nonneg_left (factor_le_row hn row hp hr hpow) (by unfold eulerQuote; positivity)
        _ ≤ _ := by
          unfold eulerQuote
          rw [div_mul_div_comm, div_le_div_iff₀ (by unfold eulerReceiptScale; positivity)
            (by unfold eulerReceiptScale; positivity)]
          have hc : (enter : ℚ) * (row.den+row.extra : ℕ) ≤ (row.exit : ℚ)*row.den := by
            exact_mod_cast hcross
          calc
            _ = ((enter : ℚ) * (row.den+row.extra : ℕ)) * eulerReceiptScale := rfl
            _ ≤ ((row.exit : ℚ)*row.den) * eulerReceiptScale :=
              mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
            _ = _ := by ring
    simp only [List.map_cons, List.prod_cons]
    refine ⟨mul_nonneg (primeFactor_nonneg hp n) hpos, ?_⟩
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hstep hpos).trans htail

/-- The Euler product on the half-open prefix below `b`. -/
def eulerBefore (n b : ℕ) (oddWheel : Bool) : ℚ :=
  ∏ p ∈ (range b).filter (fun p => p.Prime ∧ (oddWheel = true → ¬ p ∣ 210)), primeFactor n p

private theorem eulerBefore_split (n : ℕ) (oddWheel : Bool) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ 65536) :
    eulerBefore n b oddWheel = eulerBefore n a oddWheel *
      ((eulerLabels oddWheel a b).map (primeFactor n)).prod := by
  let S := (range a).filter (fun p => p.Prime ∧ (oddWheel = true → ¬ p ∣ 210))
  let T := (eulerLabels oddWheel a b).toFinset
  have hem (p : ℕ) : p ∈ T ↔ a ≤ p ∧ p < b ∧ p.Prime ∧ (oddWheel = true → ¬ p ∣ 210) := by
    simp only [T, eulerLabels, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      Capacity.mem_primeList hb]
    tauto
  have hd : Disjoint S T := disjoint_left.mpr fun p hp ht =>
    (not_le_of_gt (mem_range.mp (mem_filter.mp hp).1)) ((hem p).mp ht).1
  have he : (range b).filter (fun p => p.Prime ∧ (oddWheel = true → ¬ p ∣ 210)) = S ∪ T := by
    ext p
    simp only [mem_union, S, mem_filter, mem_range, hem]
    constructor
    · rintro ⟨hp, hpr, ho⟩
      exact (lt_or_ge p a).elim (fun h => Or.inl ⟨h, hpr, ho⟩) (fun h => Or.inr ⟨h, hp, hpr, ho⟩)
    · rintro (⟨hp, hpr, ho⟩ | ⟨_, hp, hpr, ho⟩)
      · exact ⟨hp.trans_le hab, hpr, ho⟩
      · exact ⟨hp, hpr, ho⟩
  have hnodup : (eulerLabels oddWheel a b).Nodup :=
    (Capacity.nodup_primeList a b).filter _
  unfold eulerBefore
  rw [he, prod_union hd, List.prod_toFinset _ hnodup]

/-- A block receipt transports an upper quote for the exact Euler product. -/
theorem checkEulerBlock_sound (n : ℕ) (hn : n ≠ 0) (oddWheel : Bool) {a b enter out : ℕ}
    (hab : a ≤ b) (hb : b ≤ 65536) {labels : List ℕ}
    (hlabels : labels = eulerLabels oddWheel a b) (rows : List EulerRow)
    (h : checkEulerBlock n enter out labels rows = true)
    (he : eulerBefore n a oddWheel ≤ eulerQuote enter) :
    eulerBefore n b oddWheel ≤ eulerQuote out := by
  simp only [checkEulerBlock, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc := checkEulerRows_sound n out hn rows h.2
  have hm : rows.map EulerRow.prime = eulerLabels oddWheel a b := h.1.trans hlabels
  have hmap : rows.map (fun row => primeFactor n row.prime) =
      (eulerLabels oddWheel a b).map (primeFactor n) := by
    rw [← hm]
    change rows.map (primeFactor n ∘ EulerRow.prime) =
      (rows.map EulerRow.prime).map (primeFactor n)
    rw [List.map_map]
  rw [hmap] at hc
  rw [eulerBefore_split n oddWheel hab hb]
  exact (mul_le_mul_of_nonneg_right he hc.1).trans hc.2

end Legendre.P2.Moment
