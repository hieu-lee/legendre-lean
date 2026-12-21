import Legendre.P2.Smooth.Discharge.Wheel.CapSweep
import Legendre.P2.Smooth.Discharge.Wheel.BinReceipt

namespace Legendre.P2.Smooth.Wheel

open MeasureTheory Ray
noncomputable section

def checkTail (W : Array ℕ) (p : SweepPort) (j : ℕ) : Bool :=
  match thresholdRows[j-1]? with
  | none => false
  | some r => decide (0 < j ∧ j ≤ lastBin ∧ r.j = j ∧
      (r.upper : ℚ) ≤ p.mark ∧ arrayAt W j ≤ p.price)

/-- A direct pick uses the raw quote. A refined pick starts at a port
no higher than the directed lower length of its logarithmic bin. -/
def checkPick (W L : Array ℕ) (cs : List SweepChunk) (j : ℕ) : Option ℕ → Bool
  | none => decide (arrayAt W j ≤ arrayAt L j)
  | some k =>
    match thresholdRows[j-1]?, cs[k]? with
    | some r, some c => decide (r.j = j ∧ c.enter.mark ≤ (r.layerFloor : ℚ)/10^12 ∧
        c.enter.price ≤ arrayAt L j)
    | _, _ => false

def checkPickChunk (W L : Array ℕ) (cs : List SweepChunk) : ℕ → List (Option ℕ) → Bool
  | _, [] => true
  | j, p :: ps => checkPick W L cs j p && checkPickChunk W L cs (j+1) ps

theorem checkPickChunk_append {W L : Array ℕ} {cs : List SweepChunk}
    {start : ℕ} {as bs : List (Option ℕ)}
    (ha : checkPickChunk W L cs start as = true)
    (hb : checkPickChunk W L cs (start+as.length) bs = true) :
    checkPickChunk W L cs start (as ++ bs) = true := by
  induction as generalizing start with
  | nil => simpa only [List.nil_append,List.length_nil,Nat.add_zero] using hb
  | cons p ps ih =>
    simp only [checkPickChunk,List.cons_append,Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1,ih ha.2 (by simpa only [List.length_cons,Nat.add_succ,Nat.succ_add] using hb)⟩

theorem checkPickChunk_index {W L : Array ℕ} {cs : List SweepChunk}
    {ps : List (Option ℕ)} {start i : ℕ} {p : Option ℕ}
    (h : checkPickChunk W L cs start ps = true) (hget : ps[i]? = some p) :
    checkPick W L cs (start+i) p = true := by
  induction ps generalizing i start with
  | nil => simp at hget
  | cons q qs ih =>
    simp only [checkPickChunk,Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hget
      subst p
      simpa only [Nat.add_zero] using h.1
    | succ i =>
      rw [List.getElem?_cons_succ] at hget
      simpa only [Nat.succ_add,Nat.add_succ] using ih h.2 hget

theorem checkPicks_of_scan {W L : Array ℕ} {cs : List SweepChunk} {ps : List (Option ℕ)}
    (hlen : ps.length = lastBin) (h : checkPickChunk W L cs 1 ps = true) :
    ∀ j, 0 < j → j ≤ lastBin → ∃ p, checkPick W L cs j p = true := by
  intro j hj hj'
  have hi : j-1 < ps.length := by omega
  refine ⟨ps[j-1],?_⟩
  have he := checkPickChunk_index h (List.getElem?_eq_getElem hi)
  rwa [show 1+(j-1)=j by omega] at he

theorem rawWidth_mono {z₀ z : ℝ} (hz : z₀ ≤ z) {W : Array ℕ}
    (hRaw : RawWidthQuotes z₀ W) : RawWidthQuotes z W := by
  intro j u hj hj' Y hy
  apply le_trans _ (hRaw j u hj hj' Y hy)
  apply Nat.cast_le.mpr
  unfold blockCount
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  exact ⟨hm.1,fun p hp => hz.trans (hm.2 p hp)⟩

theorem LayerCertificate.of_sweep {N : ℕ} {C : ℕ → ℕ} {M P W L : Array ℕ} {κ : ℚ}
    (A : SweepArrays N C M P) (hκ : 0 < (κ : ℝ)) (hκ' : (κ : ℝ) ≤ 1)
    {cs : List SweepChunk} {enter exit : SweepPort}
    (hc : ∀ c ∈ cs, c.check N M P κ = true) (hs : spliceSweep exit enter cs = true)
    {j tail : ℕ} {pick : Option ℕ} (htail : checkTail W exit tail = true)
    (hPick : checkPick W L cs j pick = true)
    {z Y : ℝ} (hRaw : RawWidthQuotes z W)
    (hj : 0 < j) (hj' : j ≤ lastBin) (hY : Real.exp ((j : ℝ)/64) ≤ Y) :
    (∀ u : ℕ, (blockCount z u ⌈Y⌉₊ : ℝ) ≤ Y*((arrayAt L j : ℝ)/LayerScale)) ∨
      layerIntegral C κ Y ≤ Y*((arrayAt L j : ℝ)/LayerScale) := by
  have hY₀ := (Real.exp_pos _).le.trans hY
  have hScale : (0 : ℝ) ≤ LayerScale := Nat.cast_nonneg _
  cases pick with
  | none =>
    have h : arrayAt W j ≤ arrayAt L j := of_decide_eq_true hPick
    exact Or.inl (fun u => (hRaw j u hj hj' Y hY).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hScale) hY₀))
  | some k =>
    unfold checkPick at hPick
    cases hr : thresholdRows[j-1]? with
    | none => simp [hr] at hPick
    | some r =>
      cases hC : cs[k]? with
      | none => simp [hr,hC] at hPick
      | some c =>
        have hPick' : r.j = j ∧ c.enter.mark ≤ (r.layerFloor : ℚ)/10^12 ∧
            c.enter.price ≤ arrayAt L j := by
          simpa only [hr,hC,decide_eq_true_eq] using hPick
        have hrOk := List.all_eq_true.mp thresholdRows_checked r (List.mem_of_getElem? hr)
        have hcMem := List.mem_of_getElem? hC
        have hLo : (c.enter.mark : ℝ) ≤ Y := by
          have h := (threshold_sound hrOk).2.1.le
          rw [hPick'.1] at h
          have hm := (Rat.cast_le (K := ℝ)).mpr hPick'.2.1
          push_cast at hm
          exact (hm.trans h).trans hY
        by_cases hEnd : Y < (exit.mark : ℝ)
        · apply Or.inr
          exact (sweep_sound A hκ hκ' hc hs hcMem hY₀ hLo hEnd).trans
            (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (Nat.cast_le.mpr hPick'.2.2) hScale) hY₀)
        · unfold checkTail at htail
          cases hT : thresholdRows[tail-1]? with
          | none => simp [hT] at htail
          | some t =>
            have hT' : 0 < tail ∧ tail ≤ lastBin ∧ t.j = tail ∧
                (t.upper : ℚ) ≤ exit.mark ∧ arrayAt W tail ≤ exit.price := by
              simpa only [hT,decide_eq_true_eq] using htail
            have htOk := List.all_eq_true.mp thresholdRows_checked t (List.mem_of_getElem? hT)
            have htY : Real.exp ((tail : ℝ)/64) ≤ Y := by
              have h := (threshold_sound htOk).2.2.le
              rw [hT'.2.2.1] at h
              exact h.trans ((show (t.upper : ℝ) ≤ (exit.mark : ℝ) by
                exact_mod_cast hT'.2.2.2.1).trans (le_of_not_gt hEnd))
            have hTop := hT'.2.2.2.2.trans ((sweep_exit_price hc hs hcMem).trans hPick'.2.2)
            exact Or.inl (fun u => (hRaw tail u hT'.1 hT'.2.1 Y htY).trans
              (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (Nat.cast_le.mpr hTop) hScale) hY₀))

theorem layerDensity_of_sweep {R : Ray} (Cr : R.Certificate) (hδ : R.delta ≤ 1/2)
    {N : ℕ} {C : ℕ → ℕ} {M P W L : Array ℕ} {κ : ℚ}
    (hκ : κ = R.delta/(1-R.delta)) (A : SweepArrays N C M P)
    {cs : List SweepChunk} {enter exit : SweepPort}
    (hc : ∀ c ∈ cs, c.check N M P κ = true) (hs : spliceSweep exit enter cs = true)
    {tail : ℕ} (htail : checkTail W exit tail = true)
    (hPick : ∀ j, 0 < j → j ≤ lastBin → ∃ p, checkPick W L cs j p = true)
    (hRaw : ∀ n, R.InSlab n → RawWidthQuotes (R.z n) W) :
    R.LayerDensityQuotes C (fun j => (quote L j : ℝ)) := by
  intro n q j hn hq hj hj' hy
  let d : ℝ := R.delta
  have hd : 0 < d := Rat.cast_pos.mpr Cr.delta_pos
  have hd' : d < 1 := (by exact_mod_cast Cr.delta_lt_one : (R.delta : ℝ) < 1)
  have hhalf : d ≤ 1/2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hδ
    push_cast at h
    exact h
  have hkEq : (κ : ℝ) = d/(1-d) := by rw [hκ]; simp only [d,Rat.cast_div,Rat.cast_sub,Rat.cast_one]
  have hk : 0 < (κ : ℝ) := by rw [hkEq]; exact div_pos hd (sub_pos.mpr hd')
  have hk' : (κ : ℝ) ≤ 1 := by
    rw [hkEq]
    exact (div_le_one (sub_pos.mpr hd')).mpr (by linarith)
  obtain ⟨p,hp⟩ := hPick j hj hj'
  have h := LayerCertificate.of_sweep A hk hk' hc hs htail hp (hRaw n hn) hj hj' hy
  have hLength : R.shiftLength n/q = (κ : ℝ)*(R.shortLength n/q) := by
    rw [hkEq]
    change 2*d*(n : ℝ)/q = (d/(1-d))*(2*(1-d)*(n : ℝ)/q)
    field_simp [(sub_pos.mpr hd').ne']
  rw [hLength]
  simpa only [quote,arrayAt,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,
    LayerScale,layerIntegral,Nat.cast_pow,Nat.cast_ofNat] using h

end
end Legendre.P2.Smooth.Wheel
