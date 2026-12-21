import Legendre.P2.Smooth.Discharge.Wheel.UniformEnvelope

namespace Legendre.P2.Smooth.Wheel

structure UniformPick where
  envelope : ℕ
  cell : Option ℕ

def checkUniformPick (E : List DensityEnvelope) (W : Array ℕ) (j : ℕ) (p : UniformPick) : Bool :=
  match E[p.envelope]?, thresholdRows[j-1]? with
  | some e, some r =>
    let g : ℚ := (r.rawFloor : ℚ)/10^8
    let d : ℚ := (arrayAt W j : ℚ)/LayerScale
    decide (r.j = j) &&
      match p.cell with
      | none => decide ((e.last : ℚ) ≤ g ∧ e.tail ≤ d)
      | some k =>
        match e.cells[k]? with
        | none => false
        | some c => decide ((c.cap : ℚ) ≤ d*g ∧ c.after ≤ d)
  | _, _ => false

def checkUniformChunk (E : List DensityEnvelope) (W : Array ℕ) :
    ℕ → List UniformPick → Bool
  | _, [] => true
  | j, p :: ps => checkUniformPick E W j p && checkUniformChunk E W (j+1) ps

theorem checkUniformChunk_append {E : List DensityEnvelope} {W : Array ℕ}
    {start : ℕ} {as bs : List UniformPick}
    (ha : checkUniformChunk E W start as = true)
    (hb : checkUniformChunk E W (start+as.length) bs = true) :
    checkUniformChunk E W start (as ++ bs) = true := by
  induction as generalizing start with
  | nil => simpa only [List.nil_append,List.length_nil,Nat.add_zero] using hb
  | cons p ps ih =>
    simp only [checkUniformChunk,List.cons_append,Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1,ih ha.2 (by simpa only [List.length_cons,Nat.add_succ,Nat.succ_add] using hb)⟩

private theorem uniformChunk_index {E : List DensityEnvelope} {W : Array ℕ}
    {ps : List UniformPick} {start i : ℕ} {p : UniformPick}
    (h : checkUniformChunk E W start ps = true) (hget : ps[i]? = some p) :
    checkUniformPick E W (start+i) p = true := by
  induction ps generalizing i start with
  | nil => simp at hget
  | cons q qs ih =>
    simp only [checkUniformChunk,Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hget
      subst p
      simpa only [Nat.add_zero] using h.1
    | succ i =>
      rw [List.getElem?_cons_succ] at hget
      simpa only [Nat.succ_add,Nat.add_succ] using ih h.2 hget

theorem uniformPicks_of_scan {E : List DensityEnvelope} {W : Array ℕ} {ps : List UniformPick}
    (hlen : ps.length = lastBin) (h : checkUniformChunk E W 1 ps = true) :
    ∀ j, 0 < j → j ≤ lastBin → ∃ p, checkUniformPick E W j p = true := by
  intro j hj hj'
  have hi : j-1 < ps.length := by omega
  refine ⟨ps[j-1],?_⟩
  have he := uniformChunk_index h (List.getElem?_eq_getElem hi)
  rwa [show 1+(j-1)=j by omega] at he

/-- Every logarithmic threshold is assigned a verified envelope and
either its tail or a finite cell that can pay the whole suffix. -/
theorem rawWidth_of_uniform_picks {E : List DensityEnvelope} {W : Array ℕ} {z : ℝ}
    (hE : ∀ e ∈ E, e.Sound z)
    (hP : ∀ j, 0 < j → j ≤ lastBin → ∃ p, checkUniformPick E W j p = true) :
    RawWidthQuotes z W := by
  intro j u hj hj' Y hy
  obtain ⟨p,hp⟩ := hP j hj hj'
  unfold checkUniformPick at hp
  cases hEntry : E[p.envelope]? with
  | none => simp [hEntry] at hp
  | some e =>
    have he := hE e (List.mem_of_getElem? hEntry)
    cases ht : thresholdRows[j-1]? with
    | none => simp [hEntry,ht] at hp
    | some r =>
      simp only [hEntry,ht,Bool.and_eq_true,decide_eq_true_eq] at hp
      have hChecked := List.all_eq_true.mp thresholdRows_checked r (List.mem_of_getElem? ht)
      let g : ℝ := (r.rawFloor : ℝ)/10^8
      let d : ℝ := (arrayAt W j : ℝ)/LayerScale
      have hg : 0 ≤ g := by unfold g; positivity
      have hd : 0 ≤ d := by unfold d; positivity
      have hLen : g ≤ Y := by
        have h := (threshold_sound hChecked).1.trans (threshold_sound hChecked).2.1.le
        rw [hp.1] at h
        exact h.trans hy
      cases hc : p.cell with
      | none =>
        have h : (e.last : ℝ) ≤ g ∧ (e.tail : ℝ) ≤ d := by
          have hr : (e.last : ℚ) ≤ (r.rawFloor : ℚ)/10^8 ∧ e.tail ≤ (arrayAt W j : ℚ)/LayerScale := by
            simpa only [hc,decide_eq_true_eq] using hp.2
          refine ⟨?_, ?_⟩
          · show (e.last : ℝ) ≤ (r.rawFloor : ℝ)/10^8
            have h := (Rat.cast_le (K := ℝ)).mpr hr.1
            push_cast at h
            exact h
          · show (e.tail : ℝ) ≤ (arrayAt W j : ℝ)/LayerScale
            have h := (Rat.cast_le (K := ℝ)).mpr hr.2
            push_cast [LayerScale] at h ⊢
            exact h
        exact (he.tail u Y (h.1.trans hLen)).trans (mul_le_mul_of_nonneg_left h.2 (hg.trans hLen))
      | some k =>
        cases hCell : e.cells[k]? with
        | none => simp [hc,hCell] at hp
        | some c =>
          have hh : (c.cap : ℚ) ≤ ((arrayAt W j : ℚ)/LayerScale)*((r.rawFloor : ℚ)/10^8) ∧
              c.after ≤ (arrayAt W j : ℚ)/LayerScale := by
            simpa only [hc,hCell,decide_eq_true_eq] using hp.2
          have h1 : (c.cap : ℝ) ≤ (arrayAt W j : ℝ)/LayerScale*((r.rawFloor : ℝ)/10^8) := by
            have h := (Rat.cast_le (K := ℝ)).mpr hh.1
            push_cast [LayerScale] at h ⊢
            exact h
          have h2 : (c.after : ℝ) ≤ (arrayAt W j : ℝ)/LayerScale := by
            have h := (Rat.cast_le (K := ℝ)).mpr hh.2
            push_cast [LayerScale] at h ⊢
            exact h
          exact envelope_quote he (List.mem_of_getElem? hCell) hg hLen hd h1 h2

def DensityCaps (z : ℝ) (cs : List DensityCell) : Prop :=
  ∀ c ∈ cs, ∀ u, blockCount z u c.right ≤ c.cap

theorem densityCaps_append {z : ℝ} {as bs : List DensityCell}
    (ha : DensityCaps z as) (hb : DensityCaps z bs) : DensityCaps z (as ++ bs) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (ha c) (hb c)

theorem densityEnvelope_mono {e : DensityEnvelope} {z₀ z : ℝ}
    (hz : z₀ ≤ z) (h : e.Sound z₀) : e.Sound z := by
  have hmono (u k : ℕ) : blockCount z u k ≤ blockCount z₀ u k := by
    unfold blockCount
    apply Finset.card_le_card
    intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1,fun p hp => hz.trans (hm.2 p hp)⟩
  exact ⟨h.links,fun c hc u => (hmono _ _).trans (h.caps c hc u),
    fun u Y hY => (Nat.cast_le.mpr (hmono _ _)).trans (h.tail u Y hY)⟩

end Legendre.P2.Smooth.Wheel
