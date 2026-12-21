import Legendre.P2.Smooth.Discharge.Wheel.Trie
import Legendre.P2.Smooth.Discharge.Wheel.SweepReadout

/-! Kernel-fast forms of the cap, sweep and pick checkers.

Each checker below reads its tables through accessor functions instead of
`arrayAt` or `List` lookups. Generated data instantiates the accessors with
`Packed.get` of tables checked once against the arrays, and the bridge
theorems return the original checker statements. -/

namespace Legendre.P2.Smooth.Wheel

deriving instance DecidableEq for Threshold

/-- `A` agrees with `f` below `n`. -/
def Agrees (A : Array ℕ) (f : ℕ → ℕ) (n : ℕ) : Prop := ∀ i < n, arrayAt A i = f i

theorem arrayAt_eq_getD (A : Array ℕ) (i : ℕ) : arrayAt A i = A.toList.getD i 0 := by
  simp [arrayAt, List.getD_eq_getElem?_getD]

theorem agrees_of_scan {A : Array ℕ} {t : Packed} {n : ℕ} (h : t.scan 0 A.toList n = true) :
    Agrees A t.get n := fun i hi => by rw [arrayAt_eq_getD, Packed.get_of_scan h hi]

/-- Checks `L[i] = f (k+i)` for every index of `L`. -/
def listScan {α : Type} [DecidableEq α] (f : ℕ → α) : ℕ → List α → Bool
  | _, [] => true
  | k, a :: L => decide (a = f k) && listScan f (k+1) L

theorem listScan_sound {α : Type} [DecidableEq α] {f : ℕ → α} :
    ∀ (L : List α) (k : ℕ), listScan f k L = true → ∀ i (hi : i < L.length), L[i] = f (k+i)
  | [], _, _, i, hi => by simp at hi
  | a :: L, k, h, i, hi => by
    simp only [listScan, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [List.getElem_cons_succ, show k+(i+1) = k+1+i by omega]
      exact listScan_sound L (k+1) h.2 i (by simpa using hi)

/-! ### Threshold rows -/

def thresholdJ : Packed := packed% (thresholdRows.map (·.j))
def thresholdRaw : Packed := packed% (thresholdRows.map (·.rawFloor))
def thresholdLayer : Packed := packed% (thresholdRows.map (·.layerFloor))
def thresholdUpper : Packed := packed% (thresholdRows.map (·.upper))

def thresholdAt (i : ℕ) : Threshold :=
  ⟨thresholdJ.get i, thresholdRaw.get i, thresholdLayer.get i, thresholdUpper.get i⟩

def thresholdRowAt (i : ℕ) : Option Threshold :=
  if i < lastBin then some (thresholdAt i) else none

set_option maxRecDepth 65536 in
theorem thresholdRows_scan : listScan thresholdAt 0 thresholdRows = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem thresholdRows_length : thresholdRows.length = lastBin := by
  decide +kernel

theorem thresholdRowAt_eq : ∀ i < lastBin, thresholdRows[i]? = thresholdRowAt i := by
  intro i hi
  have hl : i < thresholdRows.length := thresholdRows_length ▸ hi
  rw [List.getElem?_eq_getElem hl, listScan_sound _ 0 thresholdRows_scan i hl, Nat.zero_add]
  simp [thresholdRowAt, hi]

/-! ### Caps -/

def CapSource.quoteF (w : ℕ → ℕ) (s : CapSource) : ℕ :=
  if s.bin = 0 then s.width else s.width*w s.bin/LayerScale

def CapSource.validF (rows : ℕ → Option Threshold) (s : CapSource) : Bool :=
  if s.bin = 0 then true else
    match rows (s.bin-1) with
    | none => false
    | some r => decide (r.j = s.bin ∧ s.bin ≤ lastBin ∧ r.upper ≤ s.width)

def CapSource.checkF (N : ℕ) (w : ℕ → ℕ) (rows : ℕ → Option Threshold) (m p : ℕ → ℕ)
    (k : ℕ) (s : CapSource) : Bool :=
  (decide (k ≤ N ∧ s.bin ≤ lastBin) && s.validF rows) &&
    decide (s.quoteF w+(k-s.width) ≤ m k ∧ m (k-1) ≤ m k ∧ p k = p (k-1)+m k)

def checkCapChunkF (N : ℕ) (w : ℕ → ℕ) (rows : ℕ → Option Threshold) (m p : ℕ → ℕ) :
    ℕ → List CapSource → Bool
  | _, [] => true
  | k, s :: ss => s.checkF N w rows m p k && checkCapChunkF N w rows m p (k+1) ss

section Bridges

variable {N : ℕ} {W M P L : Array ℕ} {w m p l : ℕ → ℕ} {rows : ℕ → Option Threshold}

theorem CapSource.check_of_F (hw : Agrees W w (lastBin+1))
    (hr : ∀ i < lastBin, thresholdRows[i]? = rows i)
    (hm : Agrees M m (N+1)) (hp : Agrees P p (N+1)) {k : ℕ} {s : CapSource}
    (h : s.checkF N w rows m p k = true) : s.check W M P k = true := by
  simp only [CapSource.checkF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, hb⟩, hv⟩, h1, h2, h3⟩ := h
  have hq : s.quote W = s.quoteF w := by
    simp only [CapSource.quote, CapSource.quoteF, hw _ (Nat.lt_succ_of_le hb)]
  have hval : s.valid = s.validF rows := by
    by_cases h0 : s.bin = 0
    · simp [CapSource.valid, CapSource.validF, h0]
    · have he := hr _ (by omega : s.bin-1 < lastBin)
      simp only [CapSource.valid, CapSource.validF, h0, ↓reduceIte, he]
      cases rows (s.bin - 1) <;> rfl
  simp only [CapSource.check, Bool.and_eq_true, decide_eq_true_eq, hq, hval,
    hm k (by omega), hm (k-1) (by omega), hp k (by omega), hp (k-1) (by omega)]
  exact ⟨hv, h1, h2, h3⟩

theorem checkCapChunk_of_F (hw : Agrees W w (lastBin+1))
    (hr : ∀ i < lastBin, thresholdRows[i]? = rows i)
    (hm : Agrees M m (N+1)) (hp : Agrees P p (N+1)) (ss : List CapSource) :
    ∀ k, checkCapChunkF N w rows m p k ss = true → checkCapChunk W M P k ss = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s ss ih =>
    intro k h
    simp only [checkCapChunkF, checkCapChunk, Bool.and_eq_true] at h ⊢
    exact ⟨CapSource.check_of_F hw hr hm hp h.1, ih _ h.2⟩

/-! ### Sweep -/

def SweepSpan.quadraticF (m p : ℕ → ℕ) (κ : ℚ) (s : SweepSpan) : QuadraticRow :=
  let i := s.left
  let j := s.right
  let L : ℚ := m (i+1)
  let R : ℚ := m (j+1)
  ⟨s.lo, s.hi, ((1+κ)*L-(1-κ)*R)/(2*κ),
    ((p i : ℚ)-i*L-((p j : ℚ)-j*R))/(2*κ), (s.price : ℚ)/LayerScale⟩

def SweepSpan.checkF (N : ℕ) (m p : ℕ → ℕ) (κ : ℚ) (s : SweepSpan) : Bool :=
  decide (s.nextPrice ≤ s.price ∧ s.left < N ∧ s.right < N ∧
    (s.left : ℚ) ≤ (1+κ)*s.lo ∧ (1+κ)*s.hi ≤ ((s.left+1 : ℕ) : ℚ) ∧
    (s.right : ℚ) ≤ (1-κ)*s.lo ∧ (1-κ)*s.hi ≤ ((s.right+1 : ℕ) : ℚ)) &&
    (s.quadraticF m p κ).check

def checkSweepF (N : ℕ) (m p : ℕ → ℕ) (κ : ℚ) (exit : SweepPort) :
    SweepPort → List SweepSpan → Bool
  | q, [] => decide (q = exit)
  | q, s :: ss =>
    (decide (q.mark = s.lo ∧ s.price ≤ q.price) && s.checkF N m p κ) &&
      checkSweepF N m p κ exit s.port ss

def SweepChunk.checkF (N : ℕ) (m p : ℕ → ℕ) (κ : ℚ) (b : SweepChunk) : Bool :=
  checkSweepF N m p κ b.exit b.enter b.rows

theorem SweepSpan.check_of_F {κ : ℚ} {s : SweepSpan} (hm : Agrees M m (N+1))
    (hp : Agrees P p (N+1)) (h : s.checkF N m p κ = true) : s.check N M P κ = true := by
  change (decide _ && (s.quadraticF (arrayAt M) (arrayAt P) κ).check) = true
  simp only [SweepSpan.checkF, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨hd, hq⟩ := h
  refine ⟨hd, ?_⟩
  have hi : s.left < N := hd.2.1
  have hj : s.right < N := hd.2.2.1
  clear hd
  simpa only [SweepSpan.quadraticF, hm (s.left+1) (by omega), hm (s.right+1) (by omega),
    hp s.left (by omega), hp s.right (by omega)] using hq

theorem checkSweep_of_F {κ : ℚ} {exit : SweepPort} (hm : Agrees M m (N+1))
    (hp : Agrees P p (N+1)) (rows : List SweepSpan) :
    ∀ q, checkSweepF N m p κ exit q rows = true → checkSweep N M P κ exit q rows = true := by
  induction rows with
  | nil => intro q h; exact h
  | cons s ss ih =>
    intro q h
    simp only [checkSweepF, checkSweep, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, SweepSpan.check_of_F hm hp h.1.2⟩, ih _ h.2⟩

theorem sweepAll_of_F {κ : ℚ} (hm : Agrees M m (N+1)) (hp : Agrees P p (N+1))
    {cs : List SweepChunk} (h : cs.all (SweepChunk.checkF N m p κ) = true) :
    cs.all (SweepChunk.check N M P κ) = true := by
  simp only [List.all_eq_true] at h ⊢
  exact fun b hb => checkSweep_of_F hm hp b.rows b.enter (h b hb)

/-! ### Picks -/

def checkPickV (wj lj : ℕ) (row : Option Threshold) (cs : List SweepChunk) (j : ℕ) :
    Option ℕ → Bool
  | none => decide (wj ≤ lj)
  | some k =>
    match row, cs[k]? with
    | some r, some c => decide (r.j = j ∧ c.enter.mark ≤ (r.layerFloor : ℚ)/10^12 ∧
        c.enter.price ≤ lj)
    | _, _ => false

def checkPickChunkF (w l : ℕ → ℕ) (rows : ℕ → Option Threshold) (cs : List SweepChunk) :
    ℕ → List (Option ℕ) → Bool
  | _, [] => true
  | j, q :: qs => (decide (j ≤ lastBin) && checkPickV (w j) (l j) (rows (j-1)) cs j q) &&
      checkPickChunkF w l rows cs (j+1) qs

theorem checkPick_eq (cs : List SweepChunk) (j : ℕ) (q : Option ℕ) :
    checkPick W L cs j q = checkPickV (arrayAt W j) (arrayAt L j) thresholdRows[j-1]? cs j q := by
  cases q <;> rfl

theorem checkPickChunk_of_F (hw : Agrees W w (lastBin+1)) (hl : Agrees L l (lastBin+1))
    (hr : ∀ i < lastBin, thresholdRows[i]? = rows i) (cs : List SweepChunk)
    (qs : List (Option ℕ)) :
    ∀ j, checkPickChunkF w l rows cs j qs = true → checkPickChunk W L cs j qs = true := by
  induction qs with
  | nil => intro _ _; rfl
  | cons q qs ih =>
    intro j h
    simp only [checkPickChunkF, checkPickChunk, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨hj, hq⟩, hrest⟩ := h
    refine ⟨?_, ih _ hrest⟩
    have h1344 : lastBin = 1344 := rfl
    rw [checkPick_eq, hw j (by omega), hl j (by omega), hr (j-1) (by omega)]
    exact hq

end Bridges

end Legendre.P2.Smooth.Wheel
