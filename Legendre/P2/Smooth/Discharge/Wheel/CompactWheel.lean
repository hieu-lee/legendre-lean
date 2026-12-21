import Legendre.P2.Smooth.Discharge.Wheel.ShortEnvelope
import Legendre.P2.Smooth.Discharge.Wheel.CompactSquare
import Legendre.P2.Smooth.Discharge.Wheel.SpanCheck

namespace Legendre.P2.Smooth.Wheel

open Finset PackedScan

def pickIdx (n : ℕ) : Option ℕ := if n = 0 then none else some (n-1)

private def analyticAtom (F : SpanFast) (pick : SpanPick) (a : CountAtom) : Bool :=
  pick.checkT F a.width a.width &&
    if a.lower then decide (a.bound ≤ pick.bottom a.width)
    else decide (pick.top a.width ≤ a.bound)

private theorem analyticAtom_sound {F : SpanFast} {T : SpanTable} (hF : F.Ok T) (S : T.Sound)
    {pick : SpanPick} {a : CountAtom}
    (hlarge : a.use19 = true) (h : analyticAtom F pick a = true) : a.Sound := by
  unfold analyticAtom at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hc, h⟩ := h
  have hck := SpanPick.check_of_T hF hc
  unfold CountAtom.Sound CountAtom.modulus
  rw [ite_eq_left hlarge]
  cases hl : a.lower with
  | false =>
    simp only [hl, Bool.false_eq_true, ite_false, decide_eq_true_eq] at h ⊢
    intro u
    exact ((SpanPick.sound S hck u).1).trans h
  | true =>
    simp only [hl, ite_true, decide_eq_true_eq] at h ⊢
    intro u
    exact h.trans (SpanPick.sound S hck u).2

private def checkLPTerm (F : SpanFast) (B : ℕ) (t : RawTerm) : Bool :=
  let a := rawTermAtom B t.divisor t.coefficient t.bound
  analyticAtom F ⟨pickIdx t.up, pickIdx t.down⟩ a || a.checkAuto

def RawLPRun.checkAtoms (F : SpanFast) (r : RawLPRun) : Bool :=
  r.terms.all (checkLPTerm F r.width)

/-- Fallback atoms proved by `CountAtom.checkAuto` one declaration each: a single
fallback scan holds tens of megabytes of packed words in the kernel. -/
def allAuto : List CountAtom → Prop
  | [] => True
  | a :: l => a.checkAuto = true ∧ allAuto l

theorem allAuto_mem : ∀ {pre : List CountAtom}, allAuto pre →
    ∀ {a : CountAtom}, a ∈ pre → a.checkAuto = true
  | [], _, _, h => by simp at h
  | _ :: _, ⟨hb, hl⟩, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact hb
    · exact allAuto_mem hl h

/-- `checkAtoms` with the fallback scans replaced by membership in `pre`. -/
def RawLPRun.checkAtomsWith (F : SpanFast) (r : RawLPRun) (pre : List CountAtom) : Bool :=
  r.terms.all fun t =>
    analyticAtom F ⟨pickIdx t.up, pickIdx t.down⟩ (rawTermAtom r.width t.divisor t.coefficient t.bound) ||
      pre.contains (rawTermAtom r.width t.divisor t.coefficient t.bound)

theorem RawLPRun.checkAtoms_of_with {F : SpanFast} {r : RawLPRun} {pre : List CountAtom}
    (h : r.checkAtomsWith F pre = true) (hpre : allAuto pre) : r.checkAtoms F = true := by
  simp only [RawLPRun.checkAtomsWith, RawLPRun.checkAtoms, List.all_eq_true, Bool.or_eq_true] at h ⊢
  intro t ht
  simp only [checkLPTerm, Bool.or_eq_true]
  rcases h t ht with h | h
  · exact Or.inl h
  · exact Or.inr (allAuto_mem hpre (by simpa using h))

private theorem checkLPTerm_sound {F : SpanFast} {T : SpanTable} (hF : F.Ok T) (S : T.Sound)
    {B : ℕ} {t : RawTerm} (h : checkLPTerm F B t = true) :
    (rawTermAtom B t.divisor t.coefficient t.bound).Sound := by
  simp only [checkLPTerm, Bool.or_eq_true] at h
  rcases h with h | h
  · apply analyticAtom_sound hF S _ h
    unfold rawTermAtom
    split <;> rfl
  · exact CountAtom.soundAuto h

theorem RawLPRun.compact_sound {F : SpanFast} {T : SpanTable} (hF : F.Ok T) (S : T.Sound)
    {M : MaskTable} (hM : M.ok = true) {r : RawLPRun} (h : r.check M = true)
    (ha : r.checkAtoms F = true) (u : ℕ) : blockCount 62 u r.width ≤ r.cap :=
  RawLPRun.sound hM h
    (fun t ht => checkLPTerm_sound hF S (List.all_eq_true.mp ha t ht)) (by norm_num) u

/-! ### Density cells read from recipe row tables -/

/-- Each cell is the row at the given (table, position) pick. -/
def checkCellPicks (tbl : List (List (ℕ × ℕ))) :
    List DensityCell → List (ℕ × ℕ) → Bool
  | [], [] => true
  | c :: cs, (a, j) :: ps =>
    decide ((tbl[a]?.bind fun L => L[j]?) = some (c.right, c.cap)) && checkCellPicks tbl cs ps
  | _, _ => false

theorem densityCaps_of_picks {z : ℝ} {tbl : List (List (ℕ × ℕ))}
    (hT : ∀ L ∈ tbl, RowsCaps z L) :
    ∀ (cs : List DensityCell) (ps : List (ℕ × ℕ)), checkCellPicks tbl cs ps = true →
      DensityCaps z cs := by
  intro cs
  induction cs with
  | nil => intro _ _ c hc; simp at hc
  | cons c cs ih =>
    intro ps h
    cases ps with
    | nil => simp [checkCellPicks] at h
    | cons p ps =>
      obtain ⟨a, j⟩ := p
      simp only [checkCellPicks, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨heq, hrest⟩ := h
      intro c' hc' u
      rcases List.mem_cons.mp hc' with rfl | hc'
      · cases h1 : tbl[a]? with
        | none => rw [h1] at heq; simp at heq
        | some L =>
          rw [h1, Option.bind_some] at heq
          exact hT L (List.mem_of_getElem? h1) c'.right c'.cap (List.mem_of_getElem? heq) u
      · exact ih ps hrest c' hc' u

end Legendre.P2.Smooth.Wheel
