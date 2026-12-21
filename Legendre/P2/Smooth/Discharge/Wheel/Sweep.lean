import Legendre.P2.Smooth.Discharge.Wheel.LayerReceipt

namespace Legendre.P2.Smooth.Wheel

open Finset MeasureTheory

abbrev LayerScale : ℕ := 10^10

def arrayAt (A : Array ℕ) (k : ℕ) : ℕ := A[k]?.getD 0

/-- Both endpoint ceiling indices stay fixed on the closed span. The
price is the running upper bound on the remainder of the sweep. -/
structure SweepSpan where
  lo : ℚ
  hi : ℚ
  left : ℕ
  right : ℕ
  price : ℕ
  nextPrice : ℕ

structure SweepPort where
  mark : ℚ
  price : ℕ
  deriving DecidableEq

/-- Consecutive ports determine both endpoints and prices. Recover the
ceiling indices at the left endpoint before running the span checker. -/
def spansFromPorts (κ : ℚ) : SweepPort → List SweepPort → List SweepSpan
  | _, [] => []
  | p, q :: qs =>
    let i := ((1+κ)*p.mark).floor.toNat
    let j := ((1-κ)*p.mark).floor.toNat
    ⟨p.mark, q.mark, i, j, p.price, q.price⟩ :: spansFromPorts κ q qs

def SweepSpan.port (s : SweepSpan) : SweepPort := ⟨s.hi, s.nextPrice⟩

def SweepSpan.quadratic (M P : Array ℕ) (κ : ℚ) (s : SweepSpan) : QuadraticRow :=
  let i := s.left
  let j := s.right
  let L : ℚ := arrayAt M (i+1)
  let R : ℚ := arrayAt M (j+1)
  ⟨s.lo, s.hi, ((1+κ)*L-(1-κ)*R)/(2*κ),
    ((arrayAt P i : ℚ)-i*L-((arrayAt P j : ℚ)-j*R))/(2*κ), (s.price : ℚ)/LayerScale⟩

def SweepSpan.check (N : ℕ) (M P : Array ℕ) (κ : ℚ) (s : SweepSpan) : Bool :=
  decide (s.nextPrice ≤ s.price ∧ s.left < N ∧ s.right < N ∧
    (s.left : ℚ) ≤ (1+κ)*s.lo ∧ (1+κ)*s.hi ≤ ((s.left+1 : ℕ) : ℚ) ∧
    (s.right : ℚ) ≤ (1-κ)*s.lo ∧ (1-κ)*s.hi ≤ ((s.right+1 : ℕ) : ℚ)) &&
    (s.quadratic M P κ).check

def checkSweep (N : ℕ) (M P : Array ℕ) (κ : ℚ) (exit : SweepPort) :
    SweepPort → List SweepSpan → Bool
  | p, [] => decide (p = exit)
  | p, s :: ss =>
    (decide (p.mark = s.lo ∧ s.price ≤ p.price) && s.check N M P κ) &&
      checkSweep N M P κ exit s.port ss

structure SweepChunk where
  enter : SweepPort
  exit : SweepPort
  rows : List SweepSpan

def SweepChunk.check (N : ℕ) (M P : Array ℕ) (κ : ℚ) (b : SweepChunk) : Bool :=
  checkSweep N M P κ b.exit b.enter b.rows

def spliceSweep (exit : SweepPort) : SweepPort → List SweepChunk → Bool
  | p, [] => decide (p = exit)
  | p, b :: bs => decide (p = b.enter) && spliceSweep exit b.exit bs

theorem checkSweep_append {N : ℕ} {M P : Array ℕ} {κ : ℚ} {a b c : SweepPort}
    {l r : List SweepSpan} (hl : checkSweep N M P κ b a l = true)
    (hr : checkSweep N M P κ c b r = true) :
    checkSweep N M P κ c a (l ++ r) = true := by
  induction l generalizing a with
  | nil =>
      have hab : a = b := of_decide_eq_true hl
      simpa only [hab,List.nil_append] using hr
  | cons s ss ih =>
      simp only [checkSweep,Bool.and_eq_true,List.cons_append] at hl ⊢
      exact ⟨hl.1,ih hl.2⟩

private theorem appendChunks {N : ℕ} {M P : Array ℕ} {κ : ℚ} {exit enter : SweepPort}
    {cs : List SweepChunk} (hc : ∀ c ∈ cs, c.check N M P κ = true)
    (hs : spliceSweep exit enter cs = true) :
    checkSweep N M P κ exit enter (cs.flatMap SweepChunk.rows) = true := by
  induction cs generalizing enter with
  | nil => exact hs
  | cons b bs ih =>
    simp only [spliceSweep, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [List.flatMap_cons,hs.1]
    exact checkSweep_append (hc _ (List.mem_cons_self ..))
      (ih (fun c hm => hc c (List.mem_cons_of_mem _ hm)) hs.2)

private theorem spliceSuffix {N : ℕ} {M P : Array ℕ} {κ : ℚ} {exit enter : SweepPort}
    {cs : List SweepChunk} (hc : ∀ c ∈ cs, c.check N M P κ = true)
    (hs : spliceSweep exit enter cs = true) {c : SweepChunk} (hm : c ∈ cs) :
    ∃ rows, checkSweep N M P κ exit c.enter rows = true := by
  induction cs generalizing enter with
  | nil => simp at hm
  | cons b bs ih =>
    simp only [spliceSweep, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hm with rfl | hm
    · have hb : spliceSweep exit c.enter (c :: bs) = true := by
        simp [spliceSweep,hs.2]
      exact ⟨_,appendChunks hc hb⟩
    · exact ih (fun t ht => hc _ (List.mem_cons_of_mem _ ht)) hs.2 hm

noncomputable section

def layerIntegral (C : ℕ → ℕ) (κ Y : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, (C ⌈Y+κ*Y-2*(κ*Y)*θ⌉₊ : ℝ)

/-- A cap array and its prefix sums are read only up to the finite sweep's
largest width. Their interpretation beyond that width is immaterial. -/
structure SweepArrays (N : ℕ) (C : ℕ → ℕ) (M P : Array ℕ) : Prop where
  monotone : Monotone C
  caps : ∀ k ≤ N, C k = arrayAt M k
  prefixSum : ∀ k ≤ N, (arrayAt P k : ℝ) = blockPrefix C k

theorem sweepSpan_sound {N : ℕ} {C : ℕ → ℕ} {M P : Array ℕ} {κ : ℚ} {s : SweepSpan}
    (A : SweepArrays N C M P) (hκ : 0 < (κ : ℝ)) (hκ' : (κ : ℝ) ≤ 1)
    (hs : s.check N M P κ = true) {Y : ℝ} (hl : (s.lo : ℝ) ≤ Y) (hh : Y ≤ (s.hi : ℝ)) :
    layerIntegral C κ Y ≤ Y*((s.price : ℝ)/LayerScale) := by
  simp only [SweepSpan.check,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨_,hi,hj,hlo,hhi,hlo',hhi'⟩,hquad⟩ := hs
  let r : RefinedCell := ⟨s.left, s.right, s.quadratic M P κ⟩
  have hLo : (r.leftIndex : ℝ) ≤ (1+(κ : ℝ))*(r.price.lo : ℝ) := by exact_mod_cast hlo
  have hHi : (1+(κ : ℝ))*(r.price.hi : ℝ) ≤ (r.leftIndex : ℝ)+1 := by exact_mod_cast hhi
  have hLo' : (r.rightIndex : ℝ) ≤ (1-(κ : ℝ))*(r.price.lo : ℝ) := by exact_mod_cast hlo'
  have hHi' : (1-(κ : ℝ))*(r.price.hi : ℝ) ≤ (r.rightIndex : ℝ)+1 := by exact_mod_cast hhi'
  have hA : (r.price.a : ℝ) = layerCoefficientA C κ s.left s.right := by
    simp only [r,SweepSpan.quadratic,layerCoefficientA,Rat.cast_div,Rat.cast_sub,Rat.cast_add,
      Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,Nat.succ_eq_add_one,
      A.caps _ hi,A.caps _ hj]
  have hB : (r.price.b : ℝ) = layerCoefficientB C κ s.left s.right := by
    simp only [r,SweepSpan.quadratic,layerCoefficientB,Rat.cast_div,Rat.cast_sub,
      Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,A.caps _ hi,A.caps _ hj,
      A.prefixSum _ hi.le,A.prefixSum _ hj.le]
  simpa only [layerIntegral,r,SweepSpan.quadratic,Rat.cast_div,Rat.cast_natCast] using
    RefinedCell.sound (c := r) C A.monotone hκ hκ' hquad hl hh hLo hLo' hHi hHi' hA hB

/-- The bounded branch of a suffix is covered without looking up a real
width in generated data. Membership of the starting port, contiguity
and monotonicity of checked prices give the bound on the whole suffix. -/
theorem sweep_sound {N : ℕ} {C : ℕ → ℕ} {M P : Array ℕ} {κ : ℚ}
    (A : SweepArrays N C M P) (hκ : 0 < (κ : ℝ)) (hκ' : (κ : ℝ) ≤ 1)
    {cs : List SweepChunk} {enter exit : SweepPort}
    (hc : ∀ c ∈ cs, c.check N M P κ = true) (hs : spliceSweep exit enter cs = true)
    {c : SweepChunk} (hm : c ∈ cs) {Y : ℝ} (hY : 0 ≤ Y)
    (hlo : (c.enter.mark : ℝ) ≤ Y) (hhi : Y < (exit.mark : ℝ)) :
    layerIntegral C κ Y ≤ Y*((c.enter.price : ℝ)/LayerScale) := by
  obtain ⟨rows,hrows⟩ := spliceSuffix hc hs hm
  generalize hp : c.enter = p at hlo hrows ⊢
  clear hp hm hs hc c enter cs
  induction rows generalizing p with
  | nil =>
    have hp : p = exit := of_decide_eq_true hrows
    exact ((hp ▸ hlo).not_gt hhi).elim
  | cons s ss ih =>
    simp only [checkSweep,Bool.and_eq_true,decide_eq_true_eq] at hrows
    obtain ⟨⟨⟨hmark,hfee⟩,hcheck⟩,hrest⟩ := hrows
    have hLo : (s.lo : ℝ) ≤ Y := by rwa [← hmark]
    have hstep : layerIntegral C κ Y ≤ Y*((s.price : ℝ)/LayerScale) := by
      by_cases hRight : Y ≤ (s.hi : ℝ)
      · exact sweepSpan_sound A hκ hκ' hcheck hLo hRight
      · have h := ih _ (le_of_lt (lt_of_not_ge hRight)) hrest
        simp only [SweepSpan.check,Bool.and_eq_true,decide_eq_true_eq] at hcheck
        exact h.trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcheck.1.1) (Nat.cast_nonneg _)) hY)
    refine hstep.trans (mul_le_mul_of_nonneg_left ?_ hY)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hfee) (Nat.cast_nonneg _)

theorem sweep_exit_price {N : ℕ} {M P : Array ℕ} {κ : ℚ}
    {cs : List SweepChunk} {enter exit : SweepPort}
    (hc : ∀ c ∈ cs, c.check N M P κ = true) (hs : spliceSweep exit enter cs = true)
    {c : SweepChunk} (hm : c ∈ cs) : exit.price ≤ c.enter.price := by
  obtain ⟨rows,hrows⟩ := spliceSuffix hc hs hm
  generalize hp : c.enter = p at hrows ⊢
  clear hp hm hs hc c enter cs
  induction rows generalizing p with
  | nil =>
    have hp : p = exit := of_decide_eq_true hrows
    simpa only [hp] using (le_rfl : exit.price ≤ exit.price)
  | cons s ss ih =>
    simp only [checkSweep,Bool.and_eq_true,decide_eq_true_eq] at hrows
    obtain ⟨⟨⟨_,hfee⟩,hcheck⟩,hrest⟩ := hrows
    simp only [SweepSpan.check,Bool.and_eq_true,decide_eq_true_eq] at hcheck
    exact (ih _ hrest).trans (hcheck.1.1.trans hfee)

end
end Legendre.P2.Smooth.Wheel
