import Legendre.P2.Smooth.Discharge.Wheel.SquareCounts
import Legendre.P2.Smooth.Discharge.Wheel.SquareMajor
import Mathlib.Algebra.BigOperators.Intervals

namespace Legendre.P2.Smooth.Wheel

open Finset

structure CoeffPrefix where
  key : ℕ
  positive : ℤ
  negative : ℤ
  deriving Inhabited

/-- Balanced tree addressed by position; a read costs the depth. -/
inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : ℕ → BTree α → BTree α → BTree α

def BTree.get {α : Type} : BTree α → ℕ → α
  | .leaf a, _ => a
  | .node h l r, k => if k < h then l.get k else r.get (k-h)

/-- A tree of depth `d` holding the list (padded by the default). Nothing
about it is trusted: the checks below read every entry they use. -/
def BTree.ofList {α : Type} [Inhabited α] : ℕ → List α → BTree α
  | 0, l => .leaf (l.headD default)
  | d+1, l => .node (2^d) (BTree.ofList d (l.take (2^d))) (BTree.ofList d (l.drop (2^d)))

abbrev CoeffTable := BTree CoeffPrefix

def coeffAt (A : CoeffTable) (i : ℕ) : CoeffPrefix := A.get i

def groupAt (gs : List MergeGroup) (i : ℕ) : MergeGroup :=
  gs[i]?.getD ⟨0,0,[]⟩

def checkCoeff (A : CoeffTable) (i : ℕ) (g : MergeGroup) : Bool :=
  let a := coeffAt A i
  let b := coeffAt A (i+1)
  decide (0 < a.key ∧ a.key = g.key ∧ a.key ≤ b.key ∧
    b.positive = a.positive+max g.coefficient 0 ∧
    b.negative = a.negative+min g.coefficient 0)

def checkCoeffChunk (A : CoeffTable) : ℕ → List MergeGroup → Bool
  | _, [] => true
  | i, g :: gs => checkCoeff A i g && checkCoeffChunk A (i+1) gs

theorem checkCoeffChunk_append {A : CoeffTable} {i : ℕ} {as bs : List MergeGroup}
    (ha : checkCoeffChunk A i as = true) (hb : checkCoeffChunk A (i+as.length) bs = true) :
    checkCoeffChunk A i (as ++ bs) = true := by
  induction as generalizing i with
  | nil => simpa only [List.nil_append,List.length_nil,Nat.add_zero] using hb
  | cons g gs ih =>
      simp only [checkCoeffChunk,List.cons_append,Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1,ih ha.2 (by simpa only [List.length_cons,Nat.add_succ,Nat.succ_add] using hb)⟩

private theorem coeffChunk_index {A : CoeffTable} {gs : List MergeGroup} {i j : ℕ}
    (h : checkCoeffChunk A i gs = true) (hj : j < gs.length) :
    checkCoeff A (i+j) (groupAt gs j) = true := by
  induction gs generalizing i j with
  | nil => simp at hj
  | cons g gs ih =>
    simp only [checkCoeffChunk,Bool.and_eq_true] at h
    cases j with
    | zero => simpa only [Nat.add_zero,groupAt,List.getElem?_cons_zero,Option.getD_some] using h.1
    | succ j =>
      simpa only [groupAt,Nat.add_succ,Nat.succ_add,List.getElem?_cons_succ] using
        ih h.2 (Nat.lt_of_succ_lt_succ hj)

theorem coeffAt_key {A : CoeffTable} {gs : List MergeGroup} (h : checkCoeffChunk A 0 gs = true)
    {i : ℕ} (hi : i < gs.length) :
    0 < (coeffAt A i).key ∧ (coeffAt A i).key = (groupAt gs i).key := by
  have hi' := coeffChunk_index h hi
  simp only [Nat.zero_add,checkCoeff,decide_eq_true_eq] at hi'
  exact ⟨hi'.1,hi'.2.1⟩

theorem coeffAt_mono {A : CoeffTable} {gs : List MergeGroup} (h : checkCoeffChunk A 0 gs = true)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ gs.length) : (coeffAt A i).key ≤ (coeffAt A j).key := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero hij]
  | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · rfl
      · have hstep := coeffChunk_index h (Nat.lt_of_succ_le hj)
        simp only [Nat.zero_add,checkCoeff,decide_eq_true_eq] at hstep
        exact (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hj)).trans hstep.2.2.1

theorem coeffAt_difference {A : CoeffTable} {gs : List MergeGroup} (h : checkCoeffChunk A 0 gs = true)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ gs.length) :
    (∑ k ∈ Ico i j, max (groupAt gs k).coefficient 0) =
        (coeffAt A j).positive-(coeffAt A i).positive ∧
    (∑ k ∈ Ico i j, min (groupAt gs k).coefficient 0) =
        (coeffAt A j).negative-(coeffAt A i).negative := by
  have he (k : ℕ) (hk : k ∈ Ico i j) :
      (coeffAt A (k+1)).positive = (coeffAt A k).positive+max (groupAt gs k).coefficient 0 ∧
      (coeffAt A (k+1)).negative = (coeffAt A k).negative+min (groupAt gs k).coefficient 0 := by
    have h' := coeffChunk_index h ((Finset.mem_Ico.mp hk).2.trans_le hj)
    simp only [Nat.zero_add,checkCoeff,decide_eq_true_eq] at h'
    exact h'.2.2.2
  constructor
  · rw [sum_congr rfl (fun k hk => (eq_sub_iff_add_eq.mpr (by linarith only [(he k hk).1]) :
      max (groupAt gs k).coefficient 0 = (coeffAt A (k+1)).positive-(coeffAt A k).positive))]
    exact sum_Ico_sub (fun k => (coeffAt A k).positive) hij
  · rw [sum_congr rfl (fun k hk => (eq_sub_iff_add_eq.mpr (by linarith only [(he k hk).2]) :
      min (groupAt gs k).coefficient 0 = (coeffAt A (k+1)).negative-(coeffAt A k).negative))]
    exact sum_Ico_sub (fun k => (coeffAt A k).negative) hij

theorem groupAt_in {gs : List MergeGroup} {i : ℕ} (hi : i < gs.length) :
    groupAt gs i ∈ gs := by
  rw [groupAt,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem _

theorem sum_groupAt (gs : List MergeGroup) (f : MergeGroup → ℤ) :
    (∑ i ∈ range gs.length, f (groupAt gs i)) = (gs.map f).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [groupAt,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,List.map_cons,List.sum_cons]
    rw [← ih]
    simp only [groupAt,add_comm]

end Legendre.P2.Smooth.Wheel
