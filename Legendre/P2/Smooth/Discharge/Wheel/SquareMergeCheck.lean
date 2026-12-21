import Legendre.P2.Smooth.Discharge.Wheel.RawLP

namespace Legendre.P2.Smooth.Wheel

open Finset

abbrev SquareWeight := ℕ × ℤ

def weightAt (W : Array SquareWeight) (i : ℕ) : SquareWeight := W[i]?.getD (0,0)

def squareKey (W : Array SquareWeight) (p : ℕ × ℕ) : ℕ :=
  (weightAt W p.1).1.lcm (weightAt W p.2).1

def squareProduct (W : Array SquareWeight) (p : ℕ × ℕ) : ℤ :=
  (weightAt W p.1).2*(weightAt W p.2).2

def squarePairs (W : Array SquareWeight) : Finset (ℕ × ℕ) :=
  range W.size ×ˢ range W.size

structure MergeGroup where
  key : ℕ
  coefficient : ℤ
  pairs : List (ℕ × ℕ)
  deriving DecidableEq

def pairIndex (W : Array SquareWeight) (p : ℕ × ℕ) : ℕ := p.1*W.size+p.2

private def decreasingFrom {α : Type*} (score : α → ℕ) : α → List α → Bool
  | _, [] => true
  | a, b :: bs => decide (score b < score a) && decreasingFrom score b bs

private def decreasing {α : Type*} (score : α → ℕ) : List α → Bool
  | [] => true
  | a :: as => decreasingFrom score a as

private theorem decreasingFrom_lt {α : Type*} (score : α → ℕ) {a x : α} {xs : List α}
    (h : decreasingFrom score a xs = true) (hx : x ∈ xs) : score x < score a := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons b bs ih =>
    simp only [decreasingFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact (ih h.2 hx).trans h.1

private theorem decreasing_nodup {α : Type*} (score : α → ℕ) {xs : List α}
    (h : decreasing score xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    refine List.nodup_cons.mpr ⟨fun ha => (lt_irrefl _) (decreasingFrom_lt score h ha), ?_⟩
    cases xs with
    | nil => exact List.nodup_nil
    | cons b bs =>
      simp only [decreasing, decreasingFrom, Bool.and_eq_true] at h
      exact ih h.2

def MergeGroup.check (W : Array SquareWeight) (g : MergeGroup) : Bool :=
  decreasing (pairIndex W) g.pairs &&
  decide (g.pairs ≠ [] ∧
    (∀ p ∈ g.pairs, (p.1 < W.size ∧ p.2 < W.size) ∧ squareKey W p = g.key) ∧
    (g.pairs.map (squareProduct W)).sum = g.coefficient)

theorem MergeGroup.readout {W : Array SquareWeight} {g : MergeGroup}
    (h : g.check W = true) : g.pairs.Nodup ∧ g.pairs ≠ [] ∧
      (∀ p ∈ g.pairs, p ∈ squarePairs W ∧ squareKey W p = g.key) ∧
      (g.pairs.map (squareProduct W)).sum = g.coefficient := by
  simp only [MergeGroup.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨decreasing_nodup (pairIndex W) h.1,
    by simpa only [squarePairs, mem_product, mem_range] using h.2⟩

structure MergePort where
  key : ℕ
  count : ℕ
  deriving DecidableEq

def MergePort.step (p : MergePort) (g : MergeGroup) : MergePort :=
  ⟨g.key,p.count+g.pairs.length⟩

/-- Equal lattice periods are grouped once. The port tracks strict key
order and the total number of covered ordered pairs. -/
def checkMerge (W : Array SquareWeight) (exit : MergePort) : MergePort → List MergeGroup → Bool
  | p, [] => decide (p = exit)
  | p, g :: gs =>
    decide (p.key < g.key) && g.check W && checkMerge W exit (p.step g) gs

theorem checkMerge_append {W : Array SquareWeight} {a b c : MergePort} {as bs : List MergeGroup}
    (ha : checkMerge W b a as = true) (hb : checkMerge W c b bs = true) :
    checkMerge W c a (as ++ bs) = true := by
  induction as generalizing a with
  | nil =>
      have he : a = b := of_decide_eq_true ha
      simpa only [he,List.nil_append] using hb
  | cons g gs ih =>
      simp only [checkMerge,List.cons_append,Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1,ih ha.2⟩

private structure CheckedMerge (W : Array SquareWeight) (gs : List MergeGroup)
    (enter exit : MergePort) : Prop where
  groups : ∀ g ∈ gs, g.check W = true
  after : ∀ g ∈ gs, enter.key < g.key
  nodup : gs.Nodup
  injective : Set.InjOn MergeGroup.key (↑gs.toFinset : Set MergeGroup)
  count : exit.count = enter.count + (gs.map fun g => g.pairs.length).sum

private theorem checkMerge_soundAux {W : Array SquareWeight} {enter exit : MergePort} {gs : List MergeGroup}
    (h : checkMerge W exit enter gs = true) : CheckedMerge W gs enter exit := by
  induction gs generalizing enter with
  | nil =>
    have he : enter = exit := of_decide_eq_true h
    subst exit
    exact ⟨by simp,by simp,List.nodup_nil,by simp [Set.InjOn],by simp⟩
  | cons g gs ih =>
    simp only [checkMerge,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hkey,hcheck⟩,htail⟩ := h
    have H := ih htail
    have hf (t : MergeGroup) (h : t ∈ gs) : g.key < t.key := H.after t h
    have hn : g ∉ gs := fun hm => (lt_irrefl _) (hf g hm)
    refine ⟨?_,?_,List.nodup_cons.mpr ⟨hn,H.nodup⟩,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hcheck
      · exact H.groups t ht
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hkey
      · exact hkey.trans (hf t ht)
    · intro a ha b hb he
      rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with rfl | ha'
      · rcases List.mem_cons.mp (List.mem_toFinset.mp hb) with rfl | hb'
        · rfl
        · exact ((hf _ hb').ne he).elim
      · rcases List.mem_cons.mp (List.mem_toFinset.mp hb) with rfl | hb'
        · exact ((hf _ ha').ne he.symm).elim
        · exact H.injective (List.mem_toFinset.mpr ha') (List.mem_toFinset.mpr hb') he
    · rw [H.count]
      simp only [MergePort.step,List.map_cons,List.sum_cons,Nat.add_assoc]

/-- A checked merge is a partition of the ordered pairs of weights.
Strict lattice keys ensure that the groups have disjoint pair sets.
The count check then gives coverage of the entire square. -/
structure SquareMerge (W : Array SquareWeight) (gs : List MergeGroup) : Prop where
  groupData : ∀ g ∈ gs, g.check W = true
  nodup : gs.Nodup
  keyInjective : Set.InjOn MergeGroup.key (↑gs.toFinset : Set MergeGroup)
  coverage : gs.toFinset.biUnion (fun g => g.pairs.toFinset) = squarePairs W

theorem checkMerge_sound {W : Array SquareWeight} {gs : List MergeGroup} {exit : MergePort}
    (h : checkMerge W exit ⟨0,0⟩ gs = true) (hcount : exit.count = W.size^2) :
    SquareMerge W gs := by
  have H := checkMerge_soundAux h
  classical
  let S := gs.toFinset
  have hPairs (g : MergeGroup) (hg : g ∈ S) :
      g.pairs.Nodup ∧ g.pairs ≠ [] ∧
        (∀ p ∈ g.pairs, p ∈ squarePairs W ∧ squareKey W p = g.key) ∧
        (g.pairs.map (squareProduct W)).sum = g.coefficient :=
    MergeGroup.readout (H.groups g (List.mem_toFinset.mp hg))
  have hsub : S.biUnion (fun g => g.pairs.toFinset) ⊆ squarePairs W := by
    intro p hp
    obtain ⟨g,hg,hp⟩ := mem_biUnion.mp hp
    exact ((hPairs g hg).2.2.1 p (List.mem_toFinset.mp hp)).1
  have hd : (↑S : Set MergeGroup).PairwiseDisjoint (fun g => g.pairs.toFinset) := by
    intro a ha b hb hn
    apply disjoint_left.mpr
    intro p ha' hb'
    have hl := ((hPairs _ ha).2.2.1 _ (List.mem_toFinset.mp ha')).2
    have hr := ((hPairs _ hb).2.2.1 _ (List.mem_toFinset.mp hb')).2
    exact hn (H.injective ha hb (hl.symm.trans hr))
  refine ⟨H.groups,H.nodup,H.injective,eq_of_subset_of_card_le hsub ?_⟩
  rw [card_biUnion hd]
  have he : (∑ g ∈ S, g.pairs.toFinset.card) = (gs.map fun g => g.pairs.length).sum := by
    rw [← List.sum_toFinset _ H.nodup]
    apply sum_congr rfl
    intro g hg
    exact List.toFinset_card_of_nodup (hPairs g hg).1
  rw [he,show (gs.map fun g => g.pairs.length).sum = exit.count by simpa using H.count.symm,
    hcount,squarePairs,card_product,card_range,pow_two]

/-- Read the exact signed square by its merged lattice-period coefficients. -/
theorem SquareMerge.eval {W : Array SquareWeight} {gs : List MergeGroup}
    (h : SquareMerge W gs) (m : ℕ) :
    (∑ g ∈ gs.toFinset, if g.key ∣ m then g.coefficient else 0) =
      ∑ p ∈ squarePairs W, if squareKey W p ∣ m then squareProduct W p else 0 := by
  classical
  have hGroups (g : MergeGroup) (hg : g ∈ gs.toFinset) :
      g.pairs.Nodup ∧ g.pairs ≠ [] ∧
        (∀ p ∈ g.pairs, p ∈ squarePairs W ∧ squareKey W p = g.key) ∧
        (g.pairs.map (squareProduct W)).sum = g.coefficient :=
    MergeGroup.readout (h.groupData g (List.mem_toFinset.mp hg))
  have hd : (↑gs.toFinset : Set MergeGroup).PairwiseDisjoint (fun g => g.pairs.toFinset) := by
    intro a ha b hb hn
    apply disjoint_left.mpr
    intro p ha' hb'
    have hl := ((hGroups _ ha).2.2.1 _ (List.mem_toFinset.mp ha')).2
    have hr := ((hGroups _ hb).2.2.1 _ (List.mem_toFinset.mp hb')).2
    exact hn (h.keyInjective ha hb (hl.symm.trans hr))
  rw [← h.coverage, sum_biUnion hd]
  apply sum_congr rfl
  intro g hg
  have hKey (p : ℕ × ℕ) (hp : p ∈ g.pairs.toFinset) : squareKey W p = g.key :=
    ((hGroups _ hg).2.2.1 p (List.mem_toFinset.mp hp)).2
  by_cases hm : g.key ∣ m
  · rw [ite_eq_left hm,← (hGroups g hg).2.2.2,← List.sum_toFinset _ (hGroups g hg).1]
    exact sum_congr rfl fun p hp => by rw [hKey p hp,ite_eq_left hm]
  · rw [ite_eq_right hm]
    symm
    exact sum_eq_zero fun p hp => by rw [hKey p hp,ite_eq_right hm]

/-! ### Accessor forms

The same checks reading the weights through an accessor `wa` (a tree read)
instead of `weightAt` (an array walk). The bridge theorems return the
original statements. -/

def squareKeyF (wa : ℕ → SquareWeight) (p : ℕ × ℕ) : ℕ := (wa p.1).1.lcm (wa p.2).1

def squareProductF (wa : ℕ → SquareWeight) (p : ℕ × ℕ) : ℤ := (wa p.1).2*(wa p.2).2

def MergeGroup.checkF (wa : ℕ → SquareWeight) (n : ℕ) (g : MergeGroup) : Bool :=
  decreasing (fun p : ℕ × ℕ => p.1*n+p.2) g.pairs &&
  decide (g.pairs ≠ [] ∧
    (∀ p ∈ g.pairs, (p.1 < n ∧ p.2 < n) ∧ squareKeyF wa p = g.key) ∧
    (g.pairs.map (squareProductF wa)).sum = g.coefficient)

theorem MergeGroup.check_of_F {W : Array SquareWeight} {wa : ℕ → SquareWeight} {n : ℕ}
    (hn : W.size = n) (hw : ∀ i < n, weightAt W i = wa i) {g : MergeGroup}
    (h : g.checkF wa n = true) : g.check W = true := by
  simp only [MergeGroup.checkF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hne, hp, hs⟩ := h
  have hk (p : ℕ × ℕ) (h1 : p.1 < n) (h2 : p.2 < n) : squareKey W p = squareKeyF wa p := by
    simp only [squareKey, squareKeyF, hw _ h1, hw _ h2]
  have hq (p : ℕ × ℕ) (h1 : p.1 < n) (h2 : p.2 < n) :
      squareProduct W p = squareProductF wa p := by
    simp only [squareProduct, squareProductF, hw _ h1, hw _ h2]
  simp only [MergeGroup.check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, hne, fun p hpm => ?_, ?_⟩
  · have hi : pairIndex W = fun p : ℕ × ℕ => p.1*n+p.2 := by
      funext p
      simp only [pairIndex, hn]
    rw [hi]
    exact hd
  · obtain ⟨hb, hkey⟩ := hp p hpm
    exact ⟨⟨by rw [hn]; exact hb.1, by rw [hn]; exact hb.2⟩, (hk p hb.1 hb.2).trans hkey⟩
  · have hm : g.pairs.map (squareProduct W) = g.pairs.map (squareProductF wa) :=
      List.map_congr_left fun p hpm => hq p (hp p hpm).1.1 (hp p hpm).1.2
    rw [hm]
    exact hs

def checkMergeF (wa : ℕ → SquareWeight) (n : ℕ) (exit : MergePort) :
    MergePort → List MergeGroup → Bool
  | p, [] => decide (p = exit)
  | p, g :: gs =>
    decide (p.key < g.key) && g.checkF wa n && checkMergeF wa n exit (p.step g) gs

theorem checkMerge_of_F {W : Array SquareWeight} {wa : ℕ → SquareWeight} {n : ℕ}
    (hn : W.size = n) (hw : ∀ i < n, weightAt W i = wa i) {exit : MergePort}
    (gs : List MergeGroup) :
    ∀ p, checkMergeF wa n exit p gs = true → checkMerge W exit p gs = true := by
  induction gs with
  | nil => intro p h; exact h
  | cons g gs ih =>
    intro p h
    simp only [checkMergeF, checkMerge, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, MergeGroup.check_of_F hn hw h.1.2⟩, ih _ h.2⟩

/-- Checks that the accessor `wa` reads the weight array. -/
def checkWeightRead (W : Array SquareWeight) (wa : ℕ → SquareWeight) : Bool :=
  (List.range W.size).all fun i => decide (weightAt W i = wa i)

theorem checkWeightRead_sound {W : Array SquareWeight} {wa : ℕ → SquareWeight}
    (h : checkWeightRead W wa = true) : ∀ i < W.size, weightAt W i = wa i := by
  intro i hi
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  exact of_decide_eq_true this

end Legendre.P2.Smooth.Wheel
