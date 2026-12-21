import Legendre.P2.Smooth.Discharge.Wheel.RawSquare

namespace Legendre.P2.Smooth.Wheel

open Finset
open PackedScan

private def orderedPairs (W : Array SquareWeight) : List (ℕ × (ℕ × ℕ)) :=
  (List.range W.size).flatMap (fun i =>
    (List.range W.size).map (fun j => (squareKey W (i,j),(i,j))))

private def pushGroup (W : Array SquareWeight)
    (gs : List MergeGroup) (input : ℕ × (ℕ × ℕ)) : List MergeGroup :=
  let (key,pair) := input
  let w := squareProduct W pair
  match gs with
  | [] => [⟨key,w,[pair]⟩]
  | g :: rest =>
    if g.key = key then ⟨key,g.coefficient+w,pair::g.pairs⟩ :: rest
    else ⟨key,w,[pair]⟩ :: g :: rest

/-- Derive the lattice groups from the weight vector. The checker still
verifies order, disjointness, pairing and coverage with the common merge rule. -/
def computedGroups (W : Array SquareWeight) : List MergeGroup :=
  let cmp (a b : ℕ × (ℕ × ℕ)) :=
    decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ pairIndex W a.2 ≤ pairIndex W b.2))
  (((orderedPairs W).mergeSort cmp).foldl (pushGroup W) []).reverse

def checkComputedGroups (W : Array SquareWeight) : Bool :=
  let gs := computedGroups W
  let last := (gs.getLast?.map MergeGroup.key).getD 0
  checkMerge W ⟨last,W.size^2⟩ ⟨0,0⟩ gs

theorem computedGroups_sound {W : Array SquareWeight} (h : checkComputedGroups W = true) :
    SquareMerge W (computedGroups W) :=
  checkMerge_sound h rfl

private def firstIndex (skip : ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if skip mid then firstIndex skip fuel (mid+1) hi
      else firstIndex skip fuel lo mid
    else lo

def chooseSpans (T : SpanTable) (pos neg : ℕ) : SpanPick :=
  let up := firstIndex (fun i => decide (arrayAt T.maxWidths i < pos)) 16 0 T.maxWidths.size
  let down := firstIndex (fun i => decide (arrayAt T.minWidths i ≤ neg)) 16 0 T.minWidths.size
  let p : SpanPick := ⟨if up < T.maxWidths.size then some up else none,
    if 0 < down then some (down-1) else none⟩
  if p.check T pos neg then p else ⟨none,none⟩

private theorem check_ite_self {T : SpanTable} {pos neg : ℕ} (p : SpanPick) :
    (if p.check T pos neg = true then p else ⟨none,none⟩).check T pos neg = true := by
  split
  · assumption
  · rfl

theorem chooseSpans_checked (T : SpanTable) (pos neg : ℕ) :
    (chooseSpans T pos neg).check T pos neg = true :=
  check_ite_self _

private def coeffTick (acc : List CoeffPrefix × CoeffPrefix) (g : MergeGroup) :
    List CoeffPrefix × CoeffPrefix :=
  let c := acc.2
  (⟨g.key,c.positive,c.negative⟩ :: acc.1,
    ⟨g.key,c.positive+max g.coefficient 0,c.negative+min g.coefficient 0⟩)

/-- Generate the two coefficient prefixes from the merged groups. The
prefixes are consed in reverse, so building them is linear. -/
def computedCoeffs (gs : List MergeGroup) : CoeffTable :=
  let p := gs.foldl coeffTick ([],⟨0,0,0⟩)
  let a := (p.2 :: p.1).reverse
  BTree.ofList (a.length.log2+1) a

private def upperWidth (A : CoeffTable) (B i : ℕ) : ℕ :=
  quotientCeil B (coeffAt A i).key

private def lowerWidth (A : CoeffTable) (B i : ℕ) : ℕ :=
  B/(coeffAt A i).key

/-- The span pick of `chooseSpans`, read through the tries. -/
def chooseSpansT (F : SpanFast) (pos neg : ℕ) : SpanPick :=
  let up := firstIndex (fun i => decide (F.upper.get i < pos)) 16 0 F.nUpper
  let down := firstIndex (fun i => decide (F.lower.get i ≤ neg)) 16 0 F.nLower
  let p : SpanPick := ⟨if up < F.nUpper then some up else none,
    if 0 < down then some (down-1) else none⟩
  if p.checkT F pos neg then p else ⟨none,none⟩

private theorem checkT_ite_self {F : SpanFast} {pos neg : ℕ} (p : SpanPick) :
    (if p.checkT F pos neg = true then p else ⟨none,none⟩).checkT F pos neg = true := by
  split
  · assumption
  · rfl

theorem chooseSpansT_checked (F : SpanFast) (pos neg : ℕ) :
    (chooseSpansT F pos neg).checkT F pos neg = true :=
  checkT_ite_self _

private def toll (F : SpanFast) (A : CoeffTable) (B i : ℕ) : ℕ × ℕ :=
  let p := upperWidth A B i
  let n := lowerWidth A B i
  let s := chooseSpansT F p n
  (s.top p,s.bottom n)

/-- Find maximal runs of equal directed tolls by binary search. The
existing bucket check independently reads the endpoint widths and verifies
that the runs cover the whole coefficient table. -/
private def makeBuckets (F : SpanFast) (A : CoeffTable) (B N : ℕ) :
    ℕ → ℕ → List SquareBucket
  | 0, _ => []
  | fuel+1, start =>
    if start < N then
      let first := toll F A B start
      let stop := firstIndex (fun i => decide (toll F A B i = first)) (N.log2+1) (start+1) N
      let pos := upperWidth A B start
      let neg := lowerWidth A B (stop-1)
      ⟨stop,pos,neg,chooseSpansT F pos neg⟩ :: makeBuckets F A B N fuel stop
    else []

private def bucketPrice (A : CoeffTable) : ℕ → List SquareBucket → ℤ
  | _, [] => 0
  | start, b :: bs => b.price A start + bucketPrice A b.stop bs

private def checkRow (F : SpanFast) (A : CoeffTable) (N B K : ℕ) : Bool :=
  let bs := makeBuckets F A B N N 0
  let price := bucketPrice A 0 bs
  decide (0 < B ∧ price < (4096^2 : ℤ)*(K+1)) &&
    checkBuckets F A B N ⟨N,price⟩ ⟨0,0⟩ bs

private def checkSquareAux (F : SpanFast) (W : Array SquareWeight) (gs : List MergeGroup)
    (A : CoeffTable) (rows : List (ℕ × ℕ)) : Bool :=
  checkMerge W ⟨(gs.getLast?.map MergeGroup.key).getD 0,W.size^2⟩ ⟨0,0⟩ gs &&
    checkCoeffChunk A 0 gs &&
    rows.all fun (B,K) => checkRow F A gs.length B K

/-- One check per recipe: the groups and coefficient prefixes are derived
once and shared by the merge, prefix and row checks. -/
def checkSquareAll (F : SpanFast) (W : Array SquareWeight) (rows : List (ℕ × ℕ)) : Bool :=
  checkSquareAux F W (computedGroups W) (computedCoeffs (computedGroups W)) rows

theorem squareAll_sound {F : SpanFast} {T : SpanTable} (hF : F.Ok T) (S : T.Sound)
    {W : Array SquareWeight} {tier : ℕ} (hW : checkWeights tier W = true) (ht : 61 ≤ tier)
    {rows : List (ℕ × ℕ)} (h : checkSquareAll F W rows = true)
    {B K : ℕ} (hr : (B,K) ∈ rows) (u : ℕ) : blockCount ((tier+1 : ℕ) : ℝ) u B ≤ K := by
  simp only [checkSquareAll, checkSquareAux, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hm, hA⟩, hrows⟩ := h
  have G : SquareMerge W (computedGroups W) := checkMerge_sound hm rfl
  have hp := hrows (B,K) hr
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact rawSquare_sound G hW hF S hA hp.1.1 hp.2 hp.1.2 ht u

/-! ### Certificate form

The generator supplies the lattice groups (each with its packed ordered
pairs) and the bucket cuts with their span picks. The kernel only verifies
them: pairs through tree reads of the weights, cuts through the usual
bucket check, so nothing is sorted or searched. -/

/-- The block caps proved by one recipe file. -/
def RowsCaps (z : ℝ) (L : List (ℕ × ℕ)) : Prop :=
  ∀ B K, (B,K) ∈ L → ∀ u, blockCount z u B ≤ K

structure RawGroup where
  key : ℕ
  coefficient : ℤ
  len : ℕ
  /-- `len` pair indices `i*n+j`, 20 bits each, largest first. -/
  code : ℕ

structure RowCert where
  width : ℕ
  cap : ℕ
  /-- One code per bucket, see `decodeSquareBuckets`. -/
  buckets : List ℕ

def RowCert.pair (r : RowCert) : ℕ × ℕ := (r.width, r.cap)

def unpackPairs (n : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k+1, c => ((c % 2^20) / n, (c % 2^20) % n) :: unpackPairs n k (c / 2^20)

def RawGroup.decode (n : ℕ) (g : RawGroup) : MergeGroup :=
  ⟨g.key, g.coefficient, unpackPairs n g.len g.code⟩

private def checkRowCert (F : SpanFast) (A : CoeffTable) (N : ℕ) (r : RowCert) : Bool :=
  let bs := decodeSquareBuckets A r.width 0 r.buckets
  let price := bucketPrice A 0 bs
  decide (0 < r.width ∧ price < (4096^2 : ℤ)*(r.cap+1)) &&
    checkBuckets F A r.width N ⟨N,price⟩ ⟨0,0⟩ bs

private def checkCertAux (F : SpanFast) (W : Array SquareWeight) (wt : BTree SquareWeight)
    (gs : List MergeGroup) (A : CoeffTable) (rows : List RowCert) : Bool :=
  checkWeightRead W wt.get &&
    checkMergeF wt.get W.size ⟨(gs.getLast?.map MergeGroup.key).getD 0,W.size^2⟩ ⟨0,0⟩ gs &&
    checkCoeffChunk A 0 gs &&
    rows.all (checkRowCert F A gs.length)

private def checkCertWith (F : SpanFast) (W : Array SquareWeight) (wt : BTree SquareWeight)
    (gs : List MergeGroup) (rows : List RowCert) : Bool :=
  checkCertAux F W wt gs (computedCoeffs gs) rows

/-- One check per recipe. -/
def checkSquareCert (F : SpanFast) (W : Array SquareWeight) (cert : List RawGroup)
    (rows : List RowCert) : Bool :=
  checkCertWith F W (BTree.ofList (W.size.log2+1) W.toList) (cert.map (RawGroup.decode W.size))
    rows

/-- The weights, merged groups and coefficient prefixes of a recipe: the part of
`checkSquareCert` that does not depend on the rows. -/
def squareBase (W : Array SquareWeight) (cert : List RawGroup) : Bool :=
  let gs := cert.map (RawGroup.decode W.size)
  let wt := BTree.ofList (W.size.log2+1) W.toList
  checkWeightRead W wt.get &&
    checkMergeF wt.get W.size ⟨(gs.getLast?.map MergeGroup.key).getD 0,W.size^2⟩ ⟨0,0⟩ gs &&
    checkCoeffChunk (computedCoeffs gs) 0 gs

/-- The bucket rows of a recipe. Checked in separate declarations: the kernel
keeps every intermediate value of one declaration until it ends. -/
def squareRows (F : SpanFast) (W : Array SquareWeight) (cert : List RawGroup)
    (rows : List RowCert) : Bool :=
  let gs := cert.map (RawGroup.decode W.size)
  rows.all (checkRowCert F (computedCoeffs gs) gs.length)

/-- The weight tree read by the merge check. -/
def squareTree (W : Array SquareWeight) : BTree SquareWeight :=
  BTree.ofList (W.size.log2+1) W.toList

/-- The merge check of the groups `part`, entering at port `enter`. -/
def squareMergePart (W : Array SquareWeight) (exit enter : MergePort) (part : List RawGroup) : Bool :=
  checkMergeF (squareTree W).get W.size exit enter (part.map (RawGroup.decode W.size))

/-- The coefficient check of the groups `part`, from group index `i` of the recipe `cert`. -/
def squareCoeffPart (W : Array SquareWeight) (cert : List RawGroup) (i : ℕ)
    (part : List RawGroup) : Bool :=
  checkCoeffChunk (computedCoeffs (cert.map (RawGroup.decode W.size))) i
    (part.map (RawGroup.decode W.size))

theorem checkMergeF_append {wa : ℕ → SquareWeight} {n : ℕ} {a b c : MergePort}
    {as bs : List MergeGroup} (ha : checkMergeF wa n b a as = true)
    (hb : checkMergeF wa n c b bs = true) : checkMergeF wa n c a (as ++ bs) = true := by
  induction as generalizing a with
  | nil =>
    have hab : a = b := of_decide_eq_true ha
    subst hab
    exact hb
  | cons g gs ih =>
    simp only [checkMergeF, List.cons_append, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2⟩

theorem squareMergePart_append {W : Array SquareWeight} {exit mid enter : MergePort}
    {p₁ p₂ : List RawGroup} (h₁ : squareMergePart W mid enter p₁ = true)
    (h₂ : squareMergePart W exit mid p₂ = true) :
    squareMergePart W exit enter (p₁ ++ p₂) = true := by
  unfold squareMergePart at *
  rw [List.map_append]
  exact checkMergeF_append h₁ h₂

theorem squareCoeffPart_append {W : Array SquareWeight} {cert : List RawGroup} {i : ℕ}
    {p₁ p₂ : List RawGroup} (h₁ : squareCoeffPart W cert i p₁ = true)
    (h₂ : squareCoeffPart W cert (i+p₁.length) p₂ = true) :
    squareCoeffPart W cert i (p₁ ++ p₂) = true := by
  unfold squareCoeffPart at *
  rw [List.map_append]
  exact checkCoeffChunk_append h₁ (by rw [List.length_map]; exact h₂)

/-- `squareBase` from merge and coefficient checks run in parts, with the exit
port given as a literal. -/
theorem squareBase_of_parts {W : Array SquareWeight} {cert : List RawGroup} {exit : MergePort}
    (hw : checkWeightRead W (squareTree W).get = true)
    (he : exit = ⟨((cert.map (RawGroup.decode W.size)).getLast?.map MergeGroup.key).getD 0,
      W.size^2⟩)
    (hm : squareMergePart W exit ⟨0,0⟩ cert = true) (hc : squareCoeffPart W cert 0 cert = true) :
    squareBase W cert = true := by
  subst he
  show (checkWeightRead W (squareTree W).get && squareMergePart W _ ⟨0,0⟩ cert &&
    squareCoeffPart W cert 0 cert) = true
  rw [hw, hm, hc]
  rfl

theorem checkSquareCert_of_parts {F : SpanFast} {W : Array SquareWeight} {cert : List RawGroup}
    {rows : List RowCert} (hb : squareBase W cert = true) (hr : squareRows F W cert rows = true) :
    checkSquareCert F W cert rows = true := by
  have h : checkSquareCert F W cert rows = (squareBase W cert && squareRows F W cert rows) := rfl
  rw [h, hb, hr]
  rfl

theorem squareRows_append {F : SpanFast} {W : Array SquareWeight} {cert : List RawGroup}
    {r₁ r₂ : List RowCert} (h₁ : squareRows F W cert r₁ = true)
    (h₂ : squareRows F W cert r₂ = true) : squareRows F W cert (r₁ ++ r₂) = true := by
  unfold squareRows at *
  rw [List.all_append, h₁, h₂]
  rfl

theorem squareCert_sound {F : SpanFast} {T : SpanTable} (hF : F.Ok T) (S : T.Sound)
    {W : Array SquareWeight} {tier : ℕ} (hW : checkWeights tier W = true) (ht : 61 ≤ tier)
    {cert : List RawGroup} {rows : List RowCert} (h : checkSquareCert F W cert rows = true)
    {r : RowCert} (hr : r ∈ rows) (u : ℕ) :
    blockCount ((tier+1 : ℕ) : ℝ) u r.width ≤ r.cap := by
  simp only [checkSquareCert, checkCertWith, checkCertAux, Bool.and_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨⟨hwa, hm⟩, hA⟩, hrows⟩ := h
  have hm' := checkMerge_of_F rfl (checkWeightRead_sound hwa) _ _ hm
  have G : SquareMerge W (cert.map (RawGroup.decode W.size)) := checkMerge_sound hm' rfl
  have hp := hrows r hr
  simp only [checkRowCert, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact rawSquare_sound G hW hF S hA hp.1.1 hp.2 hp.1.2 ht u

theorem squareCert_caps {F : SpanFast} {T : SpanTable} (hF : F.Ok T) (S : T.Sound)
    {W : Array SquareWeight} {tier : ℕ} (hW : checkWeights tier W = true) (ht : 61 ≤ tier)
    {cert : List RawGroup} {rows : List RowCert} (h : checkSquareCert F W cert rows = true) :
    RowsCaps ((tier+1 : ℕ) : ℝ) (rows.map RowCert.pair) := by
  intro B K hmem u
  obtain ⟨r, hr, hrp⟩ := List.mem_map.mp hmem
  have hB : r.width = B := congrArg Prod.fst hrp
  have hK : r.cap = K := congrArg Prod.snd hrp
  rw [← hB, ← hK]
  exact squareCert_sound hF S hW ht h hr u

end Legendre.P2.Smooth.Wheel
