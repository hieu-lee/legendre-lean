import Legendre.P2.Smooth.Discharge.Wheel.SquarePrefix
import Legendre.P2.Smooth.Discharge.Wheel.SweepFast

namespace Legendre.P2.Smooth.Wheel

open Classical Finset PackedScan

/-- Packed views of the two span arrays: an entry read is one shift and one modulus,
not the array length. Generated data checks them against the arrays. -/
structure SpanFast where
  upper : Packed
  lower : Packed
  nUpper : ℕ
  nLower : ℕ

abbrev SpanFast.Ok (F : SpanFast) (T : SpanTable) : Prop :=
  F.nUpper ≤ T.maxWidths.size ∧ F.nLower ≤ T.minWidths.size ∧
    Agrees T.maxWidths F.upper.get F.nUpper ∧ Agrees T.minWidths F.lower.get F.nLower

def SpanPick.checkT (F : SpanFast) (posWidth negWidth : ℕ) (p : SpanPick) : Bool :=
  (match p.upper with
    | none => true
    | some j => decide (j < F.nUpper ∧ posWidth ≤ F.upper.get j)) &&
  (match p.lower with
    | none => true
    | some j => decide (j < F.nLower ∧ F.lower.get j ≤ negWidth))

theorem SpanPick.check_of_T {F : SpanFast} {T : SpanTable} (hF : F.Ok T) {pos neg : ℕ}
    {p : SpanPick} (h : p.checkT F pos neg = true) : p.check T pos neg = true := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  obtain ⟨pu, pl⟩ := p
  simp only [SpanPick.checkT, SpanPick.check, Bool.and_eq_true] at h ⊢
  obtain ⟨hu, hl⟩ := h
  refine ⟨?_, ?_⟩
  · cases pu with
    | none => rfl
    | some j =>
      simp only [decide_eq_true_eq] at hu ⊢
      exact ⟨hu.1.trans_le h1, by rw [h3 j hu.1]; exact hu.2⟩
  · cases pl with
    | none => rfl
    | some j =>
      simp only [decide_eq_true_eq] at hl ⊢
      exact ⟨hl.1.trans_le h2, by rw [h4 j hl.1]; exact hl.2⟩

def quotientCeil (B d : ℕ) : ℕ := (B-1)/d+1

private theorem quotientCeil_eq {B d : ℕ} (hB : 0 < B) (hd : 0 < d) :
    quotientCeil B d = (B+d-1)/d := by
  unfold quotientCeil
  rw [show B+d-1 = (B-1)+d by omega, Nat.add_div_right _ hd]

structure SquareBucket where
  stop : ℕ
  positiveWidth : ℕ
  negativeWidth : ℕ
  spans : SpanPick

private def decodeSpanIndex (n : ℕ) : Option ℕ :=
  if n = 0 then none else some (n-1)

/-- The low two 10-bit fields are optional span indices (index plus one,
zero for none). The remaining bits carry the bucket endpoint. Widths are
read from the checked keys. -/
def decodeSquareBuckets (A : CoeffTable) (B : ℕ) : ℕ → List ℕ → List SquareBucket
  | _, [] => []
  | start, code :: rest =>
    let stop := code/2^20
    let p := decodeSpanIndex (code%2^10)
    let q := decodeSpanIndex (code/2^10%2^10)
    ⟨stop, quotientCeil B (coeffAt A start).key, B/(coeffAt A (stop-1)).key, ⟨p,q⟩⟩ ::
      decodeSquareBuckets A B stop rest

def SquareBucket.check (F : SpanFast) (A : CoeffTable) (B N start : ℕ) (b : SquareBucket) : Bool :=
  let d₁ := (coeffAt A start).key
  let d₂ := (coeffAt A (b.stop-1)).key
  decide (start < b.stop ∧ b.stop ≤ N ∧
    quotientCeil B d₁ = b.positiveWidth ∧ B/d₂ = b.negativeWidth) &&
    b.spans.checkT F b.positiveWidth b.negativeWidth

def SquareBucket.price (A : CoeffTable) (start : ℕ) (b : SquareBucket) : ℤ :=
  let a := coeffAt A start
  let z := coeffAt A b.stop
  (z.positive-a.positive)*(b.spans.top b.positiveWidth : ℤ) +
    (z.negative-a.negative)*(b.spans.bottom b.negativeWidth : ℤ)

def checkBuckets (F : SpanFast) (A : CoeffTable) (B N : ℕ) (exit : ℕ × ℤ) :
    ℕ × ℤ → List SquareBucket → Bool
  | p, [] => decide (p = exit)
  | (start,c), b :: bs =>
    b.check F A B N start && checkBuckets F A B N exit (b.stop,c+b.price A start) bs

theorem checkBuckets_append {F : SpanFast} {A : CoeffTable} {B N : ℕ} {a b c : ℕ × ℤ}
    {as bs : List SquareBucket}
    (ha : checkBuckets F A B N b a as = true) (hb : checkBuckets F A B N c b bs = true) :
    checkBuckets F A B N c a (as ++ bs) = true := by
  induction as generalizing a with
  | nil =>
    have he : a = b := of_decide_eq_true ha
    simpa only [he,List.nil_append] using hb
  | cons q qs ih =>
    obtain ⟨i,v⟩ := a
    simp only [checkBuckets,List.cons_append,Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1,ih ha.2⟩

private theorem signed_bracket (w : ℤ) {low actual upper : ℕ}
    (hlo : low ≤ actual) (hhi : actual ≤ upper) :
    w*(actual : ℤ) ≤ max w 0*(upper : ℤ)+min w 0*(low : ℤ) := by
  by_cases hw : 0 ≤ w
  · simp only [max_eq_left hw,min_eq_right hw,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hhi) hw
  · have hw' := le_of_not_ge hw
    simp only [max_eq_right hw',min_eq_left hw',zero_mul,zero_add]
    exact mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr hlo) hw'

theorem squareBucket_sound {W : Array SquareWeight} {gs : List MergeGroup} {tier : ℕ}
    (G : SquareMerge W gs) (hW : checkWeights tier W = true) {A : CoeffTable}
    (hA : checkCoeffChunk A 0 gs = true) {B u start : ℕ} (hB : 0 < B)
    {F : SpanFast} {T : SpanTable} (hF : F.Ok T) (S : T.Sound) {b : SquareBucket}
    (h : b.check F A B gs.length start = true) :
    (∑ i ∈ Ico start b.stop, (groupAt gs i).coefficient*
      (wheelMultipleCount modulus19 u B (groupAt gs i).key : ℤ)) ≤ b.price A start := by
  simp only [SquareBucket.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂,hpos,hneg⟩,hspan⟩ := h
  have hHi := fun u => (SpanPick.sound S (SpanPick.check_of_T hF hspan) u).1
  have hLo := fun u => (SpanPick.sound S (SpanPick.check_of_T hF hspan) u).2
  have hTerm (i : ℕ) (hi : i ∈ Ico start b.stop) :
      (groupAt gs i).coefficient*(wheelMultipleCount modulus19 u B (groupAt gs i).key : ℤ) ≤
        max (groupAt gs i).coefficient 0*(b.spans.top b.positiveWidth : ℤ)+
          min (groupAt gs i).coefficient 0*(b.spans.bottom b.negativeWidth : ℤ) := by
    obtain ⟨his,hie⟩ := mem_Ico.mp hi
    have hin := hie.trans_le h₂
    have hs := h₁.trans_le h₂
    have hid : i ≤ b.stop-1 := by omega
    have hh : b.stop-1 < gs.length := by omega
    have hkl := coeffAt_mono hA his hin.le
    have hkr := coeffAt_mono hA hid hh.le
    obtain ⟨hi₀,hiKey⟩ := coeffAt_key hA hin
    have hs₀ := (coeffAt_key hA hs).1
    have hPos : quotientCeil B (coeffAt A i).key ≤ b.positiveWidth := by
      rw [← hpos]
      exact Nat.add_le_add_right (Nat.div_le_div_left hkl hs₀) _
    have hNeg : b.negativeWidth ≤ B/(coeffAt A i).key := by
      rw [← hneg]
      exact Nat.div_le_div_left hkr hi₀
    have hG := G.groupData _ (groupAt_in hin)
    obtain ⟨hD,hCo⟩ := MergeGroup.coprime hW hG
    have hL : ∀ u, b.spans.bottom b.negativeWidth ≤
        wheelCount modulus19 u (B/(groupAt gs i).key) := by
      rw [← hiKey]
      exact fun u => (hLo u).trans (wc_mono _ _ hNeg)
    have hH : ∀ u, wheelCount modulus19 u ((B+(groupAt gs i).key-1)/(groupAt gs i).key) ≤
        b.spans.top b.positiveWidth := by
      rw [← quotientCeil_eq hB hD,← hiKey]
      exact fun u => (wc_mono _ _ hPos).trans (hHi u)
    obtain ⟨hLow,hTop⟩ := wheelMultipleCount_bounds hD hCo hL hH (u := u)
    exact signed_bracket _ hLow hTop
  refine (sum_le_sum hTerm).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,← sum_mul]
  obtain ⟨hp,hn⟩ := coeffAt_difference hA h₁.le h₂
  rw [hp,hn]
  rfl

private theorem checkBuckets_le {F : SpanFast} {A : CoeffTable} {B N : ℕ}
    {fr tgt : ℕ × ℤ} {bs : List SquareBucket}
    (h : checkBuckets F A B N tgt fr bs = true) : fr.1 ≤ tgt.1 := by
  induction bs generalizing fr with
  | nil =>
    have he : fr = tgt := of_decide_eq_true h
    simp [he]
  | cons b bs ih =>
    obtain ⟨i,v⟩ := fr
    simp only [checkBuckets,Bool.and_eq_true] at h
    have h' := h.1
    simp only [SquareBucket.check,Bool.and_eq_true,decide_eq_true_eq] at h'
    exact h'.1.1.le.trans (ih h.2)

theorem squareBuckets_sound {W : Array SquareWeight} {gs : List MergeGroup} {tier : ℕ}
    (G : SquareMerge W gs) (hW : checkWeights tier W = true) {A : CoeffTable}
    (hA : checkCoeffChunk A 0 gs = true) {B u : ℕ} (hB : 0 < B)
    {F : SpanFast} {T : SpanTable} (hF : F.Ok T) (S : T.Sound) {fr tgt : ℕ × ℤ}
    {bs : List SquareBucket}
    (h : checkBuckets F A B gs.length tgt fr bs = true) :
    (∑ i ∈ Ico fr.1 tgt.1, (groupAt gs i).coefficient*
      (wheelMultipleCount modulus19 u B (groupAt gs i).key : ℤ)) ≤ tgt.2-fr.2 := by
  induction bs generalizing fr with
  | nil =>
    have he : fr = tgt := of_decide_eq_true h
    simp [he]
  | cons b bs ih =>
    obtain ⟨start,cost⟩ := fr
    simp only [checkBuckets,Bool.and_eq_true] at h
    have hstart : start ≤ b.stop := by
      have h' := h.1
      simp only [SquareBucket.check,Bool.and_eq_true,decide_eq_true_eq] at h'
      exact h'.1.1.le
    have hstop : b.stop ≤ tgt.1 := checkBuckets_le h.2
    rw [← sum_Ico_consecutive _ hstart hstop]
    have hBucket := squareBucket_sound (u := u) G hW hA hB hF S h.1
    have hRest := ih h.2
    dsimp only at hRest ⊢
    linarith only [hBucket,hRest]

end Legendre.P2.Smooth.Wheel
