import Legendre.P2.Smooth.Discharge.Wheel.Sweep
import Legendre.P2.Smooth.Discharge.Wheel.Data.Thresholds

namespace Legendre.P2.Smooth.Wheel

open Finset

/-- The raw table is uniform for the actual real width. Its integer block
has ceiling width, even when the real width does not reach that ceiling. -/
def RawWidthQuotes (z : ℝ) (W : Array ℕ) : Prop :=
  ∀ j u : ℕ, 0 < j → j ≤ lastBin → ∀ Y : ℝ, Real.exp ((j : ℝ)/64) ≤ Y →
    (blockCount z u ⌈Y⌉₊ : ℝ) ≤ Y*((arrayAt W j : ℝ)/LayerScale)

/-- Each cap is read from a proved raw quote at a source width. Its
transport to the target width may extend or restrict the block. -/
structure CapSource where
  width : ℕ
  bin : ℕ

def CapSource.quote (W : Array ℕ) (s : CapSource) : ℕ :=
  if s.bin = 0 then s.width else s.width*arrayAt W s.bin/LayerScale

def CapSource.valid (s : CapSource) : Bool :=
  if s.bin = 0 then true else
    match thresholdRows[s.bin-1]? with
    | none => false
    | some r => decide (r.j = s.bin ∧ s.bin ≤ lastBin ∧ r.upper ≤ s.width)

def CapSource.check (W M P : Array ℕ) (k : ℕ) (s : CapSource) : Bool :=
  s.valid && decide (s.quote W+(k-s.width) ≤ arrayAt M k ∧
    arrayAt M (k-1) ≤ arrayAt M k ∧
    arrayAt P k = arrayAt P (k-1)+arrayAt M k)

def checkCapChunk (W M P : Array ℕ) : ℕ → List CapSource → Bool
  | _, [] => true
  | k, s :: ss => s.check W M P k && checkCapChunk W M P (k+1) ss

theorem checkCapChunk_append {W M P : Array ℕ} {start : ℕ} {as bs : List CapSource}
    (ha : checkCapChunk W M P start as = true)
    (hb : checkCapChunk W M P (start+as.length) bs = true) :
    checkCapChunk W M P start (as ++ bs) = true := by
  induction as generalizing start with
  | nil => simpa only [List.nil_append,List.length_nil,Nat.add_zero] using hb
  | cons s ss ih =>
    simp only [checkCapChunk,List.cons_append,Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1,ih ha.2 (by simpa only [List.length_cons,Nat.add_succ,Nat.succ_add] using hb)⟩

theorem checkCapChunk_index {W M P : Array ℕ} {ss : List CapSource} {start i : ℕ} {s : CapSource}
    (h : checkCapChunk W M P start ss = true) (hget : ss[i]? = some s) :
    s.check W M P (start+i) = true := by
  induction ss generalizing i start with
  | nil => simp at hget
  | cons r rs ih =>
      simp only [checkCapChunk,Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst s
        simpa only [Nat.add_zero] using h.1
      | succ i =>
        rw [List.getElem?_cons_succ] at hget
        simpa only [Nat.succ_add,Nat.add_succ] using ih h.2 hget

theorem capSource_sound {z : ℝ} {W M P : Array ℕ} (hRaw : RawWidthQuotes z W)
    {k u : ℕ} {s : CapSource} (h : s.check W M P k = true) :
    blockCount z u k ≤ arrayAt M k := by
  simp only [CapSource.check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hSource : blockCount z u s.width ≤ s.quote W := by
    by_cases hz : s.bin = 0
    · classical
      simp only [CapSource.quote,hz,ite_true,blockCount]
      exact (card_filter_le _ _).trans_eq (by rw [Nat.card_Ioc, Nat.add_sub_cancel_left])
    · unfold CapSource.valid at h
      rw [ite_eq_right hz] at h
      cases hi : thresholdRows[s.bin-1]? with
      | none => simp [hi] at h
      | some r =>
        have hrow : r.j = s.bin ∧ s.bin ≤ lastBin ∧ r.upper ≤ s.width := by
          simpa only [hi,decide_eq_true_eq] using h.1
        have hcheck := List.all_eq_true.mp thresholdRows_checked _ (List.mem_of_getElem? hi)
        have he := (threshold_sound hcheck).2.2.le.trans (Nat.cast_le.mpr hrow.2.2)
        rw [hrow.1] at he
        have hb := hRaw s.bin u (Nat.pos_of_ne_zero hz) hrow.2.1 (s.width : ℝ) he
        rw [Nat.ceil_natCast,← mul_div_assoc] at hb
        have hn := (le_div_iff₀ (by norm_num [LayerScale] : (0 : ℝ) < LayerScale)).mp hb
        have hm : blockCount z u s.width*LayerScale ≤ s.width*arrayAt W s.bin := by
          exact_mod_cast hn
        rw [CapSource.quote, ite_eq_right hz]
        exact (Nat.le_div_iff_mul_le (by decide : 0 < LayerScale)).mpr hm
  exact (blockCount_transfer z u s.width k _ hSource).trans h.2.1

/-- Affine continuation of the final integer cap. The checker only reads
the finite portion. Block extension supplies the bound above that portion. -/
def blockArray (N : ℕ) (M : Array ℕ) (k : ℕ) : ℕ :=
  if k ≤ N then arrayAt M k else arrayAt M N+(k-N)

def CapChecks (N : ℕ) (W M P : Array ℕ) : Prop :=
  arrayAt P 0 = 0 ∧ ∀ k : ℕ, 0 < k → k ≤ N → ∃ s : CapSource, s.check W M P k = true

theorem capChecks_of_scan {N : ℕ} {W M P : Array ℕ} {ss : List CapSource}
    (h0 : arrayAt P 0 = 0) (hlen : ss.length = N) (h : checkCapChunk W M P 1 ss = true) :
    CapChecks N W M P := by
  refine ⟨h0,?_⟩
  intro k hk hk'
  have hi : k-1 < ss.length := by omega
  refine ⟨ss[k-1],?_⟩
  have he := checkCapChunk_index h (List.getElem?_eq_getElem hi)
  rwa [show 1+(k-1)=k by omega] at he

theorem blockArray_sound {N : ℕ} {W M P : Array ℕ} {z : ℝ} (hN : 0 < N)
    (h : CapChecks N W M P) (hRaw : RawWidthQuotes z W) :
    IntegerBlockCaps z (blockArray N M) := by
  intro u k
  change blockCount z u k ≤ blockArray N M k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [blockCount]
  by_cases hkN : k ≤ N
  · obtain ⟨s,hs⟩ := h.2 k hk hkN
    exact (capSource_sound hRaw hs).trans_eq (ite_eq_left hkN).symm
  · obtain ⟨s,hs⟩ := h.2 N hN le_rfl
    exact (blockCount_transfer z u N k _ (capSource_sound hRaw hs)).trans_eq
      (ite_eq_right hkN).symm

theorem capChecks_sound {N : ℕ} {W M P : Array ℕ} (h : CapChecks N W M P) :
    SweepArrays N (blockArray N M) M P := by
  have hEq (k : ℕ) (hk : k ≤ N) : blockArray N M k = arrayAt M k := ite_eq_left hk
  refine ⟨?_, hEq, ?_⟩
  · apply monotone_nat_of_le_succ
    intro k
    by_cases hk : k+1 ≤ N
    · obtain ⟨s,hs⟩ := h.2 (k+1) (Nat.succ_pos k) hk
      simp only [CapSource.check, Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [hEq k (Nat.le_of_succ_le hk),hEq (k+1) hk]
      simpa only [Nat.add_sub_cancel] using hs.2.2.1
    · unfold blockArray
      rw [ite_eq_right hk]
      by_cases hk' : k ≤ N
      · have he : k = N := by omega
        subst k
        rw [ite_eq_left le_rfl]
        exact Nat.le_add_right _ _
      · rw [ite_eq_right hk']
        omega
  · intro k hk
    induction k with
    | zero => simp [h.1,blockPrefix]
    | succ k ih =>
      obtain ⟨s,hs⟩ := h.2 (k+1) (Nat.succ_pos k) hk
      simp only [CapSource.check, Bool.and_eq_true,decide_eq_true_eq] at hs
      rw [show arrayAt P (k+1) = arrayAt P k+arrayAt M (k+1) from
        by simpa only [Nat.add_sub_cancel] using hs.2.2.2,
        Nat.cast_add, ih (Nat.le_of_succ_le hk), ← hEq _ hk,blockPrefix,blockPrefix,Finset.sum_range_succ]

end Legendre.P2.Smooth.Wheel
