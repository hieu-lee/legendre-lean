import Legendre.P2.Smooth.Discharge.Wheel.SparseEnvelope
import Legendre.P2.Smooth.Discharge.Wheel.CapSweep

namespace Legendre.P2.Smooth.Wheel

open Finset

structure DensityCell where
  left : ℕ
  right : ℕ
  cap : ℕ
  after : ℚ

structure DensityEnvelope where
  last : ℕ
  tail : ℚ
  cells : List DensityCell

/-- At a right edge, the suffix price pays both the next cell's
constant count and the next cell's own suffix price. -/
def checkDensityLinks (e : DensityEnvelope) : DensityCell → List DensityCell → Bool
  | a, [] => decide (0 ≤ a.after ∧ a.right = e.last ∧ e.tail ≤ a.after)
  | a, b :: bs =>
    decide (0 ≤ a.after ∧ a.right = b.left ∧ a.right < b.right ∧
      (b.cap : ℚ) ≤ a.after*b.left ∧ b.after ≤ a.after) &&
    checkDensityLinks e b bs

def DensityEnvelope.check (e : DensityEnvelope) : Bool :=
  match e.cells with
  | [] => false
  | a :: as => checkDensityLinks e a as

/-- The mathematical count evidence for the finite rows and the
continuation beyond the last row. -/
structure DensityEnvelope.Sound (e : DensityEnvelope) (z : ℝ) : Prop where
  links : e.check = true
  caps : ∀ c ∈ e.cells, ∀ u, blockCount z u c.right ≤ c.cap
  tail : ∀ u (Y : ℝ), (e.last : ℝ) ≤ Y →
    (blockCount z u ⌈Y⌉₊ : ℝ) ≤ Y*(e.tail : ℝ)

private theorem blockCeil_mono {z Y : ℝ} {c : DensityCell} {u : ℕ}
    (hy : Y ≤ (c.right : ℝ)) (h : blockCount z u c.right ≤ c.cap) :
    (blockCount z u ⌈Y⌉₊ : ℝ) ≤ (c.cap : ℝ) :=
  Nat.cast_le.mpr (((blockCount_mono z u) (Nat.ceil_le.mpr hy)).trans h)

private theorem densityLinks_sound {e : DensityEnvelope} {z Y : ℝ} {u : ℕ}
    (ht : ∀ y : ℝ, (e.last : ℝ) ≤ y → (blockCount z u ⌈y⌉₊ : ℝ) ≤ y*(e.tail : ℝ))
    {a : DensityCell} {as : List DensityCell} (hh : checkDensityLinks e a as = true)
    (hc : ∀ b ∈ as, blockCount z u b.right ≤ b.cap) (hy : (a.right : ℝ) < Y) :
    (blockCount z u ⌈Y⌉₊ : ℝ) ≤ Y*(a.after : ℝ) := by
  induction as generalizing a with
  | nil =>
      obtain ⟨_,he,hp⟩ := (show 0 ≤ a.after ∧ a.right = e.last ∧ e.tail ≤ a.after from of_decide_eq_true hh)
      rw [he] at hy
      exact (ht Y hy.le).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hp)
        ((Nat.cast_nonneg e.last).trans hy.le))
  | cons b bs ih =>
      simp only [checkDensityLinks, Bool.and_eq_true,decide_eq_true_eq] at hh
      obtain ⟨⟨h₀,hl,_,hcap,hprice⟩,hrest⟩ := hh
      have hY : 0 ≤ Y := (Nat.cast_nonneg a.right).trans hy.le
      by_cases hRight : Y ≤ (b.right : ℝ)
      · have hl' : (b.left : ℝ) ≤ Y := by rw [← hl]; exact hy.le
        have hp : (b.cap : ℝ) ≤ (a.after : ℝ)*b.left := by exact_mod_cast hcap
        have ha : 0 ≤ (a.after : ℝ) := by exact_mod_cast h₀
        exact (blockCeil_mono hRight (hc b (List.mem_cons_self ..))).trans
          ((hp.trans (mul_le_mul_of_nonneg_left hl' ha)).trans_eq (mul_comm _ _))
      · exact (ih hrest (fun c hm => hc c (List.mem_cons_of_mem _ hm))
          (lt_of_not_ge hRight)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hprice) hY)

private theorem densityLink_suffix {e : DensityEnvelope} {a c : DensityCell} {as : List DensityCell}
    (h : checkDensityLinks e a as = true) (hm : c ∈ a :: as) :
    ∃ cs, checkDensityLinks e c cs = true ∧ ∀ b ∈ cs, b ∈ a :: as := by
  induction as generalizing a with
  | nil =>
      simp only [List.mem_singleton] at hm
      exact ⟨[],hm ▸ h,by simp⟩
  | cons b bs ih =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨_,h,fun t ht => List.mem_cons_of_mem _ ht⟩
      · simp only [checkDensityLinks,Bool.and_eq_true] at h
        obtain ⟨cs,hcs,hsub⟩ := ih h.2 hm
        exact ⟨cs,hcs,fun t ht => List.mem_cons_of_mem _ (hsub t ht)⟩

theorem envelope_quote {e : DensityEnvelope} {z d g Y : ℝ} {u : ℕ}
    (S : e.Sound z) {c : DensityCell} (hc : c ∈ e.cells)
    (hg : 0 ≤ g) (hy : g ≤ Y) (hd : 0 ≤ d)
    (hCap : (c.cap : ℝ) ≤ d*g) (hAfter : (c.after : ℝ) ≤ d) :
    (blockCount z u ⌈Y⌉₊ : ℝ) ≤ Y*d := by
  by_cases hb : Y ≤ (c.right : ℝ)
  · exact (blockCeil_mono hb (S.caps c hc u)).trans
      ((hCap.trans (mul_le_mul_of_nonneg_left hy hd)).trans_eq (mul_comm _ _))
  · cases hcs : e.cells with
    | nil => simp [hcs] at hc
    | cons a as =>
        have hLinks := S.links
        rw [DensityEnvelope.check,hcs] at hLinks
        rw [hcs] at hc
        obtain ⟨cs,hCheck,hsub⟩ := densityLink_suffix hLinks hc
        have hSub (b : DensityCell) (hm : b ∈ cs) : blockCount z u b.right ≤ b.cap :=
          S.caps b (hcs.symm ▸ hsub b hm) u
        exact (densityLinks_sound (S.tail u) hCheck hSub (lt_of_not_ge hb)).trans
          (mul_le_mul_of_nonneg_left hAfter (hg.trans hy))

/-- Check the integer tail envelope on widths from floor(Z/2) to Z.
The denominator is the first possible integer label count in each bin. -/
def checkDensityTail (Z : ℕ) (ρ : ℚ) : ℕ → List DensityCell → Bool
  | prev, [] => decide (prev = Z)
  | prev, c :: cs =>
    decide (if Z/2 ≤ c.right then (c.cap : ℚ) ≤ ρ*(max (Z/2) (prev+1) : ℕ) else True) &&
      checkDensityTail Z ρ c.right cs

private theorem densityTail_cells {z : ℝ} {Z : ℕ} {ρ : ℚ} {u k prev : ℕ} {cs : List DensityCell}
    (hρ : 0 ≤ (ρ : ℝ)) (h : checkDensityTail Z ρ prev cs = true)
    (hCaps : ∀ c ∈ cs, blockCount z u c.right ≤ c.cap)
    (hL : Z/2 ≤ k) (hU : k ≤ Z) (hp : prev < k) :
    (blockCount z u k : ℝ) ≤ (ρ : ℝ)*k := by
  induction cs generalizing prev with
  | nil =>
      have hz : prev = Z := of_decide_eq_true h
      omega
  | cons c cs ih =>
      simp only [checkDensityTail,Bool.and_eq_true,decide_eq_true_eq] at h
      by_cases hc : k ≤ c.right
      · have hwidth : max (Z/2) (prev+1) ≤ k := max_le hL (Nat.succ_le_of_lt hp)
        have hPrice : (c.cap : ℝ) ≤ (ρ : ℝ)*(max (Z/2) (prev+1) : ℕ) := by
          have ht := h.1
          rw [ite_eq_left (hL.trans hc)] at ht
          exact_mod_cast ht
        exact (Nat.cast_le.mpr (((blockCount_mono z u) hc).trans
          (hCaps c (List.mem_cons_self ..)))).trans (hPrice.trans
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hwidth) hρ))
      · exact ih h.2 (fun b hb => hCaps b (List.mem_cons_of_mem _ hb)) (lt_of_not_ge hc)

theorem densityTail_sound {z : ℝ} {e : DensityEnvelope} {ρ : ℚ} (hZ : 2 ≤ e.last)
    (hρ : 0 ≤ ρ) (h : checkDensityTail e.last ρ 0 e.cells = true)
    (hCaps : ∀ c ∈ e.cells, ∀ u, blockCount z u c.right ≤ c.cap)
    (hFee : ρ*(1+1/e.last) ≤ e.tail) (u : ℕ) {Y : ℝ} (hY : (e.last : ℝ) ≤ Y) :
    (blockCount z u ⌈Y⌉₊ : ℝ) ≤ Y*(e.tail : ℝ) := by
  have hc (v k : ℕ) (hL : e.last/2 ≤ k) (hU : k ≤ e.last) :
      (blockCount z v k : ℝ) ≤ (ρ : ℝ)*k :=
    densityTail_cells (Rat.cast_nonneg.mpr hρ) h (fun c hc => hCaps c hc v) hL hU (by omega)
  have hf : (ρ : ℝ)*(1+1/(e.last : ℝ)) ≤ (e.tail : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hFee
    push_cast at h
    exact h
  exact (sparseReal_tail hZ (Rat.cast_nonneg.mpr hρ) hc u hY).trans
    (mul_le_mul_of_nonneg_left hf ((Nat.cast_nonneg _).trans hY))

end Legendre.P2.Smooth.Wheel
