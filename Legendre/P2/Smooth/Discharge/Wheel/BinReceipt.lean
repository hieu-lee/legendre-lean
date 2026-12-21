import Legendre.P2.Smooth.Discharge.Wheel.LogBins
import Legendre.P2.Interval.Expr

namespace Legendre.P2.Smooth.Wheel

open _root_.Legendre.P2.Interval

structure BinParameters where
  lo : ℕ
  hi : ℕ
  tau : ℚ
  delta : ℚ
  offsetLo : ℚ
  offsetHi : ℚ

structure BinRow where
  index : ℕ
  edgeHi : ℚ
  lo : ℕ
  hi : ℕ
  price : ℕ

def BinParameters.checkOffset (P : BinParameters) : Bool :=
  let value : Expr := .lit (2*(1-P.delta))
  Expr.checkLT 80 24 (fun _ => Box.point 0) (.exp (.lit P.offsetLo)) value &&
    Expr.checkLT 80 24 (fun _ => Box.point 0) value (.exp (.lit P.offsetHi))

theorem BinParameters.offset_bounds {P : BinParameters} (h : P.checkOffset = true)
    (hδ : P.delta < 1) :
    (P.offsetLo : ℝ) ≤ Real.log (2*(1-(P.delta : ℝ))) ∧
      Real.log (2*(1-(P.delta : ℝ))) ≤ P.offsetHi := by
  simp only [checkOffset, Bool.and_eq_true] at h
  have ha : Real.exp (P.offsetLo : ℝ) < 2*(1-(P.delta : ℝ)) := by
    simpa [Expr.denote] using Expr.closedLT 80 24 _ _ h.1
  have hb : 2*(1-(P.delta : ℝ)) < Real.exp (P.offsetHi : ℝ) := by
    simpa [Expr.denote] using Expr.closedLT 80 24 _ _ h.2
  have hp : 0 < 2*(1-(P.delta : ℝ)) := by
    have hd : (P.delta : ℝ) < 1 := by exact_mod_cast hδ
    exact mul_pos (by norm_num) (sub_pos.mpr hd)
  exact ⟨(Real.le_log_iff_exp_le hp).mpr ha.le, (Real.log_le_iff_le_exp hp).mpr hb.le⟩

def BinRow.slope (P : BinParameters) (r : BinRow) : ℚ := 1/2-P.tau*r.edgeHi

def quote (A : Array ℕ) (j : ℕ) : ℚ := (A[j]?.getD 0 : ℚ)/10^10

/-- Walk the list of table entries in lockstep with the bin index `j`, checking
`c1 * max(0, (j+1)*ov - 64*ou) * A_j ≤ c2` for every bin `j < endBin`.
Entries beyond the end of the table count as zero. Everything here is
natural-number arithmetic, one list cell per bin. -/
def scanBins (c1 c2 ou ov endBin : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, a :: L =>
    decide (endBin ≤ j) ||
      (decide (c1 * ((j+1)*ov - 64*ou) * a ≤ c2) && scanBins c1 c2 ou ov endBin (j+1) L)

theorem scanBins_sound {c1 c2 ou ov endBin : ℕ} (L : List ℕ) :
    ∀ j : ℕ, scanBins c1 c2 ou ov endBin j L = true →
      ∀ i : ℕ, j + i < endBin → c1 * ((j+i+1)*ov - 64*ou) * (L[i]?.getD 0) ≤ c2 := by
  induction L with
  | nil =>
    intro j _ i _
    simp
  | cons a L ih =>
    intro j h i hi
    simp only [scanBins, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact absurd h (by omega)
    · cases i with
      | zero => simpa using h1
      | succ i =>
        have h3 := ih (j+1) h2 i (by omega)
        have e : j + 1 + i = j + (i+1) := by omega
        rw [e] at h3
        simpa using h3

theorem rat_eq_natDiv {q : ℚ} (h : 0 ≤ q) : q = (q.num.toNat : ℚ)/q.den := by
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr h
  have h1 : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  rw [h1, Rat.num_div_den]

/-- Cross-multiplied form of one bin inequality. The truncated subtraction only
enlarges the left side when `(j+1)/64 < ou/ov`. -/
theorem bin_core {tau o s : ℚ} {tn td ou ov sn sd j a price : ℕ}
    (htd : 0 < td) (hov : 0 < ov) (hsn : 0 < sn) (hsd : 0 < sd)
    (ht : tau = (tn : ℚ)/td) (ho : o = (ou : ℚ)/ov) (hs : s = (sn : ℚ)/sd)
    (h : tn*sd*100 * ((j+1)*ov - 64*ou) * a ≤ price*(td*64*ov*sn)) :
    tau*(((j+1 : ℕ) : ℚ)/64-o)/s*((a : ℚ)/10^10) ≤ (price : ℚ)/10^12 := by
  subst ht ho hs
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (j+1)*ov - 64*ou := ⟨_, rfl⟩
  rw [← hm] at h
  have h1 : (j+1)*ov ≤ m + 64*ou := by omega
  have h1' : ((j+1 : ℕ) : ℚ)*ov ≤ m + 64*ou := by exact_mod_cast h1
  have htdq : (0 : ℚ) < td := Nat.cast_pos.mpr htd
  have hovq : (0 : ℚ) < ov := Nat.cast_pos.mpr hov
  have hsnq : (0 : ℚ) < sn := Nat.cast_pos.mpr hsn
  have hsdq : (0 : ℚ) < sd := Nat.cast_pos.mpr hsd
  have hx : ((j+1 : ℕ) : ℚ)/64 - (ou : ℚ)/ov ≤ (m : ℚ)/(64*ov) := by
    rw [div_sub_div _ _ (by norm_num : (64 : ℚ) ≠ 0) hovq.ne']
    exact div_le_div_of_nonneg_right (by linarith [h1']) (by positivity)
  have hτ : (0 : ℚ) ≤ (tn : ℚ)/td := by positivity
  have hs0 : (0 : ℚ) < (sn : ℚ)/sd := div_pos hsnq hsdq
  have hq : (0 : ℚ) ≤ (a : ℚ)/10^10 := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hτ) hs0.le) hq) ?_
  have e : (tn : ℚ)/td * ((m : ℚ)/(64*ov)) / ((sn : ℚ)/sd) * ((a : ℚ)/10^10) =
      ((tn : ℚ)*m*sd*a) / ((td : ℚ)*(64*ov)*sn*10^10) := by
    have := htdq.ne'
    have := hovq.ne'
    have := hsnq.ne'
    have := hsdq.ne'
    field_simp
  refine (le_of_eq e).trans ?_
  have hden : (0 : ℚ) < (td : ℚ)*(64*ov)*sn*10^10 :=
    mul_pos (mul_pos (mul_pos htdq (mul_pos (by norm_num) hovq)) hsnq) (by norm_num)
  rw [div_le_div_iff₀ hden (by norm_num)]
  have h' : (tn : ℚ)*sd*100*m*a ≤ price*(td*64*ov*sn) := by exact_mod_cast h
  nlinarith [h']

/-- The bins `r.lo ≤ j < min r.hi lastBin`, checked in natural numbers. The
slope, `tau` and `offsetLo` are split into numerator and denominator once per row;
`tau` and `offsetLo` must be nonnegative, and the slope is positive by the
caller's first conjunct. -/
def BinRow.scanOK (P : BinParameters) (A : Array ℕ) (r : BinRow) : Bool :=
  decide (0 ≤ P.tau ∧ 0 ≤ P.offsetLo) &&
    scanBins (P.tau.num.toNat * (r.slope P).den * 100)
      (r.price * (P.tau.den * 64 * P.offsetLo.den * (r.slope P).num.toNat))
      P.offsetLo.num.toNat P.offsetLo.den (min r.hi lastBin) r.lo (A.toList.drop r.lo)

theorem quote_drop (A : Array ℕ) (lo i : ℕ) :
    quote A (lo+i) = (((A.toList.drop lo)[i]?.getD 0 : ℕ) : ℚ)/10^10 := by
  simp [quote, List.getElem?_drop]

theorem BinRow.scanOK_sound {P : BinParameters} {A : Array ℕ} {r : BinRow}
    (hs : 0 < r.slope P) (h : r.scanOK P A = true) :
    ∀ j : ℕ, r.lo ≤ j → j < r.hi → j < lastBin →
      P.tau*(((j+1 : ℕ) : ℚ)/64-P.offsetLo)/r.slope P*quote A j ≤ (r.price : ℚ)/10^12 := by
  simp only [scanOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨htau, hoff⟩, hscan⟩ := h
  intro j hlo hhi hlast
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hlo
  have hc := scanBins_sound _ _ hscan i (lt_min hhi hlast)
  have hsn : 0 < (r.slope P).num.toNat := by
    have := Rat.num_pos.mpr hs
    omega
  rw [quote_drop]
  exact bin_core P.tau.den_pos P.offsetLo.den_pos hsn (r.slope P).den_pos
    (rat_eq_natDiv htau) (rat_eq_natDiv hoff) (rat_eq_natDiv hs.le) hc

def BinRow.check (P : BinParameters) (A : Array ℕ) (r : BinRow) : Bool :=
  let s := r.slope P
  let top : ℚ := (r.price : ℚ)/10^12
  decide (0 < s ∧ 0 < r.lo ∧ (r.lo : ℚ) ≤ 64*(P.offsetLo+s*P.lo) ∧
      64*(P.offsetHi+s*P.hi) < (r.hi : ℚ)) &&
    (decide (P.tau*P.hi*quote A (min r.lo lastBin) ≤ top) ||
      (r.scanOK P A &&
        decide (lastBin < r.hi → P.tau*P.hi*quote A lastBin ≤ top)))

/-- Arithmetic wheel readout, including every intervening bin and the
last quote beyond saturation. This remains separate from the proof
that the table entries bound actual translated rough counts. -/
theorem BinRow.check_sound {P : BinParameters} {A : Array ℕ} {r : BinRow}
    (h : r.check P A = true) :
    let s := r.slope P
    let top : ℚ := (r.price : ℚ)/10^12
    0 < s ∧ 0 < r.lo ∧ (r.lo : ℚ) ≤ 64*(P.offsetLo+s*P.lo) ∧
      64*(P.offsetHi+s*P.hi) < (r.hi : ℚ) ∧
      (P.tau*P.hi*quote A (min r.lo lastBin) ≤ top ∨
        (∀ j : ℕ, r.lo ≤ j → j < r.hi → j < lastBin →
          P.tau*(((j+1 : ℕ) : ℚ)/64-P.offsetLo)/s*quote A j ≤ top) ∧
        (lastBin < r.hi → P.tau*P.hi*quote A lastBin ≤ top)) := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hs,hl,hlo,hhi⟩, hprice⟩ := h
  refine ⟨hs,hl,hlo,hhi,?_⟩
  rcases hprice with hSimple | ⟨hBins,hTail⟩
  · exact Or.inl hSimple
  · exact Or.inr ⟨scanOK_sound hs hBins,hTail⟩

end Legendre.P2.Smooth.Wheel
