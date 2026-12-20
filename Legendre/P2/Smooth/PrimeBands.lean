import Legendre.P2.Smooth.Arithmetic
import Legendre.P2.Greaves.Ledger
import Legendre.P2.Primes.Finite
import Legendre.P2.Interval.Log

/-! Finite reciprocal and odd-product bounds. Between consecutive certificate
endpoints the underlying prime sums and products are bounded by monotonicity. -/

namespace Legendre.P2.Smooth

open Finset Greaves Primes _root_.Legendre.P2.Interval
noncomputable section

def reciprocalPrefix (x : ℝ) : ℝ := ∑ p ∈ primesBelow x, (p : ℝ)⁻¹

def oddDensity (x : ℝ) : ℝ := ∏ p ∈ primesIn 3 x, (1 - (p : ℝ)⁻¹)

private theorem reciprocal_mono : Monotone reciprocalPrefix := by
  intro x y h
  unfold reciprocalPrefix
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp, hp0, hpx⟩ := mem_primesIn.mp hp
    exact mem_primesIn.mpr ⟨hp, hp0, hpx.trans_le h⟩
  · intros
    positivity

private theorem oddDensity_anti : Antitone oddDensity := by
  intro x y h
  unfold oddDensity
  apply prod_le_prod_of_subset_of_le_one₀
  · intro p hp
    obtain ⟨hp, hp0, hpx⟩ := mem_primesIn.mp hp
    exact mem_primesIn.mpr ⟨hp, hp0, hpx.trans_le h⟩
  · intro p hp
    have h3 := (mem_primesIn.mp hp).2.1
    have hp : 0 < (p : ℝ) := by linarith
    rw [sub_nonneg, inv_le_one₀ hp]
    linarith
  · intros
    exact sub_le_self _ (by positivity)

abbrev primeScale : ℕ := 10^12

structure PrimeState where
  edge : ℕ
  recip : ℕ
  density : ℕ
  deriving DecidableEq

/-- The accumulator rounds down both coordinates. -/
def PrimeState.Valid (s : PrimeState) : Prop :=
  (scaled s.recip : ℝ) ≤ reciprocalPrefix s.edge ∧
  reciprocalPrefix s.edge ≤ (scaled (s.recip + s.edge) : ℝ) ∧
  (scaled s.density : ℝ) ≤ oddDensity s.edge

def PrimeState.advance (s : PrimeState) (k mask : ℕ) : PrimeState :=
  let p := s.edge
  let prime := blockPrime k mask p
  ⟨p+1, s.recip + (if prime then primeScale / p else 0),
    if 2 < p ∧ prime = true then s.density * (p-1) / p else s.density⟩

def primeBlock (k mask : ℕ) : ℕ → PrimeState → PrimeState
  | 0, s => s
  | j+1, s => primeBlock k mask j (s.advance k mask)

private theorem primesIn_succ (a : ℝ) (n : ℕ) :
    primesIn a ((n+1 : ℕ) : ℝ) =
      if n.Prime ∧ a ≤ (n : ℝ) then insert n (primesIn a n) else primesIn a n := by
  ext p
  by_cases h : n.Prime ∧ a ≤ (n : ℝ)
  · rw [ite_eq_left h, mem_insert, mem_primesIn, mem_primesIn]
    have hcast : (p : ℝ) < ((n+1 : ℕ) : ℝ) ↔ p < n+1 := by exact_mod_cast Iff.rfl
    have hc : (p : ℝ) < (n : ℝ) ↔ p < n := by exact_mod_cast Iff.rfl
    rw [hcast, hc]
    constructor
    · intro hp
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hp.2.2) with he | hl
      · exact Or.inl he
      · exact Or.inr ⟨hp.1, hp.2.1, hl⟩
    · rintro (rfl | hp)
      · exact ⟨h.1, h.2, by omega⟩
      · exact ⟨hp.1, hp.2.1, by omega⟩
  · rw [ite_eq_right h, mem_primesIn, mem_primesIn]
    have hcast : (p : ℝ) < ((n+1 : ℕ) : ℝ) ↔ p < n+1 := by exact_mod_cast Iff.rfl
    have hc : (p : ℝ) < (n : ℝ) ↔ p < n := by exact_mod_cast Iff.rfl
    rw [hcast, hc]
    constructor
    · intro hp
      refine ⟨hp.1, hp.2.1, ?_⟩
      by_contra hn
      have he : p = n := by omega
      subst p
      exact h ⟨hp.1, hp.2.1⟩
    · intro hp
      exact ⟨hp.1, hp.2.1, by omega⟩

private theorem advance_valid {s : PrimeState} (hs : s.Valid)
    {k : ℕ} (hk : 1 ≤ k) (hedge : s.edge ≤ k^2) :
    (s.advance k (divisorMask k)).Valid := by
  have hclass := blockPrime_correct hk hedge
  have hrec : reciprocalPrefix ((s.edge+1 : ℕ) : ℝ) =
      reciprocalPrefix s.edge + if s.edge.Prime then (s.edge : ℝ)⁻¹ else 0 := by
    unfold reciprocalPrefix primesBelow
    rw [primesIn_succ]
    by_cases h : s.edge.Prime
    · simp only [h, Nat.cast_nonneg, and_true, ite_true]
      rw [sum_insert (fun hm => lt_irrefl _ (mem_primesIn.mp hm).2.2)]
      ring
    · simp [h]
  have hdens : oddDensity ((s.edge+1 : ℕ) : ℝ) =
      oddDensity s.edge *
        if 2 < s.edge ∧ s.edge.Prime then (1 - (s.edge : ℝ)⁻¹) else 1 := by
    unfold oddDensity
    rw [primesIn_succ]
    have he : (3 : ℝ) ≤ (s.edge : ℝ) ↔ 2 < s.edge := by
      have h : (3 : ℝ) ≤ (s.edge : ℝ) ↔ 3 ≤ s.edge := by exact_mod_cast Iff.rfl
      exact h.trans (by omega)
    have hcom : s.edge.Prime ∧ 2 < s.edge ↔ 2 < s.edge ∧ s.edge.Prime := and_comm
    simp only [he, hcom]
    split
    · rw [prod_insert (fun hm => lt_irrefl _ (mem_primesIn.mp hm).2.2), mul_comm]
    · rw [mul_one]
  unfold PrimeState.Valid PrimeState.advance
  dsimp only
  rw [hrec, hdens]
  simp only [hclass]
  have hadd (u v : ℕ) : (scaled (u+v) : ℝ) = (scaled u : ℝ) + (scaled v : ℝ) := by
    simp [scaled, add_div]
  simp only [hadd]
  have hone : (scaled 1 : ℝ) = 1 / primeScale := by norm_num [scaled, scale, primeScale]
  rw [hone]
  have hrecUp := hs.2.1
  rw [hadd] at hrecUp
  refine ⟨?_, ?_, ?_⟩
  · apply add_le_add hs.1
    split
    · rename_i hp
      have hdiv := Nat.div_mul_le_self primeScale s.edge
      unfold scaled
      push_cast
      have hp' : 0 < (s.edge : ℝ) := by exact_mod_cast hp.pos
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hp', one_mul]
      exact_mod_cast hdiv
    · simp [scaled]
  · split
    · rename_i hp
      have hp' : 0 < (s.edge : ℝ) := by exact_mod_cast hp.pos
      have hdiv : primeScale ≤ (primeScale / s.edge + 1) * s.edge := by
        have hm := Nat.mod_lt primeScale hp.pos
        have he := Nat.div_add_mod primeScale s.edge
        nlinarith
      have hbound : (s.edge : ℝ)⁻¹ ≤ (scaled (primeScale / s.edge) : ℝ) + 1/primeScale := by
        unfold scaled
        push_cast
        rw [← add_div, inv_eq_one_div, div_le_div_iff₀ hp' (by positivity)]
        exact_mod_cast hdiv
      linarith only [hrecUp, hbound]
    · have hzero : (scaled 0 : ℝ) = 0 := by norm_num [scaled]
      simp only [hzero, add_zero]
      linarith only [hrecUp, show (0 : ℝ) ≤ 1 / primeScale by positivity]
  · split
    · rename_i hp
      have he : 1 ≤ s.edge := by omega
      have hp' : 0 < (s.edge : ℝ) := by exact_mod_cast hp.2.pos
      have he' : 1 ≤ (s.edge : ℝ) := by exact_mod_cast he
      have hx : (1 - (s.edge : ℝ)⁻¹) = ((s.edge : ℝ)-1) / s.edge := by
        field_simp [hp'.ne']
      rw [hx]
      apply le_trans _ (mul_le_mul_of_nonneg_right hs.2.2 (by positivity : 0 ≤ ((s.edge : ℝ)-1)/s.edge))
      have hd := Nat.div_mul_le_self (s.density * (s.edge-1)) s.edge
      unfold scaled
      push_cast
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity)
        (by positivity)]
      have hd' : (↑(s.density * (s.edge - 1) / s.edge) : ℝ) * s.edge ≤
          (s.density : ℝ) * ((s.edge : ℝ) - 1) := by
        simpa only [Nat.cast_mul, Nat.cast_sub he, Nat.cast_one] using
          (show ((s.density * (s.edge-1) / s.edge * s.edge : ℕ) : ℝ) ≤
            ((s.density * (s.edge-1) : ℕ) : ℝ) from by exact_mod_cast hd)
      nlinarith only [mul_le_mul_of_nonneg_right hd' (show (0 : ℝ) ≤ scale by positivity)]
    · simpa using hs.2.2

private theorem primeBlock_valid {s : PrimeState} (hs : s.Valid) {k j : ℕ}
    (hk : 1 ≤ k) (h : s.edge + j ≤ k^2+1) :
    (primeBlock k (divisorMask k) j s).Valid := by
  induction j generalizing s with
  | zero => exact hs
  | succ j ih =>
    apply ih (advance_valid hs hk (by omega))
    change s.edge + 1 + j ≤ k^2 + 1
    omega

private def logNat (n : ℕ) : Box :=
  (logBox 10 (Box.point n)).getD ⟨0,0⟩

private def logLogNat (n : ℕ) : Box :=
  (logBox 10 (logNat n)).getD ⟨0,0⟩

private theorem logNat_mem {n : ℕ} (hn : 0 < n) :
    Real.log n ∈ logNat n := by
  have hpos : (0 : ℚ) < n := by exact_mod_cast hn
  unfold logNat
  cases h : logBox 10 (Box.point (n : ℚ)) with
  | none => simp [logBox, Box.point, hpos] at h
  | some box => exact logBox_sound (Box.point_sound _) h

private theorem logLogNat_mem {n : ℕ} (hn : 61 ≤ n) (h : 0 < (logNat n).lo) :
    Real.log (Real.log n) ∈ logLogNat n := by
  unfold logLogNat
  cases he : logBox 10 (logNat n) with
  | none => simp [logBox, h] at he
  | some box => exact logBox_sound (logNat_mem (by omega)) he

def bandError (x : ℝ) : ℝ :=
  if 1024 ≤ x then 6/1000 else if 512 ≤ x then 9/1000 else
    if 193 ≤ x then 21/1000 else 39/1000

private def bandErrorRat (lo : ℕ) : ℚ :=
  if 1024 ≤ lo then 6/1000 else if 512 ≤ lo then 9/1000 else
    if 193 ≤ lo then 21/1000 else 39/1000

private def nextBand (lo : ℕ) : ℕ :=
  if 1024 ≤ lo then 65536 else if 512 ≤ lo then 1024 else
    if 193 ≤ lo then 512 else 193

/-- A fixed rational center close to the strict reciprocal discrepancy at 65536. -/
def markCenter : ℚ := 2617482/10^7

def PrimeState.Ready (s t : PrimeState) : Prop :=
  ∀ x : ℝ, (s.edge : ℝ) ≤ x → x < (t.edge : ℝ) →
    (61 ≤ x → |reciprocalPrefix x - Real.log (Real.log x) - markCenter| ≤ bandError x) ∧
    (821 ≤ x → (1.1154 : ℝ) ≤ Real.log x * oddDensity x)

def PrimeState.check (s t : PrimeState) : Bool :=
  let l := logNat s.edge
  let r := logNat t.edge
  let ll := logLogNat s.edge
  let rr := logLogNat t.edge
  decide (s.edge < t.edge ∧ t.edge ≤ 65536 ∧
    (s.edge < 61 → t.edge ≤ 61) ∧ (s.edge < 821 → t.edge ≤ 821) ∧
    (61 ≤ s.edge → t.edge ≤ nextBand s.edge ∧ 0 < l.lo ∧ 0 < r.lo ∧
      markCenter - bandErrorRat s.edge ≤ scaled s.recip - rr.hi ∧
      scaled (t.recip + t.edge) - ll.lo ≤ markCenter + bandErrorRat s.edge) ∧
    (821 ≤ s.edge → (1.1154 : ℚ) ≤ l.lo * scaled t.density)) &&
    decide (primeBlock 256 (divisorMask 256) (t.edge - s.edge) s = t)


private theorem bandError_fixed {s t : PrimeState} {x : ℝ}
    (hx : (s.edge : ℝ) ≤ x) (hy : x < (t.edge : ℝ)) (ht : t.edge ≤ nextBand s.edge) :
    bandError x = (bandErrorRat s.edge : ℝ) := by
  by_cases hn : 1024 ≤ s.edge
  · have hn' : (1024 : ℝ) ≤ (s.edge : ℝ) := by exact_mod_cast hn
    simp [bandError, bandErrorRat, hn, hn'.trans hx]
  by_cases hm : 512 ≤ s.edge
  · simp [nextBand, hn, hm] at ht
    have ht' : (t.edge : ℝ) ≤ 1024 := by exact_mod_cast ht
    have hm' : (512 : ℝ) ≤ (s.edge : ℝ) := by exact_mod_cast hm
    simp [bandError, bandErrorRat, hn, hm, not_le_of_gt (hy.trans_le ht'), hm'.trans hx]
  by_cases hl : 193 ≤ s.edge
  · simp [nextBand, hn, hm, hl] at ht
    have ht' : (t.edge : ℝ) ≤ 512 := by exact_mod_cast ht
    have hl' : (193 : ℝ) ≤ (s.edge : ℝ) := by exact_mod_cast hl
    have hu : x < 1024 := hy.trans_le (ht'.trans (by norm_num))
    simp [bandError, bandErrorRat, hn, hm, hl, not_le_of_gt hu,
      not_le_of_gt (hy.trans_le ht'), hl'.trans hx]
  · simp [nextBand, hn, hm, hl] at ht
    have ht' : (t.edge : ℝ) ≤ 193 := by exact_mod_cast ht
    have h1 : x < 1024 := hy.trans_le (ht'.trans (by norm_num))
    have h2 : x < 512 := hy.trans_le (ht'.trans (by norm_num))
    simp [bandError, bandErrorRat, hn, hm, hl, not_le_of_gt h1,
      not_le_of_gt h2, not_le_of_gt (hy.trans_le ht')]

private theorem PrimeState.check_sound {s t : PrimeState} (h : s.check t = true) (hs : s.Valid) :
    t.Valid ∧ s.Ready t := by
  simp only [PrimeState.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hhi, h61, h821, hb, hd⟩, he⟩ := h
  have ht : t.Valid := he ▸ primeBlock_valid hs (by norm_num) (by omega)
  refine ⟨ht, ?_⟩
  intro x hx hy
  constructor
  · intro hx61
    have hl : 61 ≤ s.edge := by
      by_contra! hh
      have ht' : (t.edge : ℝ) ≤ 61 := by exact_mod_cast h61 hh
      linarith
    obtain ⟨hn, hlp, hrp, hmin, hmax⟩ := hb hl
    have hl' : (61 : ℝ) ≤ s.edge := by exact_mod_cast hl
    have ht' : (61 : ℝ) ≤ t.edge := by exact_mod_cast hl.trans hlo.le
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogl : 0 < Real.log (s.edge : ℝ) := Real.log_pos (by linarith)
    have hlogu := (logLogNat_mem (hl.trans hlo.le) hrp).2
    have hlogd := (logLogNat_mem hl hlp).1
    have hm := hlogd.trans (Real.log_le_log hlogl (Real.log_le_log (by linarith) hx))
    have hM := (Real.log_le_log hlogx (Real.log_le_log (by linarith) hy.le)).trans hlogu
    have hS := hs.1.trans (reciprocal_mono hx)
    have hT := (reciprocal_mono hy.le).trans ht.2.1
    have hmin' : (markCenter : ℝ) - (bandErrorRat s.edge : ℝ) ≤
        (scaled s.recip : ℝ) - ((logLogNat t.edge).hi : ℝ) := by exact_mod_cast hmin
    have hmax' : (scaled (t.recip + t.edge) : ℝ) - ((logLogNat s.edge).lo : ℝ) ≤
        (markCenter : ℝ) + (bandErrorRat s.edge : ℝ) := by exact_mod_cast hmax
    rw [bandError_fixed hx hy hn, abs_le]
    constructor <;> linarith
  · intro hx821
    have hl : 821 ≤ s.edge := by
      by_contra! hh
      have ht' : (t.edge : ℝ) ≤ 821 := by exact_mod_cast h821 hh
      linarith
    have hl' : (821 : ℝ) ≤ s.edge := by exact_mod_cast hl
    have hlog := (logNat_mem (show 0 < s.edge by omega)).1.trans (Real.log_le_log (by linarith) hx)
    have hd' : (1.1154 : ℝ) ≤ ((logNat s.edge).lo : ℝ) * (scaled t.density : ℝ) := by
      have hh := Rat.cast_le (K := ℝ) |>.mpr (hd hl)
      norm_num at hh ⊢
      exact hh
    have hpr := ht.2.2.trans (oddDensity_anti hy.le)
    have hscaled : (0 : ℝ) ≤ (scaled t.density : ℝ) := by unfold scaled; positivity
    exact hd'.trans (mul_le_mul hlog hpr hscaled (Real.log_nonneg (by linarith)))

def primeScan (finish : PrimeState) : PrimeState → List PrimeState → Bool
  | s, [] => decide (s = finish)
  | s, t :: ts => s.check t && primeScan finish t ts

theorem primeScan_sound {s t : PrimeState} {rows : List PrimeState}
    (h : primeScan t s rows = true) (hs : s.Valid) : t.Valid ∧ s.Ready t := by
  induction rows generalizing s with
  | nil =>
    have he : s = t := of_decide_eq_true h
    subst t
    exact ⟨hs, fun _ hx hy => False.elim (hy.not_ge hx)⟩
  | cons next rows ih =>
    simp only [primeScan, Bool.and_eq_true] at h
    obtain ⟨hn, hfirst⟩ := PrimeState.check_sound h.1 hs
    obtain ⟨ht, hrest⟩ := ih h.2 hn
    refine ⟨ht, fun x hx hy => ?_⟩
    by_cases h : x < (next.edge : ℝ)
    · exact hfirst x hx h
    · exact hrest x (not_lt.mp h) hy

theorem PrimeState.Ready.trans {s t u : PrimeState} (h : s.Ready t) (h' : t.Ready u) :
    s.Ready u := by
  intro x hx hy
  by_cases hxt : x < (t.edge : ℝ)
  · exact h x hx hxt
  · exact h' x (not_lt.mp hxt) hy

theorem primeStart : (⟨0, 0, primeScale⟩ : PrimeState).Valid := by
  have hempty (a : ℝ) : primesIn a 0 = ∅ := by
    ext p
    simp only [mem_primesIn, notMem_empty, iff_false]
    exact fun h => (not_lt_of_ge (Nat.cast_nonneg p)) h.2.2
  simp [PrimeState.Valid, oddDensity, reciprocalPrefix, primesBelow, hempty, scaled, primeScale, scale]

end
end Legendre.P2.Smooth
