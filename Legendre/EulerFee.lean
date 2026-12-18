import Legendre.EulerFeeData
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A fee for one prime at a time

The sieve removes the largest prime p of the mask and charges the child the
Euler scale after p is removed. Its precision then rises by the factor
ρ = p/(p−1) on both sides. Store Ψ = w·E on unit cells, where w is the
weight below. If Ψ falls on every cell at least as fast as w rises times the
opposite fee 320 cells (one unit of u) earlier, then every step obeys

  ρ·E(σ') + (ρ−1)·E_opp(σ' − 320 − 1/128) ≤ E(σ)  whenever ρ·w(σ) ≤ w(σ').

The weight is the precision itself up to the cap 1920 and grows by the factor
1921/1920 per unit beyond it. The lower fee is 1 below 640. The knots are
checked cell by cell in the kernel through 3200 (the table ends at 2880)
and symbolically beyond.
-/

namespace Legendre.EulerSieve

def capM : ℕ := 1920
def topN : ℕ := 2880
def scaleS : ℕ := 10^12
def scaleW : ℕ := 10^6

/-- The weight at n+1 from the weight at n. -/
def wstep (n w : ℕ) : ℕ :=
  if n + 1 ≤ capM then (n+1)*scaleW else (w*(capM+1) + (capM-1))/capM

def wnat : ℕ → ℕ
  | 0 => 0
  | n+1 => wstep n (wnat n)

def knot (neg : Bool) (n : ℕ) : ℕ := (if neg then minusKnots else plusKnots).getD n 0

/-! ## Kernel checks along the tables -/

/-- Upper cells whose child lower fee is 1. -/
def walkA : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | f+1, n, w, x0 :: x1 :: r =>
      x1 + (wstep n w - w)*scaleS ≤ x0 && walkA f (n+1) (wstep n w) (x1 :: r)
  | _+1, _, _, _ => false

/-- The cell inequality for a parent with knots x0,x1 at n,n+1 and child knots
y0,y1 at m−1,m, where m = n−320. With `cap`, the child fee is clipped at 1. -/
def cellB (cap : Bool) (dw wa wb x0 x1 y0 y1 : ℕ) : Bool :=
  let B := wa + 127*wb
  let A := y0 + 127*y1
  x1*B + dw*(if cap then min (scaleS*B) A else A) ≤ x0*B

/-- Lower cells from 640 on, and upper cells from 961 on. The first cursor
starts at index n−321, the second at index n. -/
def walkB : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => true
  | f+1, n, w, wa, p0 :: p1 :: pr, q0 :: q1 :: qr, x0 :: x1 :: xr, y0 :: y1 :: yr =>
      let wb := wstep (n-321) wa
      let dw := wstep n w - w
      cellB false dw wa wb y0 y1 p0 p1 &&
      (decide (n ≤ 960) || cellB true dw wa wb x0 x1 q0 q1) &&
      walkB f (n+1) (wstep n w) wb (p1 :: pr) (q1 :: qr) (x1 :: xr) (y1 :: yr)
  | _+1, _, _, _, _, _, _, _ => false

set_option maxRecDepth 100000 in
theorem walkA_ok : walkA 961 0 0 plusKnots = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem walkB_ok : walkB (topN-640) 640 (wnat 640) (wnat 319) (plusKnots.drop 319)
    (minusKnots.drop 319) (plusKnots.drop 640) (minusKnots.drop 640) = true := by
  decide +kernel


/-! ## Indexed form of the kernel checks -/

theorem plus_length : plusKnots.length = topN + 1 := by decide +kernel
theorem minus_length : minusKnots.length = topN + 1 := by decide +kernel

theorem drop_cons {l : List ℕ} {i : ℕ} (h : i < l.length) :
    l.drop i = l.getD i 0 :: l.drop (i+1) := by
  rw [List.drop_eq_getElem_cons h]
  simp [List.getD, List.getElem?_eq_getElem h]

theorem walkA_spec : ∀ f n, walkA f n (wnat n) (plusKnots.drop n) = true →
    ∀ j < f, n + j + 1 ≤ topN →
      knot false (n+j+1) + (wnat (n+j+1) - wnat (n+j))*scaleS ≤ knot false (n+j) := by
  intro f
  induction f with
  | zero => intro n _ j hj; omega
  | succ f ih =>
    intro n h j hj hn
    have h0 : n < plusKnots.length := by rw [plus_length]; omega
    have h1 : n+1 < plusKnots.length := by rw [plus_length]; omega
    rw [drop_cons h0, drop_cons h1] at h
    simp only [walkA, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases j with _ | j
    · simpa [knot, wnat] using h.1
    · have hrec : walkA f (n+1) (wnat (n+1)) (plusKnots.drop (n+1)) = true := by
        rw [drop_cons h1]; exact h.2
      have := ih (n+1) hrec j (by omega) (by omega)
      simpa [show n + (j+1) = n+1+j by omega] using this

theorem walkB_spec : ∀ f n, 321 ≤ n → walkB f n (wnat n) (wnat (n-321))
    (plusKnots.drop (n-321)) (minusKnots.drop (n-321)) (plusKnots.drop n)
    (minusKnots.drop n) = true →
    ∀ j < f, n + j + 1 ≤ topN →
      cellB false (wnat (n+j+1) - wnat (n+j)) (wnat (n+j-321)) (wnat (n+j-320))
        (knot true (n+j)) (knot true (n+j+1)) (knot false (n+j-321)) (knot false (n+j-320)) = true ∧
      (n + j ≤ 960 ∨ cellB true (wnat (n+j+1) - wnat (n+j)) (wnat (n+j-321)) (wnat (n+j-320))
        (knot false (n+j)) (knot false (n+j+1)) (knot true (n+j-321)) (knot true (n+j-320)) = true) := by
  intro f
  induction f with
  | zero => intro n _ _ j hj; omega
  | succ f ih =>
    intro n hn h j hj hjn
    have hp0 : n-321 < plusKnots.length := by rw [plus_length]; omega
    have hp1 : n-321+1 < plusKnots.length := by rw [plus_length]; omega
    have hq0 : n-321 < minusKnots.length := by rw [minus_length]; omega
    have hq1 : n-321+1 < minusKnots.length := by rw [minus_length]; omega
    have hx0 : n < plusKnots.length := by rw [plus_length]; omega
    have hx1 : n+1 < plusKnots.length := by rw [plus_length]; omega
    have hy0 : n < minusKnots.length := by rw [minus_length]; omega
    have hy1 : n+1 < minusKnots.length := by rw [minus_length]; omega
    rw [drop_cons hp0, drop_cons hp1, drop_cons hq0, drop_cons hq1, drop_cons hx0,
      drop_cons hx1, drop_cons hy0, drop_cons hy1] at h
    have hw : wstep (n-321) (wnat (n-321)) = wnat (n-320) := by
      rw [show n-320 = n-321+1 by omega]; rfl
    have hw' : wstep n (wnat n) = wnat (n+1) := rfl
    simp only [walkB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hw, hw'] at h
    rcases j with _ | j
    · refine ⟨by simpa [knot, show n-321+1 = n-320 by omega] using h.1.1, ?_⟩
      rcases h.1.2 with h' | h'
      · exact Or.inl (by simpa using h')
      · exact Or.inr (by simpa [knot, show n-321+1 = n-320 by omega] using h')
    · have hrec := h.2
      rw [← drop_cons hp1, ← drop_cons hq1, ← drop_cons hx1, ← drop_cons hy1,
        show n-321+1 = n+1-321 by omega, show n-320 = n+1-321 by omega] at hrec
      have := ih (n+1) (by omega) hrec j (by omega) (by omega)
      simpa [show n + (j+1) = n+1+j by omega] using this


theorem wnat_succ (n : ℕ) : wnat (n+1) = wstep n (wnat n) := rfl
theorem wnat_zero : wnat 0 = 0 := rfl

attribute [irreducible] wnat knot

/-! ## Weights -/

theorem wnat_low : ∀ n, n ≤ capM → wnat n = n * scaleW
  | 0, _ => by simp [wnat_zero]
  | n+1, h => by simp only [wnat_succ, wstep, ite_eq_left h]

theorem wnat_succ_high {n : ℕ} (h : capM ≤ n) :
    wnat (n+1) = (wnat n*(capM+1) + (capM-1))/capM := by
  simp only [wnat_succ, wstep, ite_eq_right (show ¬ n+1 ≤ capM by omega)]

/-- The weight is at least the precision times the weight unit. -/
theorem wnat_ge : ∀ n, n * scaleW ≤ wnat n := by
  intro n
  induction n with
  | zero => simp [wnat_zero]
  | succ n ih =>
    by_cases h : n+1 ≤ capM
    · rw [wnat_low _ h]
    · rw [wnat_succ_high (by omega)]
      apply (Nat.le_div_iff_mul_le (by decide : 0 < capM)).mpr
      have hc : capM * scaleW ≤ wnat n := le_trans (Nat.mul_le_mul_right _ (by omega)) ih
      nlinarith

/-- One unit beyond the cap multiplies the weight by at least 1921/1920. -/
theorem wnat_grow {n : ℕ} (h : capM ≤ n) : wnat n * (capM+1) ≤ wnat (n+1) * capM := by
  rw [wnat_succ_high h]
  have := Nat.lt_div_mul_add (a := wnat n*(capM+1) + (capM-1)) (show 0 < capM by decide)
  have hc : (1:ℕ) ≤ capM := by decide
  omega

theorem wnat_mono : Monotone wnat := by
  refine monotone_nat_of_le_succ fun n => ?_
  by_cases h : n+1 ≤ capM
  · rw [wnat_low _ h, wnat_low _ (by omega)]; exact Nat.mul_le_mul_right _ (by omega)
  · have := wnat_grow (n := n) (by omega)
    nlinarith

/-! ## Knots in ℚ -/

def rr : ℚ := (capM+1)/capM
def th : ℚ := 319/320
def lag : ℚ := 320 + 1/128

def wq (n : ℕ) : ℚ := if n ≤ topN then wnat n else wnat topN * rr^(n - topN)

def pq (neg : Bool) (n : ℕ) : ℚ :=
  if n ≤ topN then (knot neg n : ℚ)/scaleS else (knot neg topN : ℚ)/scaleS * (rr*th)^(n - topN)

/-- Linear interpolation of knot values. -/
def lin (f : ℕ → ℚ) (x : ℚ) : ℚ :=
  (1 - (x - ⌊x⌋₊)) * f ⌊x⌋₊ + (x - ⌊x⌋₊) * f (⌊x⌋₊ + 1)

def wQ (x : ℚ) : ℚ := lin wq x
def psi (neg : Bool) (x : ℚ) : ℚ := lin (pq neg) x

/-- The fee at precision x; the lower fee is 1 below 640. -/
def fee : Bool → ℚ → ℚ
  | true, x => if x < 640 then 1 else min 1 (psi true x / wQ x)
  | false, x => psi false x / wQ x

theorem lin_cell (f : ℕ → ℚ) (k : ℕ) {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    lin f (k + t) = (1 - t) * f k + t * f (k+1) := by
  rcases h1.lt_or_eq with h1 | rfl
  · have hf : ⌊(k:ℚ) + t⌋₊ = k := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor <;> linarith
    simp only [lin, hf, add_sub_cancel_left]
  · have hf : ⌊(k:ℚ) + 1⌋₊ = k + 1 := by exact_mod_cast Nat.floor_natCast (k+1)
    simp only [lin, hf]
    push_cast
    ring

theorem lin_nat (f : ℕ → ℚ) (k : ℕ) : lin f k = f k := by
  simpa using lin_cell f k (t := 0) le_rfl zero_le_one


/-! ## Monotonicity of knots and weights -/

theorem knot_top : knot true topN = knot false topN ∧ 0 < knot false topN := by
  constructor <;> decide +kernel

theorem walkA_cell {n : ℕ} (h : n ≤ 960) :
    knot false (n+1) + (wnat (n+1) - wnat n)*scaleS ≤ knot false n := by
  have hT : topN = 2880 := rfl
  have := walkA_spec 961 0 (by rw [wnat_zero]; simpa using walkA_ok) n (by omega) (by omega)
  simpa using this

theorem walkB_cell {n : ℕ} (h : 640 ≤ n) (h' : n < topN) :
    cellB false (wnat (n+1) - wnat n) (wnat (n-321)) (wnat (n-320))
        (knot true n) (knot true (n+1)) (knot false (n-321)) (knot false (n-320)) = true ∧
      (n ≤ 960 ∨ cellB true (wnat (n+1) - wnat n) (wnat (n-321)) (wnat (n-320))
        (knot false n) (knot false (n+1)) (knot true (n-321)) (knot true (n-320)) = true) := by
  have := walkB_spec (topN-640) 640 (by norm_num) walkB_ok (n-640) (by omega) (by omega)
  simpa [show 640 + (n-640) = n by omega] using this

private theorem cellB_le {cap : Bool} {dw wa wb x0 x1 y0 y1 : ℕ} (hb : 0 < wb)
    (h : cellB cap dw wa wb x0 x1 y0 y1 = true) : x1 ≤ x0 := by
  simp only [cellB, decide_eq_true_eq] at h
  have hB : 0 < wa + 127*wb := by omega
  by_contra! hc
  have := Nat.mul_lt_mul_of_pos_right hc hB
  omega

theorem scaleW_pos : 0 < scaleW := by unfold scaleW; norm_num
theorem scaleS_pos : 0 < scaleS := by unfold scaleS; norm_num

attribute [irreducible] scaleS scaleW

theorem wnat_pos {n : ℕ} (h : 1 ≤ n) : 0 < wnat n :=
  lt_of_lt_of_le (Nat.mul_pos h scaleW_pos) (wnat_ge n)

theorem knot_step {neg : Bool} {n : ℕ} (hn : neg = false ∨ 640 ≤ n) (ht : n < topN) :
    knot neg (n+1) ≤ knot neg n := by
  cases neg
  · by_cases h : n ≤ 960
    · exact le_trans (Nat.le_add_right _ _) (walkA_cell h)
    · rcases (walkB_cell (by omega) ht).2 with h' | h'
      · omega
      · exact cellB_le (wnat_pos (by omega)) h'
  · have hn' : 640 ≤ n := hn.resolve_left (by simp)
    exact cellB_le (wnat_pos (by omega)) (walkB_cell hn' ht).1


/-! ## Knots and weights in ℚ -/

theorem rth_lt : rr * th < 1 := by unfold rr th capM; norm_num
theorem rth_pos : 0 < rr * th := by unfold rr th capM; norm_num
theorem rr_ge : 1 ≤ rr := by unfold rr capM; norm_num

theorem knot_ge_top {neg : Bool} : ∀ d n, n + d = topN → (neg = false ∨ 640 ≤ n) →
    knot neg topN ≤ knot neg n := by
  intro d
  induction d with
  | zero => intro n h _; rw [← h]; rfl
  | succ d ih =>
    intro n h hn
    exact (ih (n+1) (by omega) (by rcases hn with h' | h' <;> [left; right] <;> omega)).trans
      (knot_step hn (by omega))

theorem pq_pos {neg : Bool} {n : ℕ} (hn : neg = false ∨ 640 ≤ n) : 0 < pq neg n := by
  have ht := knot_top
  have hs : (0:ℚ) < scaleS := by exact_mod_cast scaleS_pos
  have hk : (0:ℚ) < knot neg topN := by
    cases neg
    · exact_mod_cast ht.2
    · rw [ht.1]; exact_mod_cast ht.2
  unfold pq
  split_ifs with h
  · have := knot_ge_top (neg := neg) (topN - n) n (by omega) hn
    exact div_pos (lt_of_lt_of_le hk (by exact_mod_cast this)) hs
  · exact mul_pos (div_pos hk hs) (pow_pos rth_pos _)

theorem pq_step {neg : Bool} {n : ℕ} (hn : neg = false ∨ 640 ≤ n) :
    pq neg (n+1) ≤ pq neg n := by
  have hs : (0:ℚ) < scaleS := by exact_mod_cast scaleS_pos
  unfold pq
  by_cases h : n < topN
  · rw [ite_eq_left (by omega), ite_eq_left h.le]
    exact div_le_div_of_nonneg_right (by exact_mod_cast knot_step hn h) hs.le
  · rw [ite_eq_right (by omega)]
    have hk : (0:ℚ) ≤ (knot neg topN : ℚ)/scaleS := by positivity
    by_cases he : n = topN
    · subst he
      rw [ite_eq_left le_rfl, show topN + 1 - topN = 1 by omega, pow_one]
      exact mul_le_of_le_one_right hk rth_lt.le
    · rw [ite_eq_right (by omega), show n + 1 - topN = (n - topN) + 1 by omega, pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg rth_pos.le _) rth_lt.le) hk

theorem wq_nat {n : ℕ} (h : n ≤ topN) : wq n = wnat n := by simp [wq, h]

theorem wq_pos {n : ℕ} (h : 1 ≤ n) : 0 < wq n := by
  unfold wq
  split_ifs
  · exact_mod_cast wnat_pos h
  · exact mul_pos (by exact_mod_cast wnat_pos (by decide : 1 ≤ topN)) (pow_pos (by unfold rr capM; norm_num) _)

theorem wq_step (n : ℕ) : wq n ≤ wq (n+1) := by
  have hw : (0:ℚ) ≤ wnat topN := Nat.cast_nonneg _
  have hr : (0:ℚ) ≤ rr := by linarith [rr_ge]
  rcases lt_trichotomy n topN with h | rfl | h
  · rw [wq_nat h.le, wq_nat (by omega)]; exact_mod_cast wnat_mono (Nat.le_succ n)
  · simp only [wq, le_refl, ite_true, show ¬ topN + 1 ≤ topN by omega, ite_false,
      show topN + 1 - topN = 1 by omega, pow_one]
    exact le_mul_of_one_le_right hw rr_ge
  · simp only [wq, show ¬ n ≤ topN by omega, show ¬ n + 1 ≤ topN by omega, ite_false,
      show n+1-topN = (n-topN)+1 by omega, pow_succ]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg hr _) rr_ge) hw

theorem wq_nonneg (n : ℕ) : 0 ≤ wq n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [wq, wnat_zero]
  · exact (wq_pos h).le

/-! ## Cell induction -/

/-- A two-point property that holds inside each unit cell and composes
across adjacent intervals holds on every interval. -/
theorem cell_induction {P : ℚ → ℚ → Prop} (k0 : ℕ)
    (trans : ∀ a b c, (k0:ℚ) ≤ a → a ≤ b → b ≤ c → P a b → P b c → P a c)
    (cell : ∀ k : ℕ, k0 ≤ k → ∀ t1 t2 : ℚ, 0 ≤ t1 → t1 ≤ t2 → t2 ≤ 1 →
      P (k + t1) (k + t2)) :
    ∀ x y, (k0:ℚ) ≤ x → x ≤ y → P x y := by
  suffices h : ∀ d x y, (k0:ℚ) ≤ x → x ≤ y → ⌊y⌋₊ ≤ ⌊x⌋₊ + d → P x y from
    fun x y hx hy => h ⌊y⌋₊ x y hx hy (by omega)
  intro d
  induction d with
  | zero =>
    intro x y hx hy hd
    have h0 : (0:ℚ) ≤ x := le_trans (Nat.cast_nonneg _) hx
    have hk : k0 ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hfx := Nat.floor_le h0
    have hfy := Nat.lt_floor_add_one y
    have heq : ⌊y⌋₊ = ⌊x⌋₊ := le_antisymm (by omega) (Nat.floor_le_floor hy)
    rw [heq] at hfy
    have := cell ⌊x⌋₊ hk (x - ⌊x⌋₊) (y - ⌊x⌋₊) (by linarith) (by linarith) (by linarith)
    simpa using this
  | succ d ih =>
    intro x y hx hy hd
    by_cases hc : ⌊y⌋₊ ≤ ⌊x⌋₊ + d
    · exact ih x y hx hy hc
    have h0 : (0:ℚ) ≤ x := le_trans (Nat.cast_nonneg _) hx
    have hk : k0 ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hfx := Nat.floor_le h0
    have hfx' := Nat.lt_floor_add_one x
    let m : ℕ := ⌊x⌋₊ + 1
    have hmy : (m:ℚ) ≤ y := by
      have : m ≤ ⌊y⌋₊ := by omega
      exact le_trans (by exact_mod_cast this) (Nat.floor_le (by linarith))
    have h1 : P x m := by
      have := cell ⌊x⌋₊ hk (x - ⌊x⌋₊) 1 (by linarith) (by linarith) le_rfl
      simpa [m] using this
    have h2 : P m y := ih m y (by push_cast [m]; linarith) hmy
      (by rw [Nat.floor_natCast]; omega)
    exact trans x m y hx (by push_cast [m]; linarith) hmy h1 h2

/-! ## The fee is decreasing -/

private theorem ratio_cell {a b c d t1 t2 : ℚ} (hab : b ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcd : c ≤ d) (h12 : t1 ≤ t2) (hpos : 0 < (1-t1)*c + t1*d) :
    ((1-t2)*a + t2*b) / ((1-t2)*c + t2*d) ≤ ((1-t1)*a + t1*b) / ((1-t1)*c + t1*d) := by
  have hpos' : 0 < (1-t2)*c + t2*d := by nlinarith
  rw [div_le_div_iff₀ hpos' hpos]
  nlinarith [mul_nonneg (sub_nonneg.2 h12) (add_nonneg (mul_nonneg (le_trans hb hab) (sub_nonneg.2 hcd))
    (mul_nonneg (sub_nonneg.2 hab) hc))]

theorem ratio_anti (neg : Bool) (k0 : ℕ) (hk0 : neg = false ∨ 640 ≤ k0) :
    ∀ x y, (k0:ℚ) ≤ x → x ≤ y → 0 < x → psi neg y / wQ y ≤ psi neg x / wQ x := by
  have := cell_induction (P := fun a b => 0 < a → psi neg b / wQ b ≤ psi neg a / wQ a) k0
    (fun _ _ _ _ hab _ h1 h2 ha => (h2 (lt_of_lt_of_le ha hab)).trans (h1 ha)) ?_
  · exact fun x y hx hy h0 => this x y hx hy h0
  intro k hk t1 t2 h1 h12 h2 hpos
  have hn : neg = false ∨ 640 ≤ k := by rcases hk0 with h | h <;> [left; right] <;> omega
  simp only [psi, wQ, lin_cell _ k h1 (h12.trans h2), lin_cell _ k (h1.trans h12) h2]
  apply ratio_cell (pq_step hn) (pq_pos (by rcases hn with h | h <;> [left; right] <;> omega)).le
    (wq_nonneg k) (wq_step k) h12
  rcases Nat.eq_zero_or_pos k with rfl | hk'
  · have : 0 < t1 := by simpa using hpos
    have h0 : wq 0 = 0 := by simp [wq, wnat_zero]
    have h1' := wq_pos (le_refl 1)
    rw [h0]
    simp only [zero_add]
    nlinarith
  · nlinarith [wq_pos hk', wq_step k, wq_pos (Nat.succ_pos k)]

theorem fee_false_anti {x y : ℚ} (hx : 0 < x) (h : x ≤ y) : fee false y ≤ fee false x :=
  ratio_anti false 0 (Or.inl rfl) x y (by simpa using hx.le) h hx

theorem fee_true_anti {x y : ℚ} (h : x ≤ y) : fee true y ≤ fee true x := by
  simp only [fee]
  by_cases hy : y < 640
  · rw [ite_eq_left hy, ite_eq_left (lt_of_le_of_lt h hy)]
  rw [ite_eq_right hy]
  by_cases hx : x < 640
  · rw [ite_eq_left hx]; exact min_le_left _ _
  rw [ite_eq_right hx]
  exact min_le_min_left _ (ratio_anti true 640 (Or.inr le_rfl) x y (by push_cast; linarith) h
    (by linarith))

theorem fee_anti {neg : Bool} {x y : ℚ} (hx : neg = true ∨ 0 < x) (h : x ≤ y) :
    fee neg y ≤ fee neg x := by
  cases neg
  · exact fee_false_anti (hx.resolve_left (by simp)) h
  · exact fee_true_anti h


/-! ## The cell inequality in ℚ -/

theorem lag_point {n : ℕ} (h : 321 ≤ n) : (n:ℚ) - lag = ((n-321 : ℕ):ℚ) + 127/128 := by
  rw [Nat.cast_sub h]; unfold lag; push_cast; ring

theorem lin_lag (f : ℕ → ℚ) {n : ℕ} (h : 321 ≤ n) :
    lin f ((n:ℚ) - lag) = (f (n-321) + 127 * f (n-320))/128 := by
  rw [lag_point h, lin_cell f (n-321) (by norm_num) (by norm_num),
    show n-321+1 = n-320 by omega]
  ring

/-- The junction cell n = topN + j in integers, for child knots at m−1, m
(m = n − 320) with weights wa, wb and the powers 319^j and 320^(j+1). -/
def junctionCell (wa wb a b p0 p1 q0 q1 : ℕ) : Bool :=
  let B := wa + 127 * wb
  let lhs := knot false topN * a * 1601 * B
  decide (wnat topN * b * (p0 + 127 * p1) ≤ lhs) &&
  decide (wnat topN * b * min (scaleS * B) (q0 + 127 * q1) ≤ lhs)

def walkJ : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | f+1, n, wa, a, b, p0 :: p1 :: pr, q0 :: q1 :: qr =>
      junctionCell wa (wstep n wa) a b p0 p1 q0 q1 &&
      walkJ f (n+1) (wstep n wa) (a*319) (b*320) (p1 :: pr) (q1 :: qr)
  | _+1, _, _, _, _, _, _ => false

set_option maxRecDepth 100000 in
theorem walkJ_ok : walkJ 321 (topN-321) (wnat (topN-321)) 1 320
    (plusKnots.drop (topN-321)) (minusKnots.drop (topN-321)) = true := by decide +kernel

theorem walkJ_spec : ∀ f n a b, walkJ f n (wnat n) a b (plusKnots.drop n) (minusKnots.drop n) = true →
    ∀ j < f, n + j + 1 ≤ topN →
      junctionCell (wnat (n+j)) (wnat (n+j+1)) (a*319^j) (b*320^j) (knot false (n+j))
        (knot false (n+j+1)) (knot true (n+j)) (knot true (n+j+1)) = true := by
  intro f
  induction f with
  | zero => intro n a b _ j hj; omega
  | succ f ih =>
    intro n a b h j hj hjn
    have hp0 : n < plusKnots.length := by rw [plus_length]; omega
    have hp1 : n+1 < plusKnots.length := by rw [plus_length]; omega
    have hq0 : n < minusKnots.length := by rw [minus_length]; omega
    have hq1 : n+1 < minusKnots.length := by rw [minus_length]; omega
    rw [drop_cons hp0, drop_cons hp1, drop_cons hq0, drop_cons hq1] at h
    have hw : wstep n (wnat n) = wnat (n+1) := (wnat_succ n).symm
    simp only [walkJ, Bool.and_eq_true, hw] at h
    rcases j with _ | j
    · simpa [knot] using h.1
    · have hrec := h.2
      rw [← drop_cons hp1, ← drop_cons hq1] at hrec
      have := ih (n+1) (a*319) (b*320) hrec j (by omega) (by omega)
      simpa [show n + (j+1) = n+1+j by omega, pow_succ, mul_assoc, mul_comm, mul_left_comm] using this


theorem wq_tail {n : ℕ} (h : topN ≤ n) : wq n = wnat topN * rr^(n - topN) := by
  unfold wq
  split_ifs with h'
  · rw [show n = topN by omega, Nat.sub_self, pow_zero, mul_one]
  · rfl

theorem pq_tail (neg : Bool) {n : ℕ} (h : topN ≤ n) :
    pq neg n = (knot false topN : ℚ)/scaleS * (rr*th)^(n - topN) := by
  have hk : knot neg topN = knot false topN := by cases neg <;> simp [knot_top.1]
  unfold pq
  split_ifs with h'
  · rw [show n = topN by omega, Nat.sub_self, pow_zero, mul_one, hk]
  · rw [hk]

private theorem conv {x0 x1 dw A B : ℕ} (hB : 0 < B) (h : x1*B + dw*A ≤ x0*B) :
    (dw:ℚ) * ((A:ℚ)/(scaleS*B)) ≤ (x0:ℚ)/scaleS - (x1:ℚ)/scaleS := by
  have hS : (0:ℚ) < scaleS := by exact_mod_cast scaleS_pos
  have hB' : (0:ℚ) < B := by exact_mod_cast hB
  have hq : (x1:ℚ)*B + dw*A ≤ x0*B := by exact_mod_cast h
  rw [div_sub_div_same, show (dw:ℚ)*(A/(scaleS*B)) = (dw*A/B)/scaleS by field_simp]
  apply div_le_div_of_nonneg_right _ hS.le
  rw [div_le_iff₀ hB']
  linarith

theorem pq_nat (neg : Bool) {n : ℕ} (h : n ≤ topN) : pq neg n = (knot neg n : ℚ)/scaleS := by
  simp [pq, h]

theorem min_one_div {A B : ℚ} (hB : 0 < B) : min 1 (A/B) = min B A / B := by
  rw [← min_div_div_right hB.le, div_self hB.ne']

/-- The opposite fee at a lagged point, as a ratio of integers. -/
theorem ratio_lag (neg : Bool) {n : ℕ} (h : 321 ≤ n) (ht : n ≤ topN + 320) :
    psi neg ((n:ℚ) - lag) / wQ ((n:ℚ) - lag) =
      ((knot neg (n-321) + 127*knot neg (n-320) : ℕ):ℚ) /
        (scaleS * ((wnat (n-321) + 127*wnat (n-320) : ℕ):ℚ)) := by
  have hS : (0:ℚ) < scaleS := by exact_mod_cast scaleS_pos
  have h2 : (0:ℚ) < wnat (n-320) := by exact_mod_cast wnat_pos (n := n-320) (by omega)
  have h1 : (0:ℚ) ≤ wnat (n-321) := Nat.cast_nonneg _
  rw [psi, wQ, lin_lag _ h, lin_lag _ h, pq_nat _ (by omega), pq_nat _ (by omega),
    wq_nat (by omega), wq_nat (by omega)]
  push_cast
  field_simp

private theorem dw_cast {n : ℕ} (h : n+1 ≤ topN) :
    wq (n+1) - wq n = ((wnat (n+1) - wnat n : ℕ):ℚ) := by
  rw [wq_nat h, wq_nat (by omega), Nat.cast_sub (wnat_mono (Nat.le_succ n))]

private theorem tail_num : rr - 1 ≤ th^321 * (1 - rr*th) := by
  unfold rr th capM; decide +kernel

private theorem junction_q {WT PT X B : ℕ} {j : ℕ} (hB : 0 < B)
    (hX : (WT:ℚ) * 320^(j+1) * X ≤ PT * 319^j * 1601 * B) :
    (WT * rr^(j+1) - WT * rr^j) * ((X:ℚ)/(scaleS*B)) ≤
      (PT:ℚ)/scaleS * (rr*th)^j - PT/scaleS * (rr*th)^(j+1) := by
  have hS : (0:ℚ) < scaleS := by exact_mod_cast scaleS_pos
  have hB' : (0:ℚ) < B := by exact_mod_cast hB
  have hR : (0:ℚ) < rr^j := pow_pos (by unfold rr capM; norm_num) _
  have hT : th^j * 320^j = 319^j := by unfold th; rw [← mul_pow]; norm_num
  have hP : (0:ℚ) < 320^j := by positivity
  have key : (WT:ℚ) * 320 * X ≤ PT * th^j * 1601 * B := by
    have : (WT:ℚ) * 320 * X * 320^j ≤ PT * th^j * 1601 * B * 320^j := by
      calc (WT:ℚ) * 320 * X * 320^j = WT * 320^(j+1) * X := by ring
        _ ≤ PT * 319^j * 1601 * B := hX
        _ = _ := by rw [← hT]; ring
    exact le_of_mul_le_mul_right this hP
  have hr1 : rr - 1 = 1/1920 := by unfold rr capM; norm_num
  have hr2 : 1 - rr*th = 1601/614400 := by unfold rr th capM; norm_num
  have e1 : (WT * rr^(j+1) - WT * rr^j) * ((X:ℚ)/(scaleS*B)) =
      rr^j * (WT * X / (1920 * scaleS * B)) := by
    calc (WT * rr^(j+1) - WT * rr^j) * ((X:ℚ)/(scaleS*B))
        = rr^j * (rr - 1) * (WT * X / (scaleS * B)) := by rw [pow_succ]; ring
      _ = _ := by rw [hr1]; field_simp
  have e2 : (PT:ℚ)/scaleS * (rr*th)^j - PT/scaleS * (rr*th)^(j+1) =
      rr^j * (PT * th^j * 1601 / (614400 * scaleS)) := by
    calc (PT:ℚ)/scaleS * (rr*th)^j - PT/scaleS * (rr*th)^(j+1)
        = rr^j * (PT/scaleS * th^j * (1 - rr*th)) := by rw [pow_succ, mul_pow]; ring
      _ = _ := by rw [hr2]; field_simp
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ hR.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Every cell, in ℚ. -/
theorem cell (neg : Bool) (n : ℕ) (hn : neg = false ∨ 640 ≤ n) :
    (wq (n+1) - wq n) * fee (!neg) ((n:ℚ) - lag) ≤ pq neg n - pq neg (n+1) := by
  have hS : (0:ℚ) < scaleS := by exact_mod_cast scaleS_pos
  have hT : topN = 2880 := rfl
  by_cases hA : neg = false ∧ n ≤ 960
  · obtain ⟨rfl, h⟩ := hA
    have hf : fee true ((n:ℚ) - lag) = 1 := by
      simp only [fee]; rw [ite_eq_left (by unfold lag; linarith [show (n:ℚ) ≤ 960 by exact_mod_cast h])]
    rw [Bool.not_false, hf, mul_one, dw_cast (by omega)]
    simp only [pq, ite_eq_left (show n ≤ topN by omega),
      ite_eq_left (show n+1 ≤ topN by omega)]
    have := conv (x0 := knot false n) (x1 := knot false (n+1)) (dw := wnat (n+1) - wnat n)
      (A := scaleS) (B := 1) one_pos (by simpa using walkA_cell h)
    simpa [hS.ne'] using this
  by_cases hB : n < topN
  · have h640 : 640 ≤ n := by
      by_contra hc
      rcases hn with rfl | h
      · exact hA ⟨rfl, by omega⟩
      · omega
    obtain ⟨h1, h2⟩ := walkB_cell h640 hB
    have hwb : 0 < wnat (n-321) + 127*wnat (n-320) := by
      have := wnat_pos (n := n-320) (by omega); omega
    rw [dw_cast hB]
    simp only [pq, ite_eq_left hB.le, ite_eq_left (show n+1 ≤ topN by omega)]
    cases neg
    · have h961 : 961 ≤ n := by simp at hA; omega
      rcases h2 with h2 | h2
      · omega
      simp only [cellB, decide_eq_true_eq] at h2
      have hf : fee true ((n:ℚ) - lag) =
          ((min (scaleS * (wnat (n-321) + 127*wnat (n-320))) (knot true (n-321) + 127*knot true (n-320)) : ℕ):ℚ)
            / (scaleS * ((wnat (n-321) + 127*wnat (n-320) : ℕ):ℚ)) := by
        simp only [fee]
        rw [ite_eq_right (by unfold lag; linarith [show (961:ℚ) ≤ n by exact_mod_cast h961]),
          ratio_lag true (by omega) (by omega), Nat.cast_min, Nat.cast_mul, min_one_div (mul_pos hS (by exact_mod_cast hwb))]
      rw [Bool.not_false, hf]
      exact conv hwb h2
    · simp only [cellB, decide_eq_true_eq] at h1
      have hf : fee false ((n:ℚ) - lag) = _ := ratio_lag false (by omega) (by omega)
      rw [Bool.not_true, hf]
      exact conv hwb h1
  by_cases hC : n ≤ topN + 320
  · obtain ⟨j, rfl⟩ : ∃ j, n = topN + j := ⟨n - topN, by omega⟩
    have hj := walkJ_spec 321 (topN-321) 1 320 walkJ_ok j (by omega) (by omega)
    rw [show topN-321+j = topN+j-321 by omega, show topN+j-321+1 = topN+j-320 by omega] at hj
    simp only [junctionCell, Bool.and_eq_true, decide_eq_true_eq, one_mul] at hj
    have hwb : 0 < wnat (topN+j-321) + 127*wnat (topN+j-320) := by
      have := wnat_pos (n := topN+j-320) (by omega); omega
    rw [wq_tail (by omega), wq_tail (by omega), pq_tail neg (by omega), pq_tail neg (by omega),
      show topN+j+1-topN = j+1 by omega, show topN+j-topN = j by omega]
    have hm : (320:ℕ) * 320^j = 320^(j+1) := by ring
    cases neg
    · have hf : fee true (((topN+j : ℕ):ℚ) - lag) =
          ((min (scaleS * (wnat (topN+j-321) + 127*wnat (topN+j-320)))
            (knot true (topN+j-321) + 127*knot true (topN+j-320)) : ℕ):ℚ)
            / (scaleS * ((wnat (topN+j-321) + 127*wnat (topN+j-320) : ℕ):ℚ)) := by
        simp only [fee]
        rw [ite_eq_right (by unfold lag topN; push_cast; linarith [show (0:ℚ) ≤ j by positivity]),
          ratio_lag true (by omega) (by omega), Nat.cast_min, Nat.cast_mul,
          min_one_div (mul_pos hS (by exact_mod_cast hwb))]
      rw [Bool.not_false, hf]
      apply junction_q hwb
      have := hj.2
      rw [hm] at this
      exact_mod_cast this
    · simp only [Bool.not_true, fee]
      rw [ratio_lag false (by omega) (by omega)]
      apply junction_q hwb
      have := hj.1
      rw [hm] at this
      exact_mod_cast this
  -- symbolic tail
  push Not at hC
  set k := n - 321 - topN with hk
  have hpt : (0:ℚ) < (knot false topN : ℚ)/scaleS := div_pos (by exact_mod_cast knot_top.2) hS
  have hwt : (0:ℚ) < wnat topN := by exact_mod_cast wnat_pos (by decide : 1 ≤ topN)
  have hE : fee (!neg) ((n:ℚ) - lag) ≤ (knot false topN : ℚ)/scaleS * th^k / wnat topN := by
    have hi : ((n-321 : ℕ):ℚ) ≤ (n:ℚ) - lag := by
      rw [Nat.cast_sub (by omega)]; unfold lag; linarith
    refine (fee_anti (Or.inr (by exact_mod_cast (show 0 < n - 321 by omega))) hi).trans ?_
    have hr : fee (!neg) ((n-321 : ℕ):ℚ) ≤ pq (!neg) (n-321) / wq (n-321) := by
      cases neg
      · simp only [Bool.not_false, fee, psi, wQ, lin_nat]
        have h3 : (3200:ℚ) < n := by exact_mod_cast (show 3200 < n by omega)
        rw [ite_eq_right (by rw [Nat.cast_sub (show 321 ≤ n by omega)]; push_cast; linarith)]
        exact min_le_right _ _
      · simp [fee, psi, wQ, lin_nat]
    refine hr.trans (le_of_eq ?_)
    rw [pq_tail _ (by omega), wq_tail (by omega), show n - 321 - topN = k from rfl, mul_pow]
    have : (0:ℚ) < rr^k := pow_pos (by unfold rr capM; norm_num) _
    generalize (wnat topN : ℚ) = W at hwt ⊢
    generalize (knot false topN : ℚ)/scaleS = P
    field_simp
  have hd : 0 ≤ wq (n+1) - wq n := sub_nonneg.2 (wq_step n)
  refine (mul_le_mul_of_nonneg_left hE hd).trans ?_
  rw [wq_tail (by omega), wq_tail (by omega), pq_tail neg (by omega), pq_tail neg (by omega),
    show n+1-topN = k+322 by omega, show n-topN = k+321 by omega]
  have hR : (0:ℚ) < rr^(k+321) := pow_pos (by unfold rr capM; norm_num) _
  have hth : (0:ℚ) < th^k := pow_pos (by unfold th; norm_num) _
  have e1 : (wnat topN * rr^(k+322) - wnat topN * rr^(k+321)) * ((knot false topN : ℚ)/scaleS * th^k / wnat topN)
      = (knot false topN : ℚ)/scaleS * rr^(k+321) * th^k * (rr - 1) := by
    generalize (wnat topN : ℚ) = W at hwt ⊢
    generalize (knot false topN : ℚ)/scaleS = P
    rw [pow_succ]
    field_simp
  have e2 : (knot false topN : ℚ)/scaleS * (rr*th)^(k+321) - (knot false topN : ℚ)/scaleS * (rr*th)^(k+322)
      = (knot false topN : ℚ)/scaleS * rr^(k+321) * th^k * (th^321 * (1 - rr*th)) := by
    rw [mul_pow, mul_pow, pow_add th k 321]; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left tail_num (mul_pos (mul_pos hpt hR) hth).le


/-! ## The step rule -/

theorem lin_floor (f : ℕ → ℚ) (x : ℚ) :
    lin f x = (1 - (x - ⌊x⌋₊)) * f ⌊x⌋₊ + (x - ⌊x⌋₊) * f (⌊x⌋₊ + 1) := rfl

theorem frac_bounds {x : ℚ} (hx : 0 ≤ x) : 0 ≤ x - ⌊x⌋₊ ∧ x - ⌊x⌋₊ < 1 :=
  ⟨sub_nonneg.2 (Nat.floor_le hx), by linarith [Nat.lt_floor_add_one x]⟩

theorem wQ_pos {x : ℚ} (hx : 0 < x) : 0 < wQ x := by
  obtain ⟨h0, h1⟩ := frac_bounds hx.le
  rw [wQ, lin_floor _ x]
  rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h | h
  · have hx' : x - ⌊x⌋₊ = x := by rw [h]; simp
    rw [hx', h]
    have := wq_pos (le_refl 1)
    have := wq_nonneg 0
    nlinarith
  · nlinarith [wq_pos h, wq_pos (Nat.succ_pos ⌊x⌋₊)]

theorem wQ_mono {x y : ℚ} (hx : 0 ≤ x) (h : x ≤ y) : wQ x ≤ wQ y := by
  refine cell_induction (P := fun a b => wQ a ≤ wQ b) 0 (fun _ _ _ _ _ _ h1 h2 => h1.trans h2)
    ?_ x y (by simpa using hx) h
  intro k _ t1 t2 h1 h12 h2
  simp only [wQ, lin_cell _ k h1 (h12.trans h2), lin_cell _ k (h1.trans h12) h2]
  nlinarith [wq_step k]

theorem psi_nonneg (neg : Bool) {x : ℚ} (hx : (neg = false ∧ 0 ≤ x) ∨ 640 ≤ x) :
    0 ≤ psi neg x := by
  have h0 : 0 ≤ x := by rcases hx with h | h <;> [exact h.2; linarith]
  obtain ⟨f0, f1⟩ := frac_bounds h0
  have hk : neg = false ∨ 640 ≤ ⌊x⌋₊ := by
    rcases hx with h | h
    · exact Or.inl h.1
    · exact Or.inr (Nat.le_floor (by simpa using h))
  rw [psi, lin_floor _ x]
  have := pq_pos hk
  have := pq_pos (n := ⌊x⌋₊ + 1) (by rcases hk with h | h <;> [left; right] <;> omega)
  nlinarith

theorem fee_nonneg (neg : Bool) {x : ℚ} (hx : neg = true ∨ 0 < x) : 0 ≤ fee neg x := by
  cases neg
  · have hx' : 0 < x := hx.resolve_left (by simp)
    exact div_nonneg (psi_nonneg false (Or.inl ⟨rfl, hx'.le⟩)) (wQ_pos hx').le
  · simp only [fee]
    split_ifs with h
    · exact zero_le_one
    · exact le_min zero_le_one (div_nonneg (psi_nonneg true (Or.inr (by linarith)))
        (wQ_pos (by linarith)).le)

/-- Ψ falls at least as fast as w rises times the lagged opposite fee. -/
theorem integrated (neg : Bool) {t1 t2 : ℚ} (h1 : (neg = false ∧ 0 ≤ t1) ∨ 640 ≤ t1)
    (h12 : t1 ≤ t2) :
    (wQ t2 - wQ t1) * fee (!neg) (t2 - lag) ≤ psi neg t1 - psi neg t2 := by
  have hl : (1:ℚ)/128 + 320 = lag := by unfold lag; ring
  let k0 : ℕ := if neg then 640 else 0
  have hk0 : (k0:ℚ) ≤ t1 := by
    have h0 : 0 ≤ t1 := by rcases h1 with h | h <;> [exact h.2; linarith]
    cases neg
    · simpa [k0] using h0
    · have : 640 ≤ t1 := h1.resolve_left (by simp)
      simpa [k0] using this
  have hpos : ∀ b : ℚ, (k0:ℚ) ≤ b → (!neg) = true ∨ 0 < b - lag := by
    intro b hb
    cases neg
    · exact Or.inl rfl
    · right; simp [k0] at hb; linarith
  refine cell_induction (P := fun a b => (wQ b - wQ a) * fee (!neg) (b - lag) ≤ psi neg a - psi neg b)
    k0 ?_ ?_ t1 t2 hk0 h12
  · intro a b c ha hab hbc hP1 hP2
    have hk : (0:ℚ) ≤ k0 := Nat.cast_nonneg _
    have e1 := fee_anti (hpos b (ha.trans hab)) (show b - lag ≤ c - lag by linarith)
    have e2 := fee_nonneg (!neg) (hpos c ((ha.trans hab).trans hbc))
    have w1 := wQ_mono (hk.trans ha) hab
    have w2 := wQ_mono ((hk.trans ha).trans hab) hbc
    nlinarith [mul_le_mul_of_nonneg_left e1 (sub_nonneg.2 w1)]
  · intro k hk t1 t2 h1 h12 h2
    have hkn : neg = false ∨ 640 ≤ k := by
      cases neg
      · exact Or.inl rfl
      · right; simpa [k0] using hk
    simp only [wQ, psi, lin_cell _ k h1 (h12.trans h2), lin_cell _ k (h1.trans h12) h2]
    have hc := cell neg k hkn
    have hkq : (k0:ℚ) ≤ k := by exact_mod_cast hk
    have e1 := fee_anti (hpos k hkq) (show (k:ℚ) - lag ≤ k + t2 - lag by linarith)
    have hw := wq_step k
    have hE := fee_nonneg (!neg) (hpos (k + t2) (by linarith))
    have : (t2 - t1) * ((wq (k+1) - wq k) * fee (!neg) (k + t2 - lag)) ≤
        (t2 - t1) * (pq neg k - pq neg (k+1)) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.2 h12)
      exact (mul_le_mul_of_nonneg_left e1 (sub_nonneg.2 hw)).trans hc
    nlinarith

/-- One prime at a time: the Euler ratio ρ of the removed prime raises the
weight of the precision by at least ρ. -/
theorem step (neg : Bool) {σ σ' ρ : ℚ} (hσ : 0 < σ)
    (hl : neg = true → 640 ≤ σ ∧ fee true σ < 1) (hρ : 1 ≤ ρ) (h12 : σ ≤ σ')
    (hw : ρ * wQ σ ≤ wQ σ') :
    ρ * fee neg σ' + (ρ - 1) * fee (!neg) (σ' - lag) ≤ fee neg σ := by
  have hW := wQ_pos hσ
  have hW' := wQ_pos (lt_of_lt_of_le hσ h12)
  have hdom : (neg = false ∧ 0 ≤ σ) ∨ 640 ≤ σ := by
    cases neg
    · exact Or.inl ⟨rfl, hσ.le⟩
    · exact Or.inr (hl rfl).1
  have hint := integrated neg hdom h12
  have hdom' : (neg = false ∧ 0 ≤ σ') ∨ 640 ≤ σ' := by
    rcases hdom with h | h
    · exact Or.inl ⟨h.1, h.2.trans h12⟩
    · exact Or.inr (h.trans h12)
  have hΨ' := psi_nonneg neg hdom'
  have hE := fee_nonneg (!neg) (x := σ' - lag) (by
    cases neg
    · exact Or.inl rfl
    · right; have := (hl rfl).1; unfold lag; linarith)
  have hfσ : fee neg σ = psi neg σ / wQ σ := by
    cases neg
    · rfl
    · obtain ⟨h640, hlt⟩ := hl rfl
      simp only [fee, ite_eq_right (show ¬ σ < 640 by linarith)] at hlt ⊢
      exact min_eq_right (le_of_lt (lt_of_not_ge fun h => by
        rw [min_eq_left h] at hlt; exact lt_irrefl _ hlt))
  have hfσ' : fee neg σ' ≤ psi neg σ' / wQ σ' := by
    cases neg
    · exact le_rfl
    · simp only [fee, ite_eq_right (show ¬ σ' < 640 by linarith [(hl rfl).1])]
      exact min_le_right _ _
  rw [hfσ]
  have a1 : ρ * fee neg σ' ≤ psi neg σ' / wQ σ := by
    calc ρ * fee neg σ' ≤ ρ * (psi neg σ' / wQ σ') :=
          mul_le_mul_of_nonneg_left hfσ' (by linarith)
      _ ≤ psi neg σ' / wQ σ := by
          rw [mul_div_assoc', div_le_div_iff₀ hW' hW]
          nlinarith [mul_le_mul_of_nonneg_left hw hΨ']
  have a2 : (ρ - 1) * fee (!neg) (σ' - lag) ≤ (wQ σ' - wQ σ) * fee (!neg) (σ' - lag) / wQ σ := by
    rw [le_div_iff₀ hW]
    nlinarith [mul_le_mul_of_nonneg_right (show (ρ - 1) * wQ σ ≤ wQ σ' - wQ σ by linarith) hE]
  calc ρ * fee neg σ' + (ρ - 1) * fee (!neg) (σ' - lag)
      ≤ psi neg σ' / wQ σ + (wQ σ' - wQ σ) * fee (!neg) (σ' - lag) / wQ σ := add_le_add a1 a2
    _ ≤ psi neg σ / wQ σ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hW.le

end Legendre.EulerSieve
