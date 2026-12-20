import Legendre.P2.Smooth.Ray55.AbelSound

namespace Legendre.P2.Smooth.Ray55

open Finset Greaves Real
noncomputable section

/-- The selected wheel, tilt, or ordinary repair gives the two priced
columns at each actual outer prime, before applying Abel. -/
def OuterPriceTransfer : Prop :=
  ∀ n i q r, InSlab n → InRow i r → InPrimeCell n i q →
    priceRatio n q * quotient55 n q (fun m => linearCharge n m q) ≤
      ((U55 : ℝ)-logCoordinate n q) *
        (scaled55 r.heights.base + attenuation n i q * scaled55 r.heights.damped)

/-- The averaged square identity for the finite window measure, with
arbitrary finite support. -/
def AverageSquareTransfer : Prop :=
  ∀ n q D f, InSlab n → 0 < q →
    (∀ d ∉ D, f d = 0) →
    quotient55 n q (fun v => (∑ d ∈ v.divisors, f d)^2) =
      A55 n / q * nominalSquare D f + signedSquareError n q D D f f

private theorem n55_pos {n : ℕ} (hn : InSlab n) : 0 < n := by
  by_contra! h
  have he : n = 0 := by omega
  subst n
  norm_num [InSlab,logSquare] at hn

theorem unit55_pos {n : ℕ} (hn : InSlab n) : 0 < unit55 n := by
  have h : (0 : ℝ) < n := Nat.cast_pos.mpr (n55_pos hn)
  have hL : 0 < logSquare n := (by norm_num : (0 : ℝ) < 55).trans_le hn.1
  unfold unit55 A55 ell55 tau55 delta55
  positivity

private theorem averageWeight_nonneg {n : ℕ} (hn : InSlab n) (m : ℕ) :
    0 ≤ Window.translateWeight ((n : ℝ)^2) (A55 n) (B55 n) m := by
  have h : (0 : ℝ) < n := Nat.cast_pos.mpr (n55_pos hn)
  apply Window.translateWeight_nonneg
  unfold B55 delta55
  positivity

private theorem qCell_pos {n i q : ℕ} (hq : InPrimeCell n i q) : 0 < q :=
  (mem_primesIn.mp hq).1.pos

private theorem qCell_weight {n i q : ℕ} (hn : InSlab n) (hq : InPrimeCell n i q)
    (hi : i < rayHeader.count) :
    deficit n q = (U55 : ℝ)-logCoordinate n q ∧ 0 ≤ deficit n q := by
  have hℓ : 0 < ell55 n := mul_pos (by norm_num [tau55]) ((by norm_num : (0:ℝ)<55).trans_le hn.1)
  have hp : (0 : ℝ) < q := Nat.cast_pos.mpr (qCell_pos hq)
  have hlog := Real.log_le_log hp (mem_primesIn.mp hq).2.2.le
  change Real.log (q : ℝ) ≤ Real.log (Real.exp (ell55 n * edgeAt (i+1))) at hlog
  rw [Real.log_exp] at hlog
  have hU : edgeAt (i+1) ≤ (U55 : ℝ) := by
    rw [← edge_stop]
    unfold edgeAt
    apply (div_le_div_iff_of_pos_right (by norm_num [rayHeader] : (0:ℝ)<rayHeader.den)).mpr
    exact_mod_cast (show edge rayHeader (i+1) ≤ edge rayHeader rayHeader.count by
      unfold edge
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have hw : logCoordinate n q ≤ (U55 : ℝ) :=
    ((div_le_iff₀ hℓ).mpr (by linarith)).trans hU
  have hW : (W55 : ℝ) = (U55 : ℝ)-(V55 : ℝ) := by simp [W55]
  have hmin : logCoordinate n q - (V55 : ℝ) ≤ (W55 : ℝ) := by linarith
  unfold deficit linearWeight
  rw [min_eq_right hmin]
  constructor <;> linarith

private theorem checkedRow {p exit : Port} {budget j : ℕ} {rows : List Row} {r : Row}
    (hs : scan rayHeader exit p budget rows = true) (hr : rows[j]? = some r) :
    checkPrice r = true ∧ ∃ prev, checkAbel rayHeader (p.index+j) prev r = true := by
  induction rows generalizing p budget j with
  | nil => simp at hr
  | cons row rows ih =>
    simp only [scan, Bool.and_eq_true] at hs
    cases j with
    | zero =>
      have he : row = r := Option.some.inj hr
      subst r
      exact ⟨hs.1.1.1, p.heights, by simpa using hs.1.1.2⟩
    | succ j =>
      obtain ⟨hprice,prev,hAbel⟩ := ih hs.2 (show rows[j]? = some r from hr)
      exact ⟨hprice,prev,by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hAbel⟩

private theorem row_price_checked {i : ℕ} {r : Row} (hr : InRow i r) : checkPrice r = true := by
  obtain ⟨c,hc,j,hj,_⟩ := hr
  exact (checkedRow (List.all_eq_true.mp rayChunks_checked c hc) hj).1

private theorem row_index_in_range {c : Chunk} {i j : ℕ} {r : Row}
    (h : c.check rayHeader = true) (hj : c.rows[j]? = some r) (he : i = c.enter.index+j) :
    i < rayHeader.count := by
  obtain ⟨_, hv⟩ := (checkedRow h hj).2
  simp only [checkAbel, Bool.and_eq_true, decide_eq_true_eq] at hv
  have ht := hv.1.2.1
  rw [← he] at ht
  simp only [edge, rayHeader] at ht ⊢
  omega

private theorem checked_wheel_shape {r : Row} {lo hi : Nat}
    (h : checkPrice r = true) (hm : r.method = .wheel lo hi) :
    r.heights.base = r.heights.wheel ∧ r.heights.damped = 0 := by
  simp only [checkPrice, hm, decide_eq_true_eq] at h
  obtain ⟨_,_,_,ha,hb,hc,hd,he,_⟩ := h
  simp [Heights.base, Heights.damped, ha,hb,hc,hd,he]

private theorem squarePrice_transfer {n i q : ℕ} {r : Row}
    (hn : InSlab n) (hr : InRow i r) (hq : InPrimeCell n i q)
    (hi : i < rayHeader.count) (hG : CorrectionGramShellInputs)
    (hM : SignedPeriodicInputs) (hX : MixedMomentInputs) (hS : AverageSquareTransfer)
    (hm : ∀ lo up, r.method ≠ .wheel lo up) :
    priceRatio n q * quotient55 n q (fun m => linearCharge n m q) ≤
      ((U55 : ℝ)-logCoordinate n q) *
        (scaled55 r.heights.base + attenuation n i q * scaled55 r.heights.damped) := by
  have h := hG n i q r hn hr hq
  have h' :
      (∀ m ∈ squareWindow n, q ∣ m → linearCharge n (m/q) q ≤
        deficit n q * (polynomialValue n i r (m/q))^2) ∧
      (∀ d, d ∉ baseSupport n i r ∪ activeSupport n i r → polynomial n i r d = 0) ∧
      ell55 n * nominalSquare (baseSupport n i r ∪ activeSupport n i r) (polynomial n i r) ≤
        scaled55 (r.heights.main+r.heights.diagonal+r.heights.cross) := by
    cases he : r.method with
    | wheel lo up => exact (hm lo up he).elim
    | ordinary => simpa only [he] using h
    | tilt k => simpa only [he] using h
  obtain ⟨hpt, hsupport, hgram⟩ := h'
  have hp := qCell_pos hq
  have hp' : 0 < (q : ℝ) := Nat.cast_pos.mpr hp
  have hunit := unit55_pos hn
  have hAn : 0 < A55 n := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (n55_pos hn)
    unfold A55 delta55
    positivity
  have hℓ : 0 < ell55 n :=
    mul_pos (by norm_num [tau55]) ((by norm_num : (0 : ℝ) < 55).trans_le hn.1)
  have hprice : 0 ≤ priceRatio n q := div_nonneg hp'.le hunit.le
  have ⟨hdef, hnonneg⟩ := qCell_weight hn hq hi
  have hq' : quotient55 n q (fun m => linearCharge n m q) ≤
      deficit n q * quotient55 n q (fun m => (polynomialValue n i r m)^2) := by
    unfold quotient55 avg55
    rw [mul_sum]
    apply sum_le_sum
    intro m hwin
    by_cases hdiv : q ∣ m
    · simpa only [ite_eq_left hdiv, mul_left_comm] using
        mul_le_mul_of_nonneg_left (hpt m hwin hdiv) (averageWeight_nonneg hn m)
    · simp [hdiv]
  have hex :=
    hS n q (baseSupport n i r ∪ activeSupport n i r) (polynomial n i r) hn hp hsupport
  change quotient55 n q (fun m => (polynomialValue n i r m)^2) = _ + totalError n i q r at hex
  rw [hex] at hq'
  have hsigned := hM n i q r hn hr hq
  have hmixed := (le_abs_self _).trans (hX n i q r hn hr hq)
  have hErr : priceRatio n q * totalError n i q r ≤ attenuation n i q * scaled55 r.heights.damped := by
    calc
      _ = priceRatio n q * primaryError n i q r +
          priceRatio n q * (totalError n i q r - primaryError n i q r) := by ring
      _ ≤ attenuation n i q * scaled55 r.heights.signed +
          attenuation n i q * scaled55 r.heights.mixed := add_le_add hsigned hmixed
      _ = _ := by
        unfold scaled55 Heights.damped
        push_cast
        ring
  have hBase : scaled55 (r.heights.main+r.heights.diagonal+r.heights.cross) ≤ scaled55 r.heights.base := by
    unfold scaled55 Heights.base
    push_cast
    have hw : 0 ≤ (r.heights.wheel : ℝ) / unitScale := by positivity
    linarith
  have hcancel : priceRatio n q * (A55 n / q) = ell55 n := by
    unfold priceRatio unit55
    field_simp [hp'.ne', hAn.ne', hℓ.ne']
  calc
    _ ≤ priceRatio n q * (deficit n q *
        (A55 n / q * nominalSquare (baseSupport n i r ∪ activeSupport n i r) (polynomial n i r) +
          totalError n i q r)) := mul_le_mul_of_nonneg_left hq' hprice
    _ = deficit n q *
        (ell55 n * nominalSquare (baseSupport n i r ∪ activeSupport n i r) (polynomial n i r) +
          priceRatio n q * totalError n i q r) := by rw [← hcancel]; ring
    _ ≤ _ := by
      rw [← hdef]
      exact mul_le_mul_of_nonneg_left (add_le_add (hgram.trans hBase) hErr) hnonneg

/-- Convert the wheel transfer and the corrected square's nominal and two
error prices into the same pointwise format needed by the Abel stream. -/
theorem outerPrice_of_inputs (hL : LinearGreavesInputs) (hG : CorrectionGramShellInputs)
    (hM : SignedPeriodicInputs) (hX : MixedMomentInputs)
    (hW : WheelLayerInputs) (hS : AverageSquareTransfer) : OuterPriceTransfer := by
  intro n i q r hn hr hq
  have hi : i < rayHeader.count := by
    -- The row geometry is part of its checked chunk.
    obtain ⟨c,hc,k,hk,he⟩ := hr
    have hchecked := List.all_eq_true.mp rayChunks_checked c hc
    exact row_index_in_range hchecked hk he
  have ⟨hdef, hnonneg⟩ := qCell_weight hn hq hi
  have hprice : 0 ≤ priceRatio n q := div_nonneg (Nat.cast_nonneg _) (unit55_pos hn).le
  cases hm : r.method with
  | wheel lo up =>
    have hcap := hW n i q r lo up hn hr hq hm
    have hpt := (hL n hn).2 i q hq
    have hq' : quotient55 n q (fun m => linearCharge n m q) ≤
        deficit n q * quotient55 n q (fun m => I m (z55 n)) := by
      unfold quotient55 avg55
      rw [mul_sum]
      apply sum_le_sum
      intro m _
      by_cases h : q ∣ m
      · simpa only [ite_eq_left h, mul_left_comm] using
          mul_le_mul_of_nonneg_left (hpt (m/q)) (averageWeight_nonneg hn m)
      · simp [h]
    have hb := mul_le_mul_of_nonneg_left hq' hprice
    have hm' := mul_le_mul_of_nonneg_left hcap hnonneg
    have hshape := checked_wheel_shape (row_price_checked hr) hm
    rw [hshape.1, hshape.2, ← hdef, show scaled55 0 = 0 by simp [scaled55], mul_zero, add_zero]
    exact hb.trans ((mul_left_comm _ _ _).le.trans hm')
  | tilt k =>
    exact squarePrice_transfer hn hr hq hi hG hM hX hS (by simp [hm])
  | ordinary =>
    exact squarePrice_transfer hn hr hq hi hG hM hX hS (by simp [hm])

private theorem primeInterval55 {u t v : ℝ} (hut : u ≤ t) (htv : t ≤ v) (f : ℕ → ℝ) :
    (∑ q ∈ primesIn u v, f q) - (∑ q ∈ primesIn u t, f q) =
    ∑ q ∈ primesIn t v, f q := by
  have hsub : primesIn u t ⊆ primesIn u v := fun p hp => by
    obtain ⟨hq, hl, hr⟩ := mem_primesIn.mp hp
    exact mem_primesIn.mpr ⟨hq, hl, hr.trans_le htv⟩
  rw [← sum_sdiff_eq_sub hsub]
  congr 1
  ext p
  simp only [mem_sdiff, mem_primesIn]
  constructor
  · rintro ⟨⟨hp, hl, hr⟩, hn⟩
    exact ⟨hp, le_of_not_gt (fun h => hn ⟨hp, hl, h⟩), hr⟩
  · rintro ⟨hp, hl, hr⟩
    exact ⟨⟨hp, hut.trans hl, hr⟩, fun h => h.2.2.not_ge hl⟩

private theorem exchange55 (n : ℕ) (u v : ℝ) (f : ℕ → ℕ → ℝ) :
    avg55 n (fun m => ∑ q ∈ factorsBetween m u v, f q (m/q)) =
      ∑ q ∈ primesIn u v, quotient55 n q (f q) := by
  unfold quotient55 avg55
  simp only [mul_sum, mul_ite, mul_zero, ← sum_filter]
  apply sum_comm'
  intro m q
  simp only [factorsBetween, mem_filter, mem_primesIn]
  constructor
  · rintro ⟨hm, hq, hl, hr⟩
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    exact ⟨⟨hm,hd⟩, hp, hl, hr⟩
  · rintro ⟨⟨hm, hd⟩, hp, hl, hr⟩
    have hm' : m ≠ 0 := ((Nat.zero_le _).trans_lt (mem_Ioo.mp hm).1).ne'
    exact ⟨hm, Nat.mem_primeFactors.mpr ⟨hp, hd, hm'⟩, hl, hr⟩

private theorem rayIndex {i : ℕ} {r : Row} (hr : InRow i r) : i < rayHeader.count := by
  obtain ⟨c,hc,k,hk,he⟩ := hr
  exact row_index_in_range (List.all_eq_true.mp rayChunks_checked c hc) hk he

private theorem cut55_mono {n : ℕ} (hn : InSlab n) : Monotone (cut55 n) := by
  intro x y h
  have hL : 0 ≤ logSquare n := (by norm_num : (0:ℝ) ≤ 55).trans hn.1
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h
    (mul_nonneg (by norm_num [tau55]) hL))

private theorem edge55_mono : Monotone edgeAt := by
  intro i j hij
  unfold edgeAt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (Nat.add_le_add_left (Nat.mul_le_mul_right rayHeader.stride hij) rayHeader.start)

private theorem outer_step {n i r} (hn : InSlab n) (hr : InRow i r) (hP : OuterPriceTransfer) :
    outer55 n (edgeAt (i+1)) - outer55 n (edgeAt i) ≤
      scaled55 r.heights.base *
        (weightedPrimeSuffix n (edgeAt i)-weightedPrimeSuffix n (edgeAt (i+1))) +
      scaled55 r.heights.damped * dampedPrimeMass n (edgeAt i) (edgeAt (i+1)) := by
  have hi := rayIndex hr
  have ha : Z55 n ≤ cut55 n (edgeAt i) := by
    unfold Z55
    rw [← edge_start]
    exact cut55_mono hn (edge55_mono (Nat.zero_le i))
  have hb := cut55_mono hn (edge55_mono (show i ≤ i+1 by omega))
  have hc : cut55 n (edgeAt (i+1)) ≤ y55 n := by
    unfold y55
    rw [← edge_stop]
    exact cut55_mono hn (edge55_mono hi)
  have hmass : weightedPrimeSuffix n (edgeAt i) - weightedPrimeSuffix n (edgeAt (i+1)) =
      ∑ q ∈ primesIn (cut55 n (edgeAt i)) (cut55 n (edgeAt (i+1))),
        ((U55 : ℝ)-logCoordinate n q)/(q : ℝ) := by
    unfold weightedPrimeSuffix
    have hsplit := primeInterval55 hb hc (fun q => ((U55 : ℝ)-logCoordinate n q)/(q : ℝ))
    linarith only [hsplit]
  rw [hmass]
  unfold outer55 dampedPrimeMass
  have hf (s : ℝ) :
      avg55 n (fun m => ∑ q ∈ factorsBetween m (Z55 n) (cut55 n s), linearCharge n (m/q) q) =
        ∑ q ∈ primesIn (Z55 n) (cut55 n s), quotient55 n q (fun m => linearCharge n m q) :=
    exchange55 n (Z55 n) (cut55 n s) (fun q m => linearCharge n m q)
  rw [hf (edgeAt (i+1)), hf (edgeAt i)]
  rw [← sub_div, primeInterval55 ha hb, div_eq_mul_inv, sum_mul]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr (qCell_pos hq)
  have hp' := hP n i q r hn hr hq
  have hbound := mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ (q : ℝ)⁻¹)
  have hcancel : priceRatio n q * (q : ℝ)⁻¹ = (unit55 n)⁻¹ := by
    unfold priceRatio
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hp.ne', one_mul]
  calc
    _ = priceRatio n q * quotient55 n q (fun m => linearCharge n m q) * (q : ℝ)⁻¹ := by
      rw [← hcancel]
      ring
    _ ≤ _ := hbound
    _ = _ := by
      unfold attenuation
      simp only [div_eq_mul_inv]
      ring

private theorem height_add (a b : Nat) : scaled55 (a+b) = scaled55 a + scaled55 b := by
  unfold scaled55
  push_cast
  ring

private theorem height_dist (a b : Nat) :
    |scaled55 a-scaled55 b| = scaled55 (distance a b) := by
  unfold scaled55 distance
  by_cases h : a ≤ b
  · rw [Nat.sub_eq_zero_of_le h, zero_add]
    push_cast [Nat.cast_sub h]
    have hab : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right hab (by positivity)))]
    ring
  · have h' : b ≤ a := by omega
    rw [Nat.sub_eq_zero_of_le h', add_zero]
    push_cast [Nat.cast_sub h']
    have hab : (b : ℝ) ≤ a := by exact_mod_cast h'
    rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right hab (by positivity)))]
    ring

private theorem height_jump (a b : Heights) :
    |scaled55 b.base - scaled55 a.base| ≤ scaled55 (a.jump b) := by
  unfold Heights.base Heights.jump
  simp only [height_add]
  rw [show
    scaled55 b.main + scaled55 b.diagonal + scaled55 b.cross + scaled55 b.wheel -
      (scaled55 a.main + scaled55 a.diagonal + scaled55 a.cross + scaled55 a.wheel) =
    (scaled55 b.main-scaled55 a.main)+(scaled55 b.diagonal-scaled55 a.diagonal)+
      (scaled55 b.cross-scaled55 a.cross)+(scaled55 b.wheel-scaled55 a.wheel) by ring]
  have h₁ := abs_add_le
    ((scaled55 b.main-scaled55 a.main)+(scaled55 b.diagonal-scaled55 a.diagonal)+
      (scaled55 b.cross-scaled55 a.cross))
    (scaled55 b.wheel-scaled55 a.wheel)
  have h₂ := abs_add_le
    ((scaled55 b.main-scaled55 a.main)+(scaled55 b.diagonal-scaled55 a.diagonal))
    (scaled55 b.cross-scaled55 a.cross)
  have h₃ := abs_add_le (scaled55 b.main-scaled55 a.main) (scaled55 b.diagonal-scaled55 a.diagonal)
  rw [abs_sub_comm (scaled55 b.wheel), height_dist] at h₁
  rw [abs_sub_comm (scaled55 b.cross), height_dist] at h₂
  rw [abs_sub_comm (scaled55 b.main), abs_sub_comm (scaled55 b.diagonal), height_dist, height_dist] at h₃
  linarith only [h₁, h₂, h₃]

def suffixError (n i : ℕ) : ℝ :=
  weightedPrimeSuffix n (edgeAt i) - weightedPrimeIntegral (edgeAt i) U55

private theorem integral_difference (i : Nat) :
    weightedPrimeIntegral (edgeAt i) U55 -
      weightedPrimeIntegral (edgeAt (i+1)) U55 =
      weightedPrimeIntegral (edgeAt i) (edgeAt (i+1)) := by
  have hu : 0 < (U55 : ℝ) := by norm_num [U55,degree55,tau55]
  have ht (j : ℕ) : 0 < edgeAt j := by
    unfold edgeAt
    apply div_pos _ (by norm_num [rayHeader])
    exact Nat.cast_pos.mpr (by simp only [edge, rayHeader]; omega)
  unfold weightedPrimeIntegral
  rw [Real.log_div hu.ne' (ht i).ne', Real.log_div hu.ne' (ht (i+1)).ne',
    Real.log_div (ht (i+1)).ne' (ht i).ne']
  ring

private theorem row_balance {n i r p} (hn : InSlab n) (hr : InRow i r)
    (hP : OuterPriceTransfer) (hA : AnchorAbelInputs) (hC : CenteredPrimeInputs)
    (ha : checkAbel rayHeader i p r = true) :
    outer55 n (edgeAt (i+1))-outer55 n (edgeAt i) +
      scaled55 r.heights.base*suffixError n (i+1) - scaled55 p.base*suffixError n i ≤
      scaled55 r.debit := by
  have hs := outer_step hn hr hP
  have ⟨he, hd⟩ := hA hC n i r hn hr
  have hmean : weightedPrimeSuffix n (edgeAt i)-weightedPrimeSuffix n (edgeAt (i+1)) =
      weightedPrimeIntegral (edgeAt i) (edgeAt (i+1)) + suffixError n i - suffixError n (i+1) := by
    unfold suffixError
    linarith only [integral_difference i]
  rw [hmean] at hs
  have hd' := mul_le_mul_of_nonneg_left hd (by unfold scaled55; positivity : 0 ≤ scaled55 r.heights.damped)
  have hj : (scaled55 r.heights.base-scaled55 p.base)*suffixError n i ≤
      scaled55 (p.jump r.heights)*scaled55 r.loss := by
    calc
      _ ≤ |(scaled55 r.heights.base-scaled55 p.base)*suffixError n i| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_mul (height_jump p r.heights) he (abs_nonneg _)
        (by unfold scaled55; positivity)
  have hh := rowDebit_sound ha
  linarith only [hs, hd', hj, hh]

private theorem chunk_balance {n : ℕ} (hn : InSlab n)
    (hP : OuterPriceTransfer) (hA : AnchorAbelInputs) (hC : CenteredPrimeInputs)
    {p exit : Port} {rows : List Row} {budget : Nat}
    (hs : scan rayHeader exit p budget rows = true)
    (hr : ∀ j r, rows[j]? = some r → InRow (p.index+j) r) :
    outer55 n (edgeAt exit.index)-outer55 n (edgeAt p.index) +
      scaled55 exit.heights.base*suffixError n exit.index -
      scaled55 p.heights.base*suffixError n p.index ≤ scaled55 budget := by
  induction rows generalizing p budget with
  | nil =>
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true hs
    simp [scaled55]
  | cons r rs ih =>
    simp only [scan, Bool.and_eq_true] at hs
    have hnext : InRow p.index r := by simpa using hr 0 r rfl
    have hhead := row_balance hn hnext hP hA hC hs.1.1.2
    have htail := ih hs.2 (fun j row hrow => by
      have hh := hr (j+1) row (show (r::rs)[j+1]? = some row from hrow)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh)
    have hs' := of_decide_eq_true hs.1.2
    have hbudget := height_add r.debit (budget-r.debit)
    rw [Nat.add_sub_of_le hs'] at hbudget
    dsimp only at htail
    linarith only [hhead, htail, hbudget]

private theorem cover_balance {n : ℕ} (hn : InSlab n)
    (hP : OuterPriceTransfer) (hA : AnchorAbelInputs) (hC : CenteredPrimeInputs)
    {p exit : Port} {rows : List Chunk}
    (hs : splice exit p rows = true)
    (hc : rows.all (Chunk.check rayHeader) = true)
    (hr : ∀ c ∈ rows, c ∈ rayChunks) :
    outer55 n (edgeAt exit.index)-outer55 n (edgeAt p.index) +
      scaled55 exit.heights.base*suffixError n exit.index -
      scaled55 p.heights.base*suffixError n p.index ≤ scaled55 (rows.map Chunk.debit).sum := by
  induction rows generalizing p with
  | nil =>
    have h : p = exit := of_decide_eq_true hs
    subst exit
    simp [scaled55]
  | cons c rows ih =>
    simp only [splice, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [List.all_cons, Bool.and_eq_true] at hc
    obtain ⟨he, ht⟩ := hs
    subst p
    have hfirst := chunk_balance hn hP hA hC hc.1 (fun j r hj =>
      ⟨c, hr c (by simp), j, hj, rfl⟩)
    have hrest := ih ht hc.2 (fun c hc => hr c (by simp [hc]))
    simp only [List.map_cons, List.sum_cons, height_add]
    linarith only [hfirst, hrest]

theorem outer55_bound {n : ℕ} (hn : InSlab n) (hP : OuterPriceTransfer)
    (hA : AnchorAbelInputs) (hC : CenteredPrimeInputs) :
    outer55 n U55 ≤ scaled55 debitTotal := by
  have h := cover_balance hn hP hA hC raySplice_checked rayChunks_checked (fun _ h => h)
  have hstart : outer55 n (edgeAt 0) = 0 := by
    rw [edge_start]
    have he (m : ℕ) : factorsBetween m (Z55 n) (cut55 n b55) = ∅ := by
      ext q
      simp only [factorsBetween, mem_filter, notMem_empty, iff_false]
      exact fun h => h.2.2.not_ge h.2.1
    simp [outer55, avg55, he]
  have hstop : edgeAt rayStop.index = (U55 : ℝ) := edge_stop
  have he : suffixError n rayStop.index = 0 := by
    unfold suffixError
    rw [hstop]
    have hempty : primesIn (cut55 n U55) (y55 n) = ∅ := by
      ext q
      simp only [mem_primesIn, notMem_empty, iff_false]
      exact fun h => h.2.2.not_ge h.2.1
    have hU : (U55 : ℝ) ≠ 0 := by norm_num [U55,degree55,tau55]
    simp [weightedPrimeSuffix, weightedPrimeIntegral, hempty, hU]
  change outer55 n (edgeAt rayStop.index) - outer55 n (edgeAt 0) +
    scaled55 rayStop.heights.base*suffixError n rayStop.index -
    scaled55 Heights.zero.base*suffixError n 0 ≤ _ at h
  rw [hstop, hstart, he, rayDebit_checked] at h
  simpa [scaled55, Heights.base, Heights.zero] using h

/-- The [55,70] transfer at the exact checked budget. Its hypotheses are
the analytic inputs and their window transfers for this specific ray. -/
theorem p2_smooth5570_of_average (hL : LinearGreavesInputs) (hG : CorrectionGramShellInputs)
    (hM : SignedPeriodicInputs) (hX : MixedMomentInputs) (hW : WheelLayerInputs)
    (hS : AverageSquareTransfer) (hC : CenteredPrimeInputs) (hA : AnchorAbelInputs)
    (hGrant : PositiveRayInputs) (n : ℕ) (hn : InSlab n) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ ArithmeticFunction.cardFactors m ≤ 2 := by
  have hu := unit55_pos hn
  have hpay := outer55_bound hn (outerPrice_of_inputs hL hG hM hX hW hS) hA hC
  obtain ⟨hr, hm, hb⟩ := hGrant hC n hn
  have hvol : scaled55 debitTotal < scaled55 supplyFloor := by
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    exact_mod_cast rayBalance_checked
  have heq : avg55 n (linearLedger n) / unit55 n =
      root55 n + marks55 n - outer55 n U55 - bad55 n := by
    simp only [avg55, linearLedger, root55, marks55, outer55, bad55, y55,
      mul_sub, mul_add, sum_add_distrib, sum_sub_distrib, add_div, sub_div]
  have hfloor : scaled55 supplyFloor =
      (2.165110104557 : ℝ) + 0.148373650277 - 0.022211610242 := by
    norm_num [scaled55, supplyFloor, unitScale]
  have hpos : 0 < avg55 n (linearLedger n) := by
    apply (div_pos_iff_of_pos_right hu).mp
    rw [heq]
    linarith only [hr, hm, hb, hpay, hvol, hfloor]
  by_contra h
  apply hpos.not_ge
  unfold avg55
  apply sum_nonpos
  intro m hm
  have hwindow := mem_Ioo.mp hm
  have h₂ : ¬ ArithmeticFunction.cardFactors m ≤ 2 := fun h₂ => h ⟨m,hwindow.1,hwindow.2,h₂⟩
  have hpt := (hL n hn).1 m hm
  simp only [ite_eq_right h₂, mul_zero] at hpt
  exact mul_nonpos_of_nonneg_of_nonpos (averageWeight_nonneg hn m) hpt


end

end Legendre.P2.Smooth.Ray55
