import Legendre.P2.Fourier.OddGrid
import Legendre.P2.Fourier.OddBoxes
import Legendre.P2.Fourier.WindowBox

/-! The two odd orientations of the bilinear ledger price. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

private theorem odd_axes_le_half (mode : FourierMethod) (hmode : mode ≠ .ge)
    {l v H : ℝ} (hl : 0 < l)
    (ha : 0 ≤ (tau : ℝ)*v) (hb : 0 ≤ H-(tau : ℝ)*v)
    (hdec : FourierDecay mode l v H) :
    (tau : ℝ)*v ≤ 1/2 ∧ H-(tau : ℝ)*v ≤ 1/2 := by
  have h₁ := hdec.2 _ (PriceTerm.powers_mem .diagonal)
  have h₂ := hdec.2 _ (PriceTerm.powers_mem .constant)
  have hnegative (a : ℝ) (h : a*l ≤ -1) : a < 0 :=
    neg_of_mul_neg_left (h.trans_lt (by norm_num : (-1 : ℝ) < 0)) hl.le
  have hτ : (tau : ℝ) = 27/50 := by norm_num [tau]
  rw [hτ] at ha hb ⊢
  simp only [PriceTerm.powers, baseExponent, axes, ite_eq_right hmode] at h₁ h₂
  by_cases hm : mode = .d
  · norm_num [hm] at h₁ h₂
    have h₁' := hnegative _ h₁
    have h₂' := hnegative _ h₂
    exact ⟨by linarith only [h₂', hb], by linarith only [h₁', ha]⟩
  · norm_num [hm] at h₁ h₂
    have h₁' := hnegative _ h₁
    have h₂' := hnegative _ h₂
    exact ⟨by linarith only [h₁', hb], by linarith only [h₂', ha]⟩

private theorem primeBoxDensity_nonneg {l t Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hw : 18 ≤ (tau : ℝ)*t*l-1) : 0 ≤ primeBoxDensity l t Δ := by
  unfold primeBoxDensity epsilon
  have hpos : 0 < (tau : ℝ)*t*l-1 := by linarith
  exact le_min hΔ (le_min (by positivity) (by norm_num))

private theorem norm_sq_sum_le (I : Finset ℕ) (a : ℕ → ℝ) {C : ℝ}
    (ha : ∀ u ∈ I, |a u| ≤ C) :
    ∑ u ∈ I, (a u)^2 ≤ C^2*(I.card : ℝ) := by
  calc
    _ ≤ ∑ _u ∈ I, C^2 := by
      refine sum_le_sum fun u hu => ?_
      rw [← sq_abs (a u)]
      exact pow_le_pow_left₀ (abs_nonneg _) (ha u hu) _
    _ = _ := by simp [mul_comm]

/-- The odd divisor square-window price, for every `n` with `200 ≤ l ≤ log n²`. -/
theorem oddPrices (mode : FourierMethod) (hmode : mode ≠ .ge) (n : ℕ)
    (l t v H Δ : ℝ)
    (hl : 200 ≤ l) (hL : l ≤ Real.log ((n : ℝ)^2)) (ht : 0 < t) (htv : t < v)
    (hv : v ≤ (topExponent : ℝ)) (hσ : 0 < H/(tau : ℝ)-v)
    (hw : 18 ≤ (tau : ℝ)*t*l-1) (hdec : FourierDecay mode l v H)
    (hΔ : (∑ q ∈ outerPrimes ((tau : ℝ)*Real.log ((n : ℝ)^2)) t v, 1/(q : ℝ)) ≤ Δ)
    (hcount : ∀ M : ℝ, 0 < M →
      Set.Nonempty {q : ℕ | q ∈ outerPrimes ((tau : ℝ)*Real.log ((n : ℝ)^2)) t v ∧
        M/2 < (q : ℝ) ∧ (q : ℝ) ≤ M} →
      (((outerPrimes ((tau : ℝ)*Real.log ((n : ℝ)^2)) t v).filter
        (fun q : ℕ => M/2 < (q : ℝ) ∧ (q : ℝ) ≤ M)).card : ℝ) ≤
        M*(1/(2*((tau : ℝ)*t*l-1))+2*epsilon ((tau : ℝ)*t*l-1)))
    (D : Finset ℕ) (c : ℕ → ℝ)
    (hD : ∀ d ∈ D, d % 2 = 1 ∧ (d : ℝ) < (supportFactor : ℝ) *
        Real.exp ((H/(tau : ℝ)-v)*((tau : ℝ)*Real.log ((n : ℝ)^2))) ∧ |c d| ≤ 1) :
    let L := Real.log ((n : ℝ)^2)
    let ell := (tau : ℝ)*L
    ell/shortLength n * (∑ q ∈ outerPrimes ell t v, ((topExponent : ℝ)-Real.log q/ell) *
      oddError n q D c) ≤ fourierPrice mode l t v H Δ 1 0 := by
  classical
  let L := Real.log ((n : ℝ)^2)
  let ell := (tau : ℝ)*L
  let a := (tau : ℝ)*v
  let b := H-a
  let U := Real.exp (a*L)
  let V := (supportFactor : ℝ)*Real.exp (b*L)
  let Q := outerPrimes ell t v
  let D₀ := D.filter (fun d => d < 128)
  let D₁ := D.filter (fun d => ¬ d < 128)
  let w (q : ℕ) := (topExponent : ℝ)-Real.log q/ell
  let W := (topExponent : ℝ)-t
  let δ := primeBoxDensity l t Δ
  let x : ℝ := if mode = .d then 0.26 else δ
  let y : ℝ := if mode = .d then δ else 0.26
  let F (q d : ℕ) := w q*c d *
    residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) (2*q*d) (q*d)
  let S₀ := ∑ q ∈ Q, w q * oddError n q D₀ c
  let S₁ := ∑ q ∈ Q, w q * oddError n q D₁ c
  have hl' : 0 < l := by linarith
  have hL₀ : 200 ≤ L := hl.trans hL
  have hL' : 0 < L := by linarith
  have hτ : 0 < (tau : ℝ) := by norm_num [tau]
  have hell : 0 < ell := mul_pos hτ hL'
  have hW : 0 ≤ W := sub_nonneg.mpr (htv.le.trans hv)
  have hΔ₀ : 0 ≤ Δ := (sum_nonneg fun _ _ => by positivity).trans hΔ
  have hδ : 0 ≤ δ := primeBoxDensity_nonneg hΔ₀ hw
  have hx : 0 ≤ x := by
    by_cases hm : mode = .d
    · simpa [x, hm] using (by norm_num : (0 : ℝ) ≤ 0.26)
    · simpa [x, hm] using hδ
  have hy : 0 ≤ y := by
    by_cases hm : mode = .d
    · simpa [y, hm] using hδ
    · simpa [y, hm] using (by norm_num : (0 : ℝ) ≤ 0.26)
  have ⟨hn, _, _⟩ := windowScale_bounds hL₀
  have hn' : 0 < (n : ℝ) := by linarith
  have hnNat : 0 < n := by exact_mod_cast hn'
  have hq (q : ℕ) (hq : q ∈ Q) :
      q.Prime ∧ Real.exp ((tau : ℝ)*t*L) ≤ (q : ℝ) ∧ (q : ℝ) ≤ U ∧ |w q| ≤ W := by
    obtain ⟨hp,hlo,hhi⟩ := Greaves.mem_primesIn.mp hq
    have htE : (tau : ℝ)*t*L = ell*t := by dsimp only [ell]; ring
    have hvE : a*L = ell*v := by dsimp only [ell, a]; ring
    have hlq : ell*t ≤ Real.log q := by
      rw [← Real.log_exp (ell*t)]
      exact Real.log_le_log (Real.exp_pos _) hlo
    have hqv : Real.log q ≤ ell*v := by
      rw [← Real.log_exp (ell*v)]
      exact Real.log_le_log (by exact_mod_cast hp.pos) hhi.le
    have hw₁ : 0 ≤ w q := by
      dsimp [w]
      have hqv' : Real.log q/ell ≤ v := (div_le_iff₀ hell).2 (by rwa [mul_comm v ell])
      exact sub_nonneg.mpr (hqv'.trans hv)
    have hw₂ : w q ≤ W := by
      have htq : t ≤ Real.log q/ell := (le_div_iff₀ hell).2 (by rwa [mul_comm t ell])
      exact sub_le_sub_left htq _
    refine ⟨hp, ?_, ?_, (abs_of_nonneg hw₁).trans_le hw₂⟩
    · rwa [htE]
    · simpa only [U, hvE] using hhi.le
  have hq₀ (q : ℕ) (hqQ : q ∈ Q) : (128 : ℝ) ≤ q := by
    have hlarge : 19 ≤ (tau : ℝ)*t*L := by
      have h := mul_le_mul_of_nonneg_left hL (mul_nonneg hτ.le ht.le)
      linarith only [h,hw]
    have h := Real.exp_le_exp.mpr (show 7*Real.log 2 ≤ (tau : ℝ)*t*L by
      linarith [hlarge,Real.log_two_lt_d9])
    have htwo : Real.exp (7*Real.log 2) = 128 := by
      rw [show Real.exp (7*Real.log 2) = Real.exp (Real.log 2)^7 from Real.exp_nat_mul _ 7,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [htwo] at h
    exact h.trans (hq q hqQ).2.1
  have hd (d : ℕ) (hd : d ∈ D₁) : 0 < d ∧ (d : ℝ) ≤ V := by
    obtain ⟨hdD, hsmall⟩ := mem_filter.mp hd
    refine ⟨by omega, ?_⟩
    have he : (H/(tau : ℝ)-v)*ell = b*L := by
      dsimp only [ell, b, a]
      rw [← mul_assoc, sub_mul, div_mul_cancel₀ _ hτ.ne']
      ring
    have hdlt : (d : ℝ) < (supportFactor : ℝ)*Real.exp ((H/(tau : ℝ)-v)*ell) :=
      (hD d hdD).2.1
    simpa only [V, he] using hdlt.le
  have hQaxes (q : ℕ) (hqQ : q ∈ Q) : 0 < q ∧ (q : ℝ) ≤ U :=
    ⟨(hq q hqQ).1.pos,(hq q hqQ).2.2.1⟩
  have ha₀ : 0 ≤ a := mul_nonneg hτ.le (ht.trans htv).le
  have hb₀ : 0 ≤ b := by
    have h := (lt_div_iff₀ hτ).mp (sub_pos.mp hσ)
    change 0 ≤ H-(tau : ℝ)*v
    exact sub_nonneg.mpr (by simpa only [mul_comm v (tau : ℝ)] using h.le)
  obtain ⟨haHalf,hbHalf⟩ := odd_axes_le_half mode hmode hl' ha₀ hb₀ hdec
  have haL : a*L ≤ L/2 := by
    rw [show L/2 = (1/2 : ℝ)*L by ring]
    exact mul_le_mul_of_nonneg_right (show a ≤ 1/2 from haHalf) hL'.le
  have hbL : b*L ≤ L/2 := by
    rw [show L/2 = (1/2 : ℝ)*L by ring]
    exact mul_le_mul_of_nonneg_right (show b ≤ 1/2 from hbHalf) hL'.le
  have hExp : Real.exp (L/2) = n := exp_logSquare_half hnNat
  have hU : U ≤ n := by
    change Real.exp (a*L) ≤ n
    rw [← hExp]
    exact Real.exp_le_exp.mpr haL
  have hV : V ≤ n := by
    have h₁ : (supportFactor : ℝ) ≤ 1 := by norm_num [supportFactor]
    calc
      _ ≤ Real.exp (b*L) := mul_le_of_le_one_left (Real.exp_pos _).le h₁
      _ ≤ _ := by
        rw [← hExp]
        exact Real.exp_le_exp.mpr hbL
  have hLog : Real.log (n : ℝ) = L/2 := by
    rw [← hExp, Real.log_exp]
  have hF₁ : S₁ = ∑ q ∈ Q, ∑ d ∈ D₁, F q d := by simp [S₁,F,oddError,mul_sum,mul_assoc]
  have hF : ∑ q ∈ Q, w q*oddError n q D c = S₀+S₁ := by
    simp only [S₀,S₁,oddError,D₀,D₁, mul_sum]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun q _ => (sum_filter_add_sum_filter_not D (fun d => d < 128) _).symm
  have hbox (u d : ℕ) (hu : u ∈ Q.image (dyadicIndex U)) (hd' : d ∈ D₁.image (dyadicIndex V)) :
      let I := dyadicFiber Q U u
      let J := dyadicFiber D₁ V d
      let M := dyadicTop U u
      let N := dyadicTop V d
      |∑ q ∈ I, ∑ d ∈ J, F q d| / (2*n) ≤ W *
        (if mode = .d then normalizedBoxPrice false L N M 1 0.26 x y
          else normalizedBoxPrice false L M N 1 0.26 x y) := by
    dsimp only
    let I := dyadicFiber Q U u
    let J := dyadicFiber D₁ V d
    let M := dyadicTop U u
    let N := dyadicTop V d
    have hi : ∀ q ∈ I, M/2 < (q : ℝ) ∧ (q : ℝ) ≤ M :=
      fun q hq' => dyadicFiber_mem Q U u hQaxes hq'
    have hj : ∀ d ∈ J, N/2 < (d : ℝ) ∧ (d : ℝ) ≤ N :=
      fun m hm => dyadicFiber_mem D₁ V d hd hm
    have hI₀ : I.Nonempty := by
      obtain ⟨q, hqQ, hqu⟩ := mem_image.mp hu
      exact ⟨q, mem_filter.mpr ⟨hqQ,hqu⟩⟩
    have hJ₀ : J.Nonempty := by
      obtain ⟨m, hmD, hm⟩ := mem_image.mp hd'
      exact ⟨m,mem_filter.mpr ⟨hmD,hm⟩⟩
    obtain ⟨q,hqI⟩ := hI₀
    obtain ⟨m,hmJ⟩ := hJ₀
    have hM : 128 ≤ M := (hq₀ q (mem_filter.mp hqI).1).trans (hi q hqI).2
    have hN : 128 ≤ N := by
      have h : 128 ≤ m := Nat.le_of_not_gt (mem_filter.mp (mem_filter.mp hmJ).1).2
      exact (Nat.cast_le.mpr h).trans (hj m hmJ).2
    have htop (X : ℝ) (j : ℕ) (hX : 0 ≤ X) : dyadicTop X j ≤ X :=
      div_le_self hX (one_le_pow₀ (by norm_num))
    have hM' : 1+Real.log M ≤ L := by
      have h := Real.log_le_log (show 0 < M by linarith) ((htop U u (by positivity)).trans hU)
      rw [hLog] at h
      linarith
    have hN' : 1+Real.log N ≤ L := by
      have h := Real.log_le_log (show 0 < N by linarith) ((htop V d (by positivity)).trans hV)
      rw [hLog] at h
      linarith
    have hiOdd (q : ℕ) (hq' : q ∈ I) : q % 2 = 1 := by
      have hQq := (mem_filter.mp hq').1
      have hneq : q ≠ 2 := by
        have h := hq₀ q hQq
        intro he
        norm_num [he] at h
      exact (Nat.odd_iff.mp ((hq q hQq).1.odd_of_ne_two hneq))
    have hjOdd (m : ℕ) (hm' : m ∈ J) : m % 2 = 1 :=
      (hD m (mem_filter.mp (mem_filter.mp hm').1).1).1
    have hIc : (I.card : ℝ) ≤ δ*M := by
      rw [mul_comm δ M]
      dsimp only [δ, primeBoxDensity]
      apply prime_box_card_le hM I (fun q hq' => ⟨hiOdd q hq',hi q hq'⟩)
      · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans hΔ
      · have hSub : I ⊆ Q.filter (fun q => M/2 < (q : ℝ) ∧ (q : ℝ) ≤ M) :=
          fun q hq' => mem_filter.mpr ⟨(mem_filter.mp hq').1,hi q hq'⟩
        exact (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans
          (hcount M (by linarith) ⟨q,(mem_filter.mp hqI).1,hi q hqI⟩)
    have hJc : (J.card : ℝ) ≤ 0.26*N := by
      have hsub : J ⊆ lattice (by decide : 0 < (2 : ℕ)) 1 N := by
        intro m hm'
        exact (mem_lattice (by decide : 0 < (2 : ℕ)) (r := 1) (by norm_num; linarith)).2
          ⟨hj m hm',m/2,by have := hjOdd m hm'; omega⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (odd_lattice_card_le hN)
    have hw' : ∑ q ∈ I, (w q)^2 ≤ W^2*δ*M :=
      (norm_sq_sum_le I w (fun q hq' => (hq q (mem_filter.mp hq').1).2.2.2)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hIc (sq_nonneg _))
    have hc' : ∑ d ∈ J, (c d)^2 ≤ 1^2*0.26*N :=
      (norm_sq_sum_le J c (fun d hd' => (hD d (mem_filter.mp (mem_filter.mp hd').1).1).2.2)).trans
        (by simpa only [one_pow, one_mul] using hJc)
    change |∑ q ∈ I, ∑ m ∈ J, F q m|/(2*n) ≤
      W*(if mode = .d then normalizedBoxPrice false L N M 1 0.26 x y
        else normalizedBoxPrice false L M N 1 0.26 x y)
    by_cases hm : mode = .d
    · have h := odd_window_box_le n J I c w N M 0.26 δ 1 W hL₀ hN hM
        (by norm_num) hδ (by norm_num) hW hM'
        (fun u hu => ⟨(hj u hu).1,(hj u hu).2,hjOdd u hu⟩) hi hIc hc' hw'
      have hflip (m q : ℕ) :
          c m*w q*residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) (2*m*q) (m*q) = F q m := by
        dsimp only [F]
        rw [show (2 : ℝ)*m*q = 2*q*m by ring, mul_comm (m : ℝ) q, mul_comm (c m) (w q)]
      have hx' : x = 0.26 := ite_eq_left hm
      have hy' : y = δ := ite_eq_left hm
      rw [sum_comm (s := I) (t := J), ite_eq_left hm, hx', hy']
      simpa only [hflip, one_mul] using h
    · have h := odd_window_box_le n I J w c M N δ 0.26 W 1 hL₀ hM hN
        hδ (by norm_num) hW (by norm_num) hN'
        (fun u hu => ⟨(hi u hu).1,(hi u hu).2,hiOdd u hu⟩) hj hJc hw' hc'
      have hx' : x = δ := ite_eq_right hm
      have hy' : y = 0.26 := ite_eq_right hm
      rw [ite_eq_right hm, hx', hy']
      simpa only [F, mul_one] using h
  let R (u d : ℕ) :=
    if mode = .d then normalizedBoxPrice false L (dyadicTop V d) (dyadicTop U u) 1 0.26 x y
    else normalizedBoxPrice false L (dyadicTop U u) (dyadicTop V d) 1 0.26 x y
  let UJ := Q.image (dyadicIndex U)
  let VJ := D₁.image (dyadicIndex V)
  let box (u d : ℕ) := ∑ q ∈ dyadicFiber Q U u, ∑ m ∈ dyadicFiber D₁ V d, F q m
  let S := ∑ k : PriceTerm, k.multiplier false 0.26 x y * l^k.polynomialPower *
    (supportFactor : ℝ)^(max 0 (k.powers.2.2 : ℝ))*k.scale mode l t v H 1 0
  have hb₁ : |S₁|/(2*n) ≤ W*(∑ u ∈ UJ, ∑ d ∈ VJ, R u d) := by
    rw [hF₁, dyadic_partition Q D₁ U V F]
    change |∑ u ∈ UJ, ∑ d ∈ VJ, box u d|/(2*n) ≤ _
    have hb : |∑ u ∈ UJ, ∑ d ∈ VJ, box u d| ≤ ∑ u ∈ UJ, ∑ d ∈ VJ, |box u d| :=
      (abs_sum_le_sum_abs (fun u => ∑ d ∈ VJ, box u d) UJ).trans
        (sum_le_sum fun u _ => abs_sum_le_sum_abs (box u) VJ)
    apply (div_le_div_of_nonneg_right hb (mul_nonneg (by norm_num) hn'.le)).trans
    simp only [sum_div, mul_sum]
    exact sum_le_sum fun u hu => sum_le_sum fun d hd' => hbox u d hu hd'
  let K (k : PriceTerm) (u d : ℕ) :=
    if mode = .d then k.monomial L (dyadicTop V d) (dyadicTop U u) 1
    else k.monomial L (dyadicTop U u) (dyadicTop V d) 1
  have hR (u d : ℕ) : R u d = ∑ k : PriceTerm,
      k.multiplier false 0.26 x y * L^k.polynomialPower*K k u d := by
    by_cases hm : mode = .d <;> simp [R,K,hm,normalizedBoxPrice_eq_sum _ _ _ _ _ _ _ _ hL'.le hx hy]
  have hRsum :
      L*(∑ u ∈ UJ, ∑ d ∈ VJ, R u d) =
        ∑ k : PriceTerm, k.multiplier false 0.26 x y *
          (L^(1+k.polynomialPower) * ∑ u ∈ UJ, ∑ d ∈ VJ, K k u d) := by
    simp_rw [hR]
    simp_rw [sum_comm (s := VJ) (t := (univ : Finset PriceTerm))]
    rw [sum_comm (s := UJ) (t := (univ : Finset PriceTerm))]
    simp_rw [← mul_sum]
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [Real.rpow_add hL', Real.rpow_one]
    ring
  have hgrid : L*(∑ u ∈ UJ, ∑ d ∈ VJ, R u d) ≤ S := by
    rw [hRsum]
    apply sum_le_sum fun k _ => ?_
    have h := odd_grid_sum_le mode hmode k l L t v H Q D₁ hl' hL htv hdec
      (fun q hq' => (hq q hq').2.1)
    exact (mul_le_mul_of_nonneg_left h (PriceTerm.multiplier_nonneg k false 0.26 x y hy)).trans_eq
      (by ring)
  have hmain : L*(|S₁|/(2*n)) ≤ W*S := by
    calc
      _ ≤ L*(W*(∑ u ∈ UJ, ∑ d ∈ VJ, R u d)) := mul_le_mul_of_nonneg_left hb₁ hL'.le
      _ = W*(L*(∑ u ∈ UJ, ∑ d ∈ VJ, R u d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgrid hW
  have htiny₀ : |S₀| ≤ 64*W*U*Δ :=
    tiny_odd_box_le n hnNat Q D₀ w c hW (Real.exp_pos _)
      (fun q hq' => ⟨(hQaxes q hq').1,(hQaxes q hq').2,(hq q hq').2.2.2⟩) hΔ
      (fun d hd' => ⟨(hD d (mem_filter.mp hd').1).1,(mem_filter.mp hd').2,
        (hD d (mem_filter.mp hd').1).2.2⟩)
  have htinyExp : L*Real.exp ((a-1/2)*L) ≤ l*Real.exp ((a-1/2)*l) := by
    simpa only [Real.rpow_one] using rpow_mul_exp_le_at_left (P := 1) (E := a-1/2) hl' hL
      (by norm_num) (by dsimp only [a]; linarith only [hdec.1 hmode])
  let tiny := 64*l*Δ*Real.exp ((a-1/2)*l)
  have htiny : L*(|S₀|/(2*n)) ≤ W*tiny := by
    have he : U/(n : ℝ) = Real.exp ((a-1/2)*L) := by
      dsimp [U]
      rw [← hExp, ← Real.exp_sub]
      congr 1
      dsimp [L]
      ring
    calc
      _ ≤ L*(64*W*U*Δ/(2*n)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right htiny₀ (mul_nonneg (by norm_num) hn'.le)) hL'.le
      _ = (32*W*Δ)*(L*Real.exp ((a-1/2)*L)) := by rw [← he]; ring
      _ ≤ (32*W*Δ)*(l*Real.exp ((a-1/2)*l)) :=
        mul_le_mul_of_nonneg_left htinyExp (mul_nonneg (mul_nonneg (by norm_num) hW) hΔ₀)
      _ ≤ _ := by
        dsimp only [tiny]
        nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hW hl'.le) hΔ₀)
          (Real.exp_nonneg ((a-1/2)*l))]
  have hτδ : 0 ≤ (tau : ℝ)/(1-(delta : ℝ)) := by norm_num [tau,delta]
  have hprice : fourierPrice mode l t v H Δ 1 0 =
      W*(tau : ℝ)/(1-(delta : ℝ))*(S+tiny) := by
    have hmode' : (mode == .ge) = false := beq_false_of_ne hmode
    have h := fourierPrice_eq_sum mode l t v H Δ 1 0 hl'.le hΔ₀ hw
    simp only [hmode', Bool.false_eq_true, ite_false] at h
    by_cases hm : mode = .d <;>
      simpa [S,x,y,W,tiny,a,δ,hm] using h
  rw [hprice]
  change ell/shortLength n * (∑ q ∈ Q, w q*oddError n q D c) ≤ _
  rw [hF]
  have hnorm : ell/shortLength n = ((tau : ℝ)/(1-(delta : ℝ)))*L/(2*n) := by
    dsimp only [ell, shortLength]
    rw [div_mul_eq_mul_div, div_div, show (delta : ℝ) = 0.27 by norm_num [delta]]
  rw [hnorm]
  calc
    _ ≤ ((tau : ℝ)/(1-(delta : ℝ)))*L/(2*n)*(|S₀|+|S₁|) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_abs_self _))
        (div_nonneg (mul_nonneg hτδ hL'.le) (mul_nonneg (by norm_num) hn'.le))
    _ = ((tau : ℝ)/(1-(delta : ℝ)))*(L*(|S₀|/(2*n))+L*(|S₁|/(2*n))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add htiny hmain) hτδ).trans_eq (by ring)

end
end Legendre.P2.Fourier
