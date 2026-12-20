import Legendre.P2.Fourier.GeBoxes

/-! The g,e orientation of the bilinear ledger price. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

/-- The normalized Selberg square price on every square window with
`L ≥ l ≥ 200`. -/
theorem gePrices (n : ℕ) (l t v H Δ c G J : ℝ)
    (hl : 200 ≤ l) (hL : l ≤ Real.log ((n : ℝ)^2)) (ht : 0 < t) (htv : t < v)
    (hv : v ≤ (topExponent : ℝ)) (hdec : FourierDecay .ge l v H)
    (hw : 18 ≤ (tau : ℝ)*t*l-1)
    (hΔ : (∑ q ∈ outerPrimes ((tau : ℝ)*Real.log ((n : ℝ)^2)) t v, 1/(q : ℝ)) ≤ Δ)
    (_hc : 0 < c) (hct : c ≤ t) (hG : 0 < G) (hJ : 0 ≤ J) :
    let L := Real.log ((n : ℝ)^2)
    let ell := (tau : ℝ)*L
    let R := Real.exp ((H/(tau : ℝ)-v)*ell/2-J)
    let z := Real.exp (c*ell)
    1 < R → G*ell ≤ Selberg.gram (Selberg.support R z) →
    ell/shortLength n * (∑ q ∈ outerPrimes ell t v, ((topExponent : ℝ)-Real.log q/ell) *
      geError n q R z) ≤ fourierPrice .ge l t v H Δ G J := by
  classical
  intro L ell R z hRadius hGram
  let a := (axes .ge v H).1
  let b := (axes .ge v H).2
  let T := Real.exp (v*ell)
  let K := G*ell
  let Q := outerPrimes ell t v
  let W := (topExponent : ℝ)-t
  let w (q : ℕ) := (topExponent : ℝ)-Real.log q/ell
  let S := Selberg.support R z
  let P := Greaves.primesBelow R
  let M := ⌈R⌉₊
  let E (g : ℕ) := (Icc 1 M).filter (fun e => Squarefree (g*e) ∧ (g*e).primeFactors ⊆ P)
  let D (g e : ℕ) := geAxis S M g e
  let Q' (g e : ℕ) := productAxis Q (D g e)
  let U₀ (g e : ℕ) := T*R/(↑(g*e : ℕ) : ℝ)
  let V₀ (g e : ℕ) := R/(↑(g*e : ℕ) : ℝ)
  let U (g e : ℕ) := (Q' g e).image (dyadicIndex (U₀ g e))
  let V (g e : ℕ) := (D g e).image (dyadicIndex (V₀ g e))
  let coeff (g e d : ℕ) := Selberg.weight S (g*e*d)
  let F (g e p d : ℕ) := productWeight Q (D g e) w (coeff g e) p * coeff g e d *
    residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) (g*e^2*p*d) 0
  let box (g e u j : ℕ) :=
    ∑ p ∈ dyadicFiber (Q' g e) (U₀ g e) u, ∑ d ∈ dyadicFiber (D g e) (V₀ g e) j,
      F g e p d
  let A := ∑ q ∈ Q, w q*geError n q R z
  let C := ∑ k : PriceTerm,
    k.multiplier true 1 Δ 1 * l^k.polynomialPower * k.scale .ge l t v H G J
  have hl' : (0 : ℝ) < l := by linarith
  have hL₀ : 200 ≤ L := hl.trans hL
  have hL' : 0 < L := by linarith
  have hτ : (0 : ℝ) < (tau : ℝ) := by norm_num [tau]
  have hell : 0 < ell := mul_pos hτ hL'
  have hK : 0 < K := mul_pos hG hell
  have hΔ₀ : 0 ≤ Δ := (sum_nonneg fun _ _ => by positivity).trans hΔ
  have hW : 0 ≤ W := sub_nonneg.mpr (htv.le.trans hv)
  have ⟨hn,_,_⟩ := windowScale_bounds hL₀
  have hn' : (0 : ℝ) < n := by linarith
  have hnNat : 0 < n := by exact_mod_cast hn'
  have hR_eq : R = Real.exp (b*L-J) := by
    dsimp [R,b,axes,ell]
    congr 1
    rw [← mul_assoc, sub_mul, div_mul_cancel₀ _ hτ.ne']
    ring
  have hTR_eq : T*R = Real.exp (a*L-J) := by
    rw [hR_eq, show T = Real.exp (v*ell) by rfl, ← Real.exp_add]
    dsimp [a,b,axes,ell]
    congr 1
    ring
  have hbHalf : b ≤ 1/2 := by
    have h := hdec.2 _ (PriceTerm.powers_mem .harmonic)
    norm_num [baseExponent, PriceTerm.powers, axes] at h
    have hneg := neg_of_mul_neg_left (h.trans_lt (by norm_num : -(3/2 : ℝ) < 0)) hl'.le
    have hv' : 0 ≤ (tau : ℝ)*v := mul_nonneg hτ.le (ht.trans htv).le
    norm_num [b, axes, tau] at hv' ⊢
    linarith only [hneg,hv']
  have hR' : R ≤ n := by
    rw [hR_eq, ← exp_logSquare_half hnNat]
    apply Real.exp_le_exp.mpr
    change b*L-J ≤ L/2
    linarith only [mul_le_mul_of_nonneg_right hbHalf hL'.le, hJ]
  have hQ (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ z ≤ (q : ℝ) ∧ (q : ℝ) ≤ T ∧ |w q| ≤ W := by
    obtain ⟨hp,hlo,hhi⟩ := Greaves.mem_primesIn.mp hq
    have hqv : Real.log q ≤ ell*v := by
      rw [← Real.log_exp (ell*v)]
      exact Real.log_le_log (by exact_mod_cast hp.pos) hhi.le
    have hqt : ell*t ≤ Real.log q := by
      rw [← Real.log_exp (ell*t)]
      exact Real.log_le_log (Real.exp_pos _) hlo
    have hct' : c*ell ≤ ell*t := (mul_le_mul_of_nonneg_right hct hell.le).trans_eq (mul_comm t ell)
    have hqz : z ≤ q := (Real.exp_le_exp.mpr hct').trans hlo
    have hqv' : Real.log q/ell ≤ v := (div_le_iff₀ hell).2 (by rwa [mul_comm v ell])
    have h₁ : 0 ≤ w q := sub_nonneg.mpr (hqv'.trans hv)
    have h₂ : w q ≤ W := sub_le_sub_left ((le_div_iff₀ hell).2 (by simpa [mul_comm] using hqt)) _
    exact ⟨hp,hqz,by simpa [T,mul_comm] using hhi.le,(abs_of_nonneg h₁).trans_le h₂⟩
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Greaves.mem_primesIn.mp hp).1
  have hEmpty (g e : ℕ) (h : ¬(Squarefree (g*e) ∧ (g*e).primeFactors ⊆ P)) : D g e = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨d,hd⟩
    have hdS := (mem_filter.mp hd).2
    have hsq := Selberg.support_squarefree _ hdS
    exact h ⟨Squarefree.of_mul_left hsq,
      (Nat.primeFactors_mono (dvd_mul_right (g*e) d) hsq.ne_zero).trans
        (selberg_primesBelow hdS)⟩
  have hsplit :
      A = ∑ g ∈ Icc 1 M, ∑ e ∈ E g, (ArithmeticFunction.moebius e : ℝ) *
        ∑ u ∈ U g e, ∑ j ∈ V g e, box g e u j := by
    unfold A
    rw [geError_eq_separated]
    refine sum_congr rfl fun g hg => ?_
    dsimp only [E]
    rw [sum_filter]
    refine sum_congr rfl fun e he => ?_
    split
    · change (ArithmeticFunction.moebius e : ℝ) *
          (∑ p ∈ Q' g e, ∑ v ∈ D g e, F g e p v) =
        (ArithmeticFunction.moebius e : ℝ) * ∑ u ∈ U g e, ∑ j ∈ V g e, box g e u j
      exact congrArg (fun x : ℝ => (ArithmeticFunction.moebius e : ℝ)*x)
        (dyadic_partition (Q' g e) (D g e) (U₀ g e) (V₀ g e) (F g e))
    · change (ArithmeticFunction.moebius e : ℝ) * (∑ p ∈ Q' g e, ∑ v ∈ D g e, F g e p v) = _
      rw [hEmpty g e (by assumption)]
      simp
  let B (g e u j : ℕ) :=
    normalizedBoxPrice true L (dyadicTop (U₀ g e) u) (dyadicTop (V₀ g e) j) (g*e^2) 1 Δ 1
  let C₀ (g e : ℕ) := eulerMoment P (g*e)
  let Fee := ∑ g ∈ Icc 1 M, ∑ e ∈ E g, C₀ g e *
    ∑ u ∈ U g e, ∑ j ∈ V g e, shellGram u*shellGram j*B g e u j
  have hBox (g e u j : ℕ) (he : e ∈ E g) (hu : u ∈ U g e) (hj : j ∈ V g e) :
      |box g e u j|/(2*n) ≤ (W/K^2)*(C₀ g e*(shellGram u*shellGram j*B g e u j)) := by
    have hE := (mem_filter.mp he).2
    obtain ⟨p,hp,hr⟩ := mem_image.mp hu
    obtain ⟨d,hd,hs⟩ := mem_image.mp hj
    have hI : (dyadicFiber (Q' g e) (U₀ g e) u).Nonempty := ⟨p,mem_filter.mpr ⟨hp,hr⟩⟩
    have hD : (dyadicFiber (D g e) (V₀ g e) j).Nonempty := ⟨d,mem_filter.mpr ⟨hd,hs⟩⟩
    exact (ge_dyadic_box_le n g e u j Q w R z T K W Δ hL₀ hRadius (by positivity) hK hW
      hGram hE.1 hE.2 hQ hΔ hR' hI hD).trans_eq (by dsimp [B,C₀]; ring)
  have hA : |A|/(2*n) ≤ (W/K^2)*Fee := by
    rw [hsplit]
    have hh (g e : ℕ) :
        |(ArithmeticFunction.moebius e : ℝ)*(∑ u ∈ U g e, ∑ j ∈ V g e, box g e u j)| ≤
          ∑ u ∈ U g e, ∑ j ∈ V g e, |box g e u j| := by
      have hμ : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hμ).trans ?_
      exact (abs_sum_le_sum_abs (fun u => ∑ j ∈ V g e, box g e u j) (U g e)).trans
        (sum_le_sum fun u _ => abs_sum_le_sum_abs (box g e u) (V g e))
    have ht :
        |∑ g ∈ Icc 1 M, ∑ e ∈ E g, (ArithmeticFunction.moebius e : ℝ) *
          ∑ u ∈ U g e, ∑ j ∈ V g e, box g e u j| ≤
            ∑ g ∈ Icc 1 M, ∑ e ∈ E g, ∑ u ∈ U g e, ∑ j ∈ V g e, |box g e u j| := by
      exact (abs_sum_le_sum_abs (fun g => ∑ e ∈ E g, (ArithmeticFunction.moebius e : ℝ) *
          ∑ u ∈ U g e, ∑ j ∈ V g e, box g e u j) (Icc 1 M)).trans
        (sum_le_sum fun g _ => (abs_sum_le_sum_abs (fun e => (ArithmeticFunction.moebius e : ℝ) *
          ∑ u ∈ U g e, ∑ j ∈ V g e, box g e u j) (E g)).trans (sum_le_sum fun e _ => hh g e))
    refine (div_le_div_of_nonneg_right ht (mul_nonneg (by norm_num) hn'.le)).trans ?_
    simp only [Fee, mul_sum, sum_div]
    exact sum_le_sum fun g _ => sum_le_sum fun e he => sum_le_sum fun u hu =>
      sum_le_sum fun j hj => (hBox g e u j he hu hj).trans_eq (by ring)
  let Fm (k : PriceTerm) (g e u j : ℕ) :=
    k.monomial L (dyadicTop (U₀ g e) u) (dyadicTop (V₀ g e) j) (g*e^2)
  let Fc (k : PriceTerm) :=
    ∑ g ∈ Icc 1 M, ∑ e ∈ E g, C₀ g e *
      ∑ u ∈ U g e, ∑ j ∈ V g e, shellGram u*shellGram j*Fm k g e u j
  have hFee : L/K^2*Fee =
      ∑ k : PriceTerm, k.multiplier true 1 Δ 1 * ((L^(1+k.polynomialPower)/K^2)*Fc k) := by
    simp_rw [Fee,B,normalizedBoxPrice_eq_sum _ _ _ _ _ _ _ _ hL'.le hΔ₀ zero_le_one]
    simp_rw [mul_sum, sum_comm (s := V _ _) (t := (univ : Finset PriceTerm)),
      sum_comm (s := U _ _) (t := (univ : Finset PriceTerm)),
      sum_comm (s := E _) (t := (univ : Finset PriceTerm)),
      sum_comm (s := Icc 1 M) (t := (univ : Finset PriceTerm))]
    refine sum_congr rfl fun k _ => ?_
    simp_rw [Fc,mul_sum]
    refine sum_congr rfl fun g _ => sum_congr rfl fun e _ => sum_congr rfl fun u _ =>
      sum_congr rfl fun j _ => ?_
    rw [Real.rpow_add hL', Real.rpow_one]
    unfold Fm
    ring
  have hTb : T*Real.exp ((axes .ge v H).2*L-J) = Real.exp ((axes .ge v H).1*L-J) := by
    show T*Real.exp (b*L-J) = Real.exp (a*L-J)
    rw [← hR_eq]
    exact hTR_eq
  have hFee' : L/K^2*Fee ≤ C := by
    rw [hFee]
    refine sum_le_sum fun k _ => ?_
    have h := ge_grid_sum_le k l L v H G J P (Icc 1 M) U V hl' hL hG hP hdec
    have heq : k.scale .ge l 0 v H G J = k.scale .ge l t v H G J := by
      unfold PriceTerm.scale fourierScale
      simp
    rw [mul_assoc (k.multiplier true 1 Δ 1) (l^k.polynomialPower)]
    apply mul_le_mul_of_nonneg_left _ (PriceTerm.multiplier_nonneg k true 1 Δ 1 zero_le_one)
    simpa [K,ell,Fc,C₀,E,Fm,U₀,V₀,hTb,hR_eq,heq,mul_assoc,b] using h
  have hPrice :
      fourierPrice .ge l t v H Δ G J = W*(tau : ℝ)/(1-(delta : ℝ))*C := by
    simpa [W,C] using fourierPrice_eq_sum .ge l t v H Δ G J hl'.le hΔ₀ hw
  have hnorm : ell/shortLength n = ((tau : ℝ)/(1-(delta : ℝ)))*L/(2*n) := by
    dsimp only [ell, shortLength]
    rw [div_mul_eq_mul_div, div_div, show (delta : ℝ) = 0.27 by norm_num [delta]]
  have hτ' : 0 ≤ (tau : ℝ)/(1-(delta : ℝ)) := by norm_num [tau,delta]
  have hτL := mul_nonneg hτ' hL'.le
  change ell/shortLength n * A ≤ _
  rw [hnorm,hPrice]
  calc
    _ ≤ ((tau : ℝ)/(1-(delta : ℝ)))*L/(2*n)*|A| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg hτL (mul_nonneg (by norm_num) hn'.le))
    _ = ((tau : ℝ)/(1-(delta : ℝ)))*L*(|A|/(2*n)) := by ring
    _ ≤ ((tau : ℝ)/(1-(delta : ℝ)))*L*((W/K^2)*Fee) :=
      mul_le_mul_of_nonneg_left hA hτL
    _ = (((tau : ℝ)/(1-(delta : ℝ)))*W)*(L/K^2*Fee) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hFee' (mul_nonneg hτ' hW)).trans_eq (by ring)

end
end Legendre.P2.Fourier
