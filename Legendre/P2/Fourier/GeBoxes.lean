-- Geometry adapted from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/H28/
-- FreqGEAxes.lean at commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- https://github.com/bernkastel299792458/legendre-almost-primes
import Legendre.P2.Fourier.GeGrid
import Legendre.P2.Fourier.GeAxes
import Legendre.P2.Fourier.WindowBox

/-! The finite g,e boxes and their dyadic Selberg coefficient norms. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

theorem gePhysicalAxes (Q S : Finset ℕ) (M g e : ℕ) (T R : ℝ)
    (hg : 0 < g) (he : 0 < e) (qbound : ∀ q ∈ Q, 0 < q ∧ (q:ℝ) ≤ T)
    (sbound : ∀ n ∈ S, (n:ℝ) ≤ R) :
    (∀ u ∈ geAxis S M g e, 0 < u ∧ (u:ℝ) ≤ R/(g*e:ℕ)) ∧
    (∀ m ∈ productAxis Q (geAxis S M g e), 0 < m ∧ (m:ℝ) ≤ T*R/(g*e:ℕ)) := by
  have k0 : (0:ℝ) < (g*e:ℕ) := by exact_mod_cast Nat.mul_pos hg he
  have inner (u : ℕ) (hu : u ∈ geAxis S M g e) :
      0 < u ∧ (u:ℝ) ≤ R/(g*e:ℕ) := by
    obtain ⟨range,mem⟩ := mem_filter.mp hu
    refine ⟨(mem_Icc.mp range).1,(le_div_iff₀ k0).mpr ?_⟩
    simpa only [Nat.cast_mul,mul_comm (u:ℝ)] using sbound _ mem
  refine ⟨inner,?_⟩
  intro m hm
  obtain ⟨⟨q,u⟩,hqu,rfl⟩ := mem_image.mp hm
  obtain ⟨hq,hu⟩ := mem_product.mp hqu
  have aq := qbound q hq
  have au := inner u hu
  refine ⟨Nat.mul_pos aq.1 au.1,?_⟩
  have t0 := (Nat.cast_nonneg (α:=ℝ) q).trans aq.2
  simpa only [Nat.cast_mul,mul_div_assoc] using mul_le_mul aq.2 au.2 (Nat.cast_nonneg u) t0

theorem geOuterCut {T R : ℝ} {g e q u j : ℕ} (hg : 0 < g) (he : 0 < e)
    (tpos : 0 < T) (qUpper : (q:ℝ) ≤ T)
    (lower : dyadicTop (T*R/(g*e:ℕ)) j/2 < ((q*u:ℕ):ℝ)) :
    R ≤ ((g*e*u:ℕ):ℝ)*(2:ℝ)^(j+1) := by
  have k0 : (0:ℝ) < (g*e:ℕ) := by exact_mod_cast Nat.mul_pos hg he
  change T*R/(g*e:ℕ)/2^j/2 < _ at lower
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2),
    div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) j), div_lt_iff₀ k0] at lower
  apply (mul_le_mul_iff_right₀ tpos).mp
  simp only [Nat.cast_mul,pow_succ] at *
  calc
    T*R ≤ ((q*u*2)*2^j)*(g*e:ℝ) := lower.le
    _ = q*((g*e*u)*(2^j*2)) := by ring
    _ ≤ T*((g*e*u)*(2^j*2)) := mul_le_mul_of_nonneg_right qUpper (by positivity)

theorem selberg_primesBelow {R z : ℝ} {d : ℕ} (hd : d ∈ Selberg.support R z) :
    d.primeFactors ⊆ Greaves.primesBelow R := by
  intro p hp
  obtain ⟨hR, hsq, _⟩ := Selberg.mem_support.mp hd
  have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
  exact Greaves.mem_primesIn.mpr ⟨Nat.prime_of_mem_primeFactors hp, Nat.cast_nonneg _,
    (Nat.cast_le.mpr h).trans_lt hR⟩

private theorem shell_moment_floor_le {R z N K : ℝ} (S : Finset ℕ) (d j : ℕ)
    (hR : 1 < R) (hN : 0 ≤ N) (hK : 0 < K)
    (hGram : K ≤ Selberg.gram (Selberg.support R z))
    (hd : d.primeFactors ⊆ Greaves.primesBelow R)
    (hS : ∀ b ∈ S, d*b ∈ Selberg.support R z ∧ (b : ℝ) ≤ N ∧
      R ≤ ((d*b : ℕ) : ℝ)*(2 : ℝ)^(j+1)) :
    ∑ b ∈ S, Selberg.weight (Selberg.support R z) (d*b)^2 ≤
      ((shellGram j/K)*Real.sqrt (eulerMoment (Greaves.primesBelow R) d))^2*N := by
  have hP (p : ℕ) (hp : p ∈ Greaves.primesBelow R) : p.Prime := (Greaves.mem_primesIn.mp hp).1
  have he := eulerMoment_nonneg (Greaves.primesBelow R) d hP
  have hcoef : shellGram j/Selberg.gram (Selberg.support R z) ≤ shellGram j/K :=
    div_le_div_of_nonneg_left (shellGram_nonneg j) hK hGram
  calc
    _ ≤ (shellGram j/Selberg.gram (Selberg.support R z))^2*N*
        eulerMoment (Greaves.primesBelow R) d := by
      apply selberg_weight_moment_le _ _ d j hR hN hP hd
      intro b hb
      obtain ⟨hs,hb',hsize⟩ := hS b hb
      exact ⟨hs,hb',selberg_primesBelow hs,hsize⟩
    _ ≤ (shellGram j/K)^2*N*eulerMoment (Greaves.primesBelow R) d := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg (shellGram_nonneg j) (hK.le.trans hGram)) hcoef 2) hN) he
    _ = _ := by rw [mul_pow, Real.sq_sqrt he]; ring

/-- Price one nonempty g,e box. Both indices refer to the actual dyadic tops
of the merged and unmerged axes. -/
theorem ge_dyadic_box_le (n : ℕ) (g e u j : ℕ) (Q : Finset ℕ) (w : ℕ → ℝ)
    (R z T K W Δ : ℝ) (hL : 200 ≤ Real.log ((n : ℝ)^2))
    (hR : 1 < R) (hT : 0 < T) (hK : 0 < K) (hW : 0 ≤ W)
    (hGram : K ≤ Selberg.gram (Selberg.support R z))
    (hge : Squarefree (g*e)) (hP : (g*e).primeFactors ⊆ Greaves.primesBelow R)
    (hq : ∀ q ∈ Q, q.Prime ∧ z ≤ (q : ℝ) ∧ (q : ℝ) ≤ T ∧ |w q| ≤ W)
    (hΔ : (∑ q ∈ Q, 1/(q : ℝ)) ≤ Δ) (hR' : R ≤ n) :
    let S := Selberg.support R z
    let J := geAxis S ⌈R⌉₊ g e
    let coeff (d : ℕ) := Selberg.weight S (g*e*d)
    let U₀ := T*R/(↑(g*e : ℕ) : ℝ)
    let V₀ := R/(↑(g*e : ℕ) : ℝ)
    let U := productAxis Q J
    let I := dyadicFiber U U₀ u
    let D := dyadicFiber J V₀ j
    let M := dyadicTop U₀ u
    let N := dyadicTop V₀ j
    I.Nonempty → D.Nonempty →
    |∑ p ∈ I, ∑ d ∈ D, productWeight Q J w coeff p*coeff d *
      residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) (g*e^2*p*d) 0| / (2*n) ≤
      (W*eulerMoment (Greaves.primesBelow R) (g*e)*shellGram u*shellGram j/K^2) *
        normalizedBoxPrice true (Real.log ((n : ℝ)^2)) M N (g*e^2) 1 Δ 1 := by
  dsimp only
  let S := Selberg.support R z
  let J := geAxis S ⌈R⌉₊ g e
  let coeff (d : ℕ) := Selberg.weight S (g*e*d)
  let U₀ := T*R/(↑(g*e : ℕ) : ℝ)
  let V₀ := R/(↑(g*e : ℕ) : ℝ)
  let U := productAxis Q J
  let I := dyadicFiber U U₀ u
  let D := dyadicFiber J V₀ j
  let M := dyadicTop U₀ u
  let N := dyadicTop V₀ j
  let K₀ := eulerMoment (Greaves.primesBelow R) (g*e)
  let a₀ := shellGram u/K * Real.sqrt K₀
  let b₀ := shellGram j/K * Real.sqrt K₀
  intro hI hD
  have hg : 0 < g := Nat.pos_of_ne_zero (Squarefree.of_mul_left hge).ne_zero
  have he : 0 < e := Nat.pos_of_ne_zero (Squarefree.of_mul_right hge).ne_zero
  have hge' : (0 : ℝ) < (g*e : ℕ) := by exact_mod_cast Nat.mul_pos hg he
  have hC : (0 : ℝ) < (g : ℝ)*e^2 := by
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    exact mul_pos hg' (pow_pos he' 2)
  have hΔ₀ : 0 ≤ Δ := (sum_nonneg fun _ _ => by positivity).trans hΔ
  have ha : 0 ≤ a₀ := mul_nonneg (div_nonneg (shellGram_nonneg _) hK.le) (Real.sqrt_nonneg _)
  have hb : 0 ≤ b₀ := mul_nonneg (div_nonneg (shellGram_nonneg _) hK.le) (Real.sqrt_nonneg _)
  obtain ⟨hJ, hU⟩ := gePhysicalAxes Q S ⌈R⌉₊ g e T R hg he
    (fun q hq' => ⟨(hq q hq').1.pos,(hq q hq').2.2.1⟩)
    (fun d hd => (Selberg.mem_support.mp hd).1.le)
  have hIm (p : ℕ) (hp : p ∈ I) : M/2 < (p : ℝ) ∧ (p : ℝ) ≤ M :=
    dyadicFiber_mem U U₀ u hU hp
  have hDm (d : ℕ) (hd : d ∈ D) : N/2 < (d : ℝ) ∧ (d : ℝ) ≤ N :=
    dyadicFiber_mem J V₀ j hJ hd
  obtain ⟨p,hp⟩ := hI
  obtain ⟨d,hd⟩ := hD
  have hM : 0 < M := (Nat.cast_pos.mpr (hU p (mem_filter.mp hp).1).1).trans_le (hIm p hp).2
  have hd₁ : 1 ≤ d := (hJ d (mem_filter.mp hd).1).1
  have hdReal : (1 : ℝ) ≤ d := by exact_mod_cast hd₁
  have hN : 1 ≤ N := hdReal.trans (hDm d hd).2
  have hNR : N ≤ R := by
    have hg₁ : (1 : ℝ) ≤ (g*e : ℕ) := by
      exact_mod_cast (show 1 ≤ g*e from Nat.mul_pos hg he)
    have hNV : N ≤ V₀ :=
      div_le_self (div_nonneg (zero_le_one.trans hR.le) hge'.le) (one_le_pow₀ (by norm_num))
    exact hNV.trans
      (div_le_self (zero_le_one.trans hR.le) hg₁)
  have hlog : 1+Real.log N ≤ Real.log ((n : ℝ)^2) := by
    obtain ⟨hn,_,_⟩ := windowScale_bounds hL
    have h := Real.log_le_log (zero_lt_one.trans_le hN) (hNR.trans hR')
    have hs : Real.log ((n : ℝ)^2) = 2*Real.log n := by rw [Real.log_pow]; norm_num
    have hln : 1 ≤ Real.log (n : ℝ) :=
      (Real.le_log_iff_exp_le (show (0 : ℝ) < n by linarith)).2
        (Real.exp_one_lt_three.le.trans (by linarith))
    linarith only [h, hs, hln]
  have hsize (v : ℕ) (hv : v ∈ D) :
      R ≤ ((g*e*v : ℕ) : ℝ)*(2 : ℝ)^(j+1) := by
    have hl := (hDm v hv).1
    dsimp [N,V₀,dyadicTop] at hl
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2),
      div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) j), div_lt_iff₀ hge'] at hl
    push_cast at hl ⊢
    rw [pow_succ]
    convert hl.le using 1
    ring
  have hInner : ∑ d ∈ D, (coeff d)^2 ≤ b₀^2*N :=
    shell_moment_floor_le D (g*e) j hR (zero_le_one.trans hN) hK hGram hP
      (fun d hd => ⟨(mem_filter.mp (mem_filter.mp hd).1).2,(hDm d hd).2,hsize d hd⟩)
  have hOuter : ∑ p ∈ I, (productWeight Q J w coeff p)^2 ≤ (W*a₀)^2*Δ*M := by
    have hinj := geProductInj Q z R ⌈R⌉₊ g e (fun q hq' => ⟨(hq q hq').1,(hq q hq').2.1⟩)
    have hqW (q : ℕ) (hq' : q ∈ Q) : (w q)^2 ≤ W^2 := by
      rw [← sq_abs (w q)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hq q hq').2.2.2 _
    have hweight (q : ℕ) (hq' : q ∈ Q) :
        ∑ v ∈ J.filter (fun v => dyadicIndex U₀ (q*v) = u), (coeff v)^2 ≤ a₀^2*M/q := by
      have hq₀ : (0 : ℝ) < q := by exact_mod_cast (hq q hq').1.pos
      rw [mul_div_assoc]
      apply shell_moment_floor_le _ (g*e) u hR (div_nonneg hM.le hq₀.le) hK hGram hP
      intro v hv
      obtain ⟨hvJ,hbin⟩ := mem_filter.mp hv
      have hqv : q*v ∈ I := mem_filter.mpr
        ⟨mem_image.mpr ⟨(q,v),mem_product.mpr ⟨hq',hvJ⟩,rfl⟩,hbin⟩
      refine ⟨(mem_filter.mp hvJ).2, (le_div_iff₀ hq₀).2 ?_,
        geOuterCut hg he hT (hq q hq').2.2.1 (hIm (q*v) hqv).1⟩
      simpa only [Nat.cast_mul,mul_comm (q : ℝ)] using (hIm (q*v) hqv).2
    calc
      _ ≤ W^2*a₀^2*(∑ q ∈ Q, 1/(q : ℝ))*M :=
        merged_moment_le Q J w coeff (fun m => dyadicIndex U₀ m = u) M W a₀ hinj hqW hweight
      _ ≤ W^2*a₀^2*Δ*M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΔ (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hM.le
      _ = _ := by ring
  have h := ge_window_box_le n I D (productWeight Q J w coeff) coeff M N (g*e^2) Δ (W*a₀) b₀
    hL hM hN hC hΔ₀ (mul_nonneg hW ha) hb hlog hIm hDm hOuter hInner
  apply h.trans_eq
  have heq : (W*a₀)*b₀ = W*K₀*shellGram u*shellGram j/K^2 := by
    have hK₀ : 0 ≤ K₀ := eulerMoment_nonneg (Greaves.primesBelow R) (g*e)
      (fun p hp => (Greaves.mem_primesIn.mp hp).1)
    dsimp [a₀,b₀]
    rw [show W*(shellGram u/K*Real.sqrt K₀)*(shellGram j/K*Real.sqrt K₀) =
      W*(Real.sqrt K₀)^2*shellGram u*shellGram j/K^2 by ring,
      Real.sq_sqrt hK₀]
  rw [heq]

end
end Legendre.P2.Fourier
