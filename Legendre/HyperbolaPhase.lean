import Legendre.Dyadic

/-!
# Pointwise reciprocal discrepancy near the middle of a square hyperbola

For d | p, e | q write p = d u. The u-coordinate covers one dyadic
interval up to a single extra point. Choosing the Fourier cutoff
proportional to e keeps the second-derivative error uniform in e while
preserving both denominator factors in the residual term.
-/

open Finset
namespace Legendre.PairSieve
open Legendre.Reciprocal

private theorem phase_bounds {n K F W a d c Y h : ℝ} (hn : 0 < n)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) (hF : F = c*K)
    (hlo : a*d ≤ n)
    (h₁ : F^2*c ≤ n) (h₂ : 4*K*n^2 ≤ W^2*(a*d)) (hw : 0 ≤ W)
    (hy : n^2 ≤ Y) (hz : Y ≤ 4*n^2) (hh : 1 ≤ h) (hh' : h ≤ F) :
    Real.sqrt (h*Y/(a*d*c)) ≤ W ∧ F ≤ Real.sqrt (h*Y/(a*d*c)) := by
  have hp := mul_pos (mul_pos ha hd) hc
  constructor
  · rw [Real.sqrt_le_iff,div_le_iff₀ hp]
    refine ⟨hw,?_⟩
    calc
      _ ≤ F * (4*n^2) := mul_le_mul hh' hz ((sq_nonneg _).trans hy) (by linarith)
      _ = 4*K*n^2*c := by rw [hF]; ring
      _ ≤ W^2*(a*d)*c := mul_le_mul_of_nonneg_right h₂ hc.le
      _ = _ := by ring
  · refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hp).mpr ?_)
    calc
      F^2*(a*d*c) = (F^2*c)*(a*d) := by ring
      _ ≤ n*n := mul_le_mul h₁ hlo (by positivity) hn.le
      _ ≤ Y := by rw [←pow_two]; exact hy
      _ ≤ h*Y := le_mul_of_one_le_left (le_trans (sq_nonneg _) hy) hh

private theorem extended_dyadic {a b : ℕ} (ha : 0 < a) (hb : b ≤ 2*a+1)
    {L : ℝ} (hl : 0 < L) :
    ‖∑ u ∈ Ioc a b, e (L*a/u)‖ ≤ 32*(Real.sqrt L + a/Real.sqrt L) + 1 := by
  rcases le_or_gt b (2*a) with h|h
  · exact (second_derivative ha le_rfl h hl).trans (le_add_of_nonneg_right zero_le_one)
  rw [show b = 2*a+1 by omega,sum_Ioc_succ_top (by omega)]
  exact (norm_add_le _ _).trans
    (add_le_add (second_derivative ha le_rfl le_rfl hl) (norm_e _).le)

private theorem flat_saw {a b F g : ℕ} (ha : 0 < a) (hb : b ≤ 2*a+1)
    (hf : 0 < F) (hg : F ≤ 2^g) {n K W d c Y : ℝ} (hn : 0 < n)
    (hd : 0 < d) (hc : 0 < c) (hF : (F:ℝ) = c*K)
    (hlo : a*d ≤ n)
    (h₁ : (F:ℝ)^2*c ≤ n) (h₂ : 4*K*n^2 ≤ W^2*(a*d)) (hw : 1 ≤ W)
    (hy : n^2 ≤ Y) (hz : Y ≤ 4*n^2) :
    |∑ u ∈ Ioc a b, (Int.fract (Y/(u*d*c))-1/2)| ≤
      560 * ((a:ℝ)/F + W) * ((g:ℝ)+1) := by
  let B := 32*(W+(a:ℝ)/F)+1
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have hfp : (0:ℝ) < F := by exact_mod_cast hf
  have hw0 : 0 ≤ W := by linarith
  have hy0 : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have hfou (h : ℕ) (hmem : h ∈ Icc 1 F) :
      ‖∑ u ∈ Ioc a b, e (h*(Y/(u*d*c)))‖ ≤ B := by
    have hh : (1:ℝ) ≤ h := by exact_mod_cast (mem_Icc.mp hmem).1
    have hh' : (h:ℝ) ≤ F := by exact_mod_cast (mem_Icc.mp hmem).2
    have hh0 : (0:ℝ) < h := by linarith
    let L := h*Y/(a*d*c)
    have hl : 0 < L := by unfold L; positivity
    obtain ⟨hl₁,hl₂⟩ := phase_bounds hn hp hd hc hF hlo h₁ h₂ hw0 hy hz hh hh'
    have hsum : (∑ u ∈ Ioc a b, e (h*(Y/(u*d*c)))) = ∑ u ∈ Ioc a b, e (L*a/u) := by
      refine sum_congr rfl fun u hu => ?_
      congr 1
      have hu0 : (0:ℝ) < u := by exact_mod_cast ha.trans (mem_Ioc.mp hu).1
      unfold L
      field_simp
    rw [hsum]
    exact (extended_dyadic ha hb hl).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (add_le_add hl₁ (div_le_div_of_nonneg_left hp.le hfp hl₂))
        (by norm_num)) _)
  have he := saw_bound hf (show 0 ≤ B by unfold B; positivity)
    (S:=Ioc a b) (w:=fun _ => 1) (x:=fun u => Y/(u*d*c)) (fun _ _ => by norm_num)
    (by simpa only [Complex.ofReal_one,one_mul] using hfou)
    (by simpa only [abs_one,Complex.ofReal_one,one_mul] using hfou)
  simp only [one_mul] at he
  have hh : harmonic F ≤ (g:ℝ)+1 := by
    refine le_trans ?_ (harmonic_dyadic g)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hg)
      fun _ _ _ => by positivity
  have hcard : ((Ioc a b).card:ℝ) ≤ 2*a := by
    exact_mod_cast (show (Ioc a b).card ≤ 2*a by rw [Nat.card_Ioc]; omega)
  have hcost : 16*(((Ioc a b).card:ℝ)/F+B) ≤ 560*((a:ℝ)/F + W) := by
    unfold B
    have hh := div_le_div_of_nonneg_right hcard hfp.le
    rw [mul_div_assoc] at hh
    linarith only [hh,hw,div_pos hp hfp]
  exact he.trans ((mul_le_mul_of_nonneg_left hh (by unfold B; positivity)).trans
    (mul_le_mul_of_nonneg_right hcost (by positivity)))

/-- The arithmetic endpoints after removing d differ from a perfect
dyadic interval by at most one label. -/
theorem divided_box {U d : ℕ} (hd : 0 < d) (hu : d ≤ U) :
    0 < U/d ∧ 2*(U/d) ≤ (2*U)/d ∧ (2*U)/d ≤ 2*(U/d)+1 ∧ U ≤ 2*(U/d)*d := by
  have ha := Nat.div_pos hu hd
  have h₁ := Nat.div_mul_le_self U d
  have h₂ := Nat.lt_div_mul_add (a:=U) hd
  have h₃ := Nat.mul_le_mul_right d (show 1 ≤ U/d from ha)
  rw [one_mul] at h₃
  refine ⟨ha,(Nat.le_div_iff_mul_le hd).mpr ?_,?_,?_⟩
  · rw [mul_assoc]; omega
  · have hh := (Nat.div_lt_iff_lt_mul hd).mpr
      (show 2*U < (2*(U/d)+2)*d by rw [add_mul,mul_assoc]; omega)
    omega
  · rw [mul_assoc]; omega

/-- Two terms in the endpoint discrepancy. The first retains both
divisor factors, which is essential when summing over Selberg rows. -/
theorem endpoint_bound {r n U d c : ℕ} (hr : 3 ≤ r)
    (hu : 2^(132*r) ≤ U) (hu' : U ≤ n)
    (hd : 0 < d) (hc : 0 < c) (hd' : d ≤ 2^(32*r)) (hc' : c ≤ 2^(32*r))
    {Y : ℝ} (hy : (n:ℝ)^2 ≤ Y) (hz : Y ≤ 4*(n:ℝ)^2) :
    |∑ u ∈ Ioc (U/d) (2*U/d), (Int.fract (Y/(u*d*c:ℝ))-1/2)| ≤
      560 * ((n:ℝ)/2^r / (d*c:ℝ) + n/2^(65*r)) * (33*(r:ℝ)+1) := by
  have hn := hu.trans hu'
  let F := c*2^r
  have hf : 0 < F := by unfold F; positivity
  have hg : F ≤ 2^(33*r) := by
    refine (Nat.mul_le_mul_right _ hc').trans_eq ?_
    rw [←pow_add,show 32*r+r=33*r by omega]
  have hmul : F^2*c ≤ n := by
    refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hg 2) hc') (le_trans ?_ hn)
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlo : d ≤ U := hd'.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans hu)
  obtain ⟨ha,_,hb',hdbl⟩ := divided_box hd hlo
  have ha' := (Nat.div_mul_le_self U d).trans hu'
  have h₂ : (4:ℝ)*2^r*(n:ℝ)^2 ≤ ((n:ℝ)/2^(65*r))^2*(((U/d:ℕ):ℝ)*d) := by
    have hh : (4:ℝ)*2^r*(2^(65*r))^2 ≤ ((U/d:ℕ):ℝ)*d := by
      have hh' : 4*2^r*(2^(65*r))^2 ≤ (U/d)*d := by
        apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
        rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add,←pow_add,←pow_succ',
          ← Nat.mul_assoc 2 (U/d) d]
        exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (hu.trans hdbl)
      exact_mod_cast hh'
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (n:ℝ))]
  have hw : (1:ℝ) ≤ n/2^(65*r) := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 65*r ≤ 132*r by omega)).trans hn
  have hdh : (0:ℝ) < d := by exact_mod_cast hd
  have hch : (0:ℝ) < c := by exact_mod_cast hc
  have hn0 : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by positivity) hn)
  have h := flat_saw ha hb' hf hg hn0 (K:=(2:ℝ)^r) hdh hch
    (by unfold F; push_cast; rfl) (by exact_mod_cast ha')
    (by exact_mod_cast hmul) h₂ hw hy hz
  push_cast at h
  have hh : ((U/d:ℕ):ℝ)/F ≤ (n:ℝ)/2^r/(d*c:ℝ) := by
    have hc : ((U/d:ℕ):ℝ)*d ≤ n := by exact_mod_cast ha'
    unfold F
    push_cast
    field_simp
    exact hc
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left hh _) (by norm_num)) (by positivity))

end Legendre.PairSieve
