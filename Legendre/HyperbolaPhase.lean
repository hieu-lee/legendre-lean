import Legendre.Dyadic

/-!
# Pointwise reciprocal discrepancy for dyadic square hyperbolas

For d | p, c | q write p = d u. The u-coordinate covers one dyadic
interval up to a single extra point. At scale a = ⌊U/d⌋ choose the
Fourier cutoff ⌊a d c K / n⌋. This keeps the largest frequency
independent of the aspect ratio U/n. The first-derivative estimate
controls small frequencies even when c is large.
-/

open Finset
namespace Legendre.PairSieve
open Legendre.Reciprocal

private theorem extended_dyadic {a b : ℕ} (ha : 0 < a) (hb : b ≤ 2*a+1)
    {L W : ℝ} (hw : 1 ≤ W) (hwide : 32 * (a:ℝ) ≤ W^2)
    (hsmall : (a:ℝ) ≤ W*L) (hbig : L ≤ W^2) :
    ‖∑ u ∈ Ioc a b, e (L*a/u)‖ ≤ 34*W := by
  have h (v : ℕ) (hv : v ≤ 2*a) :=
    frequency_band ha le_rfl hv (zero_lt_one.trans_le hw) hwide hsmall hbig
  rcases le_or_gt b (2*a) with hl|hl
  · exact (h b hl).trans (by linarith)
  rw [show b = 2*a+1 by omega,sum_Ioc_succ_top (by omega)]
  exact (norm_add_le _ _).trans ((add_le_add (h _ le_rfl) (norm_e _).le).trans (by linarith))

private theorem phase_bounds {n K W a d c Y h : ℝ} (hn : 0 < n)
    (ha : 0 < a) (hd : 1 ≤ d) (hc : 0 < c)
    (hlo : a*d ≤ n) (h₁ : c ≤ W) (h₂ : 4*K*n ≤ W^2)
    (hy : n^2 ≤ Y) (hz : Y ≤ 4*n^2) (hh : 1 ≤ h) (hh' : h ≤ a/(n/K/(d*c))) :
    a ≤ W*(h*Y/(a*d*c)) ∧ h*Y/(a*d*c) ≤ W^2 := by
  have hd0 := zero_lt_one.trans_le hd
  have hdc := mul_pos (mul_pos ha hd0) hc
  have hw := hc.trans_le h₁
  constructor
  · rw [←mul_div_assoc,le_div_iff₀ hdc]
    calc
      _ = a * (a*d) * c := by ring
      _ ≤ n*n*W := mul_le_mul (mul_le_mul ((le_mul_of_one_le_right ha.le hd).trans hlo)
        hlo (by positivity) hn.le) h₁ hc.le (by positivity)
      _ = W * n^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hy.trans (le_mul_of_one_le_left ((sq_nonneg _).trans hy) hh)) hw.le
  · rw [div_le_iff₀ hdc]
    have hF : h*n ≤ a*d*c*K := by field_simp at hh'; linarith only [hh']
    calc
      h*Y ≤ h*(4*n^2) := mul_le_mul_of_nonneg_left hz (zero_le_one.trans hh)
      _ = (h*n)*(4*n) := by ring
      _ ≤ (a*d*c*K)*(4*n) := mul_le_mul_of_nonneg_right hF (by positivity)
      _ = (4*K*n)*(a*d*c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ hdc.le

private theorem flat_saw {a b g : ℕ} (ha : 0 < a) (hb : b ≤ 2*a+1)
    {n K W d c Y : ℝ} (hn : 0 < n)
    (hd : 1 ≤ d) (hc : 0 < c) (hK : 0 < K) (hg : c*K ≤ 2^g)
    (hlo : a*d ≤ n)
    (h₁ : c ≤ W) (h₂ : 4*K*n ≤ W^2) (h₃ : 32*n ≤ W^2) (hw : 1 ≤ W)
    (hy : n^2 ≤ Y) (hz : Y ≤ 4*n^2) :
    |∑ u ∈ Ioc a b, (Int.fract (Y/(u*d*c))-1/2)| ≤
      560 * (n/K/(d*c) + W) * ((g:ℝ)+1) := by
  let E := n/K/(d*c)
  let F := ⌊(a:ℝ)/E⌋₊
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have hd0 := zero_lt_one.trans_le hd
  have he : 0 < E := by unfold E; positivity
  have hw0 := zero_lt_one.trans_le hw
  have hcard : ((Ioc a b).card:ℝ) ≤ 2*a := by
    exact_mod_cast (show (Ioc a b).card ≤ 2*a by rw [Nat.card_Ioc]; omega)
  have hloF : (F:ℝ) ≤ a/E := Nat.floor_le (by positivity)
  have hhiF : (a:ℝ) < (F+1)*E := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)
  have hgn : (0:ℝ) ≤ g := Nat.cast_nonneg _
  by_cases hf : 0 < F
  case neg =>
    rw [show F = 0 by omega,Nat.cast_zero] at hhiF
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hval (u : ℕ) (_ : u ∈ Ioc a b) : |Int.fract (Y/(u*d*c))-1/2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [Int.fract_nonneg (Y/(u*d*c)), Int.fract_lt_one (Y/(u*d*c))]
    refine (sum_le_card_nsmul _ _ _ hval).trans ?_
    rw [nsmul_eq_mul,mul_one]
    change _ ≤ 560*(E+W)*((g:ℝ)+1)
    linarith only [hcard,hhiF,he,hw,mul_nonneg (add_pos he hw0).le hgn]
  have hfp : (1:ℝ) ≤ F := by exact_mod_cast hf
  have hwide := (mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_right hp.le hd).trans hlo) (by norm_num : (0:ℝ) ≤ 32)).trans h₃
  have hfou (h : ℕ) (hmem : h ∈ Icc 1 F) :
      ‖∑ u ∈ Ioc a b, e (h*(Y/(u*d*c)))‖ ≤ 34*W := by
    have hh : (1:ℝ) ≤ h := by exact_mod_cast (mem_Icc.mp hmem).1
    have hh' : (h:ℝ) ≤ F := by exact_mod_cast (mem_Icc.mp hmem).2
    let L := h*Y/(a*d*c)
    obtain ⟨hl₁,hl₂⟩ := phase_bounds hn hp hd hc hlo h₁ h₂ hy hz hh (hh'.trans hloF)
    have hsum : (∑ u ∈ Ioc a b, e (h*(Y/(u*d*c)))) = ∑ u ∈ Ioc a b, e (L*a/u) := by
      refine sum_congr rfl fun u hu => ?_
      congr 1
      have hu0 : (0:ℝ) < u := by exact_mod_cast ha.trans (mem_Ioc.mp hu).1
      unfold L
      field_simp
    rw [hsum]
    exact extended_dyadic ha hb hw hwide hl₁ hl₂
  have hsum := saw_bound hf (show 0 ≤ 34*W by positivity)
    (S:=Ioc a b) (w:=fun _ => 1) (x:=fun u => Y/(u*d*c)) (fun _ _ => by norm_num)
    (by simpa only [Complex.ofReal_one,one_mul] using hfou)
    (by simpa only [abs_one,Complex.ofReal_one,one_mul] using hfou)
  simp only [one_mul] at hsum
  have hFg : F ≤ 2^g := by
    have hh : (a:ℝ)/E ≤ c*K := by unfold E; field_simp; exact hlo
    exact_mod_cast hloF.trans (hh.trans hg)
  have hh : harmonic F ≤ (g:ℝ)+1 := by
    refine le_trans ?_ (harmonic_dyadic g)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hFg)
      fun _ _ _ => by positivity
  have hcost : 16*(((Ioc a b).card:ℝ)/F+34*W) ≤ 560*(E+W) := by
    have hfee : ((Ioc a b).card:ℝ)/F ≤ 4*E := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hcard,hhiF,mul_le_mul_of_nonneg_right hfp he.le]
    linarith only [hfee,he,hw]
  exact hsum.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans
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

/-- The first error term retains both divisor factors. The scale bound
uses n rather than U: short initial-coordinate boxes are allowed. -/
theorem endpoint_bound {r s g n U d c : ℕ} (hr : 3 ≤ r)
    (hn : 2^(2*s+2*r) ≤ n) (hu : U ≤ n)
    (hd : 0 < d) (hc : 0 < c) (hd' : d ≤ U) (hc' : c*2^r ≤ 2^g) (hg : g ≤ s)
    {Y : ℝ} (hy : (n:ℝ)^2 ≤ Y) (hz : Y ≤ 4*(n:ℝ)^2) :
    |∑ u ∈ Ioc (U/d) (2*U/d), (Int.fract (Y/(u*d*c:ℝ))-1/2)| ≤
      560 * ((n:ℝ)/2^r / (d*c:ℝ) + n/2^s) * ((g:ℝ)+1) := by
  obtain ⟨ha,_,hb,_⟩ := divided_box hd hd'
  have ha' := (Nat.div_mul_le_self U d).trans hu
  have hn0 : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by positivity) hn)
  have hcW : (c:ℝ) ≤ n/2^s := by
    rw [le_div_iff₀ (by positivity)]
    have hc₁ := (Nat.le_mul_of_pos_right c (by positivity)).trans hc'
    have hc₂ := Nat.mul_le_mul_right (2^s) hc₁
    rw [←pow_add] at hc₂
    exact_mod_cast hc₂.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans hn)
  have hW : (1:ℝ) ≤ n/2^s := (show (1:ℝ) ≤ c by exact_mod_cast hc).trans hcW
  have hsq (x : ℕ) (hx : x ≤ 2^(2*r)) : (x:ℝ)*n ≤ ((n:ℝ)/2^s)^2 := by
    have h₁ : x*(2^s)^2 ≤ n := by
      refine (Nat.mul_le_mul_right _ hx).trans ?_
      rw [←pow_mul,←pow_add,show 2*r+s*2=2*s+2*r by omega]
      exact hn
    have h₂ : (x:ℝ)*(2^s)^2 ≤ n := by exact_mod_cast h₁
    rw [div_pow,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₂ hn0.le]
  have h32 : (32:ℝ)*n ≤ ((n:ℝ)/2^s)^2 := by
    have h := hsq 32 (show 2^5 ≤ (2:ℕ)^(2*r) from Nat.pow_le_pow_right (by decide) (by omega))
    norm_num at h
    exact h
  have h4 : (4:ℝ)*2^r*n ≤ ((n:ℝ)/2^s)^2 := by
    have h := hsq (4*2^r) (by
      rw [show (4:ℕ)=2^2 by decide,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega))
    push_cast at h
    exact h
  exact flat_saw ha hb hn0 (by exact_mod_cast hd) (by exact_mod_cast hc) (by positivity)
    (by exact_mod_cast hc') (by exact_mod_cast ha') hcW h4 h32 hW hy hz

end Legendre.PairSieve
