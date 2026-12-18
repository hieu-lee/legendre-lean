import Legendre.Covariance
import Legendre.LcmMoment
import Legendre.Research

/-!
# A joint Selberg bound beyond the single-window cutoff

With `L = ⌊log₂ z⌋+2` and `u = ⌊73L/100⌋`, the sieve cutoff is `2^u`.
Normalize its squared score to majorize the prime indicator, and average
over a moving interval of width `h = 2^(L−2−⌊L/128⌋)`. The covariance and
fourfold reciprocal-lcm estimates bound the variance of the remainder.
Trimming h labels at the left of each square window makes the translated
ranges disjoint, so Cauchy–Schwarz pays for all exceptional rows at once.
-/

open Finset
namespace Legendre.Spectral
open Density

/-- Prime majorant from a normalized square of the Selberg score. -/
def majorant (u n : ℕ) : ℚ := score (2^u) n ^ 2 / mass (2^u)^2

/-- The smoothed remainder, after removing the exact main term. -/
def remainder (u h n : ℕ) : ℚ :=
  (∑ r ∈ Ioc 0 h, majorant u (n+r)) - h / mass (2^u)

private lemma mass_pos {u : ℕ} (hu : 4 ≤ u) : 0 < mass (2^u) := by
  exact lt_of_lt_of_le (by positivity) (mass_lower hu)

private lemma score_square (D n : ℕ) :
    score D n ^ 2 = ∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 D, weight D a * weight D b *
      (if a.lcm b ∣ n then (1:ℚ) else 0) := by
  unfold score
  rw [sq,sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [ha,hb,Nat.lcm_dvd_iff]

private lemma normalized_loss {u : ℕ} (hu : 4 ≤ u) (n h : ℕ) :
    remainder u h n =
      ∑ a ∈ Ioc 0 (2^u), ∑ b ∈ Ioc 0 (2^u), (weight (2^u) a * weight (2^u) b /
        mass (2^u)^2) * loss (a.lcm b) h n := by
  let D := 2^u
  have hm := mass_pos hu
  have hscore : (∑ r ∈ Ioc 0 h, score D (n+r)^2) =
      ∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 D,
        weight D a * weight D b * hits (a.lcm b) h n := by
    simp_rw [score_square]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [hits,mul_sum]
  unfold remainder majorant
  have he : (h:ℚ)/mass D = (h * mass D)/mass D^2 := by
    have := show 0 < mass D from hm
    field_simp
  simp only [div_eq_mul_inv, ← sum_mul]
  change (∑ r ∈ Ioc 0 h, score D (n+r)^2) * (mass D^2)⁻¹ - h * (mass D)⁻¹ = _
  have hmean := weight_mean D D h
  rw [min_self] at hmean
  rw [← div_eq_mul_inv _ (mass D),he,hscore,← hmean]
  simp only [div_eq_mul_inv, sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [loss]
  ring

/-- Selberg variance over every translate up to N. Sieve cutoff 2^u,
moving interval width h. -/
theorem selberg_variance {u : ℕ} (hu : 4 ≤ u) (N h : ℕ) :
    (∑ n ∈ range N, remainder u h n ^ 2) ≤
      4 * (6*(N:ℚ) + (2^u:ℚ)^4) * h * ((u:ℚ)+1)^15 := by
  let D := (2:ℕ)^u
  let S := Ioc 0 D ×ˢ Ioc 0 D
  let d (z : ℕ × ℕ) := z.1.lcm z.2
  let w (z : ℕ × ℕ) := weight D z.1 * weight D z.2 / mass D ^ 2
  have hd (z : ℕ × ℕ) (hz : z ∈ S) : 0 < d z ∧ d z ≤ D^2 := by
    obtain ⟨hl,hr⟩ := mem_product.mp hz
    obtain ⟨hl₀,hl₁⟩ := mem_Ioc.mp hl
    obtain ⟨hr₀,hr₁⟩ := mem_Ioc.mp hr
    rw [sq]
    exact ⟨Nat.lcm_pos hl₀ hr₀,(Nat.le_of_dvd (Nat.mul_pos hl₀ hr₀)
      (Nat.lcm_dvd_mul _ _)).trans (Nat.mul_le_mul hl₁ hr₁)⟩
  have hm : 0 < mass D := mass_pos hu
  have hw (z : ℕ × ℕ) (_hz : z ∈ S) : |w z| ≤ 1 := by
    unfold w
    rw [abs_div,abs_mul,abs_of_pos (sq_pos_of_pos hm),div_le_iff₀ (sq_pos_of_pos hm),
      one_mul,sq]
    exact mul_le_mul (abs_weight_le _ _) (abs_weight_le _ _) (abs_nonneg _) hm.le
  have hs := shifted_mean_square S d w (by unfold D; positivity) hd hw N h
  have he (n : ℕ) : remainder u h n = (∑ z ∈ S, w z * loss (d z) h n) := by
    rw [normalized_loss hu,sum_product]
  have hc : (∑ i ∈ S, ∑ j ∈ S, 1/(Nat.lcm (d i) (d j) : ℚ)) ≤ ((u:ℚ)+1)^15 := by
    simp only [S,sum_product]
    exact lcm_four u
  simp_rw [he]
  refine hs.trans ?_
  have hpow : ((D^2:ℕ) : ℚ)^2 = (2^u:ℚ)^4 := by
    unfold D
    push_cast
    ring
  rw [hpow]
  exact mul_le_mul_of_nonneg_left hc (by positivity)


/-- Prefix discrepancy of the normalized square. Useful even on intervals
too short for a pointwise asymptotic, by testing against slowly varying masks. -/
theorem majorant_bias {u : ℕ} (hu : 4 ≤ u) (h : ℕ) :
    |∑ n ∈ range h, (majorant u (n+1) - 1/mass (2^u))| ≤ (4:ℚ)^u := by
  let D := (2:ℕ)^u
  have hm : 0 < mass D := mass_pos hu
  have hs : (∑ n ∈ range h, (majorant u (n+1)-1/mass D)) = remainder u h 0 := by
    have hh : (∑ n ∈ range h, majorant u (n+1)) = ∑ n ∈ Ioc 0 h, majorant u n := by
      refine sum_nbij' (·+1) (·-1) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
        simp only [mem_range,mem_Ioc] <;> intros <;> omega
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,hh,remainder]
    simp [D,div_eq_mul_inv]
  rw [hs, normalized_loss hu]
  have hc : (4:ℚ)^u = ∑ _ ∈ Ioc 0 D, ∑ _ ∈ Ioc 0 D, (1:ℚ) := by
    simp [D]
    rw [show (4:ℚ) = 2*2 by norm_num,mul_pow]
  rw [hc]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_))
  have hl : 0 < a.lcm b := Nat.lcm_pos (mem_Ioc.mp ha).1 (mem_Ioc.mp hb).1
  have hb₀ : |loss (a.lcm b) h 0| ≤ 1 := by
    have h₀ := multiple_error 0 h hl
    simpa [loss,hits,← sum_filter] using h₀
  have hw : |weight D a*weight D b/mass D^2| ≤ 1 := by
    rw [abs_div,abs_mul,abs_of_pos (sq_pos_of_pos hm),div_le_iff₀ (sq_pos_of_pos hm),
      one_mul,sq]
    exact mul_le_mul (abs_weight_le _ _) (abs_weight_le _ _) (abs_nonneg _) hm.le
  rw [abs_mul]
  exact ((mul_le_of_le_one_left (abs_nonneg _) hw).trans hb₀)

private lemma prime_at {u n : ℕ} (hu : 4 ≤ u) (hn : 2^u ≤ n^2)
    {p : ℕ} (hp : p ∈ windowPrimes n) : majorant u p = 1 := by
  obtain ⟨hp',hpr⟩ := mem_filter.mp hp
  have hhigh := hn.trans_lt (mem_Ioo.mp hp').1
  unfold majorant
  rw [score_rough (Nat.one_le_pow _ _ (by decide : 0 < 2)) ?_,
    div_self (pow_ne_zero _ (mass_pos hu).ne')]
  intro q hq hdiv
  obtain ⟨hq,hqr⟩ := mem_filter.mp hq
  exact hqr.ne_one (((Nat.dvd_prime hpr).mp hdiv).resolve_right
    ((mem_Ioc.mp hq).2.trans_lt hhigh).ne)

private lemma one_shift {u n h r : ℕ} (hu : 4 ≤ u) (hn : 2^u ≤ n^2) (hr : r ∈ Ioc 0 h) :
    ((windowPrimes n).card : ℚ) ≤ h +
      ∑ t ∈ Ico (n^2) (n^2+2*n), majorant u (t+r) := by
  let S := (windowPrimes n).filter (n^2+h < ·)
  have hc : (windowPrimes n).card ≤ h + S.card := by
    have hh : windowPrimes n \ S ⊆ Ioc (n^2) (n^2+h) := by
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
      refine mem_Ioc.mpr ⟨(mem_Ioo.mp (mem_filter.mp hp).1).1,?_⟩
      exact le_of_not_gt fun hlt => hp' (mem_filter.mpr ⟨hp,hlt⟩)
    have hh' := card_le_card hh
    rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at hh'
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hh' _)
  have hsub : S ⊆ Ico (n^2+r) (n^2+2*n+r) := by
    intro p hp
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    obtain ⟨hr₀,hr₁⟩ := mem_Ioc.mp hr
    have hh := (mem_Ioo.mp (mem_filter.mp hp).1).2
    rw [show (n+1)^2=n^2+2*n+1 by ring] at hh
    exact mem_Ico.mpr (by omega)
  rw [sum_Ico_add' (majorant u)]
  refine le_trans (by exact_mod_cast hc : ((windowPrimes n).card : ℚ) ≤ h + (S.card:ℚ)) ?_
  apply add_le_add_right
  have he : (S.card : ℚ) = ∑ p ∈ S, majorant u p := by
    simpa using sum_congr (s₁:=S) (s₂:=S) rfl
      (fun p hp => (prime_at hu hn (mem_filter.mp hp).1).symm)
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma smoothed_window {u n : ℕ} (hu : 4 ≤ u) (hn : 2^u ≤ n^2) (h : ℕ) :
    (h:ℚ)*(windowPrimes n).card ≤ h^2 + 2*n*((h:ℚ)/mass (2^u)) +
      ∑ t ∈ Ico (n^2) ((n+1)^2), |remainder u h t| := by
  have hs := sum_le_sum (s:=Ioc 0 h) (fun _ hr => one_shift hu hn hr)
  rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,sum_add_distrib,
    sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,sum_comm] at hs
  have he (t : ℕ) : (∑ r ∈ Ioc 0 h, majorant u (t+r)) =
      (h:ℚ)/mass (2^u) + remainder u h t := by unfold remainder; ring
  simp_rw [he] at hs
  rw [sum_add_distrib,sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,← sq,← add_assoc] at hs
  refine hs.trans (add_le_add_right ?_ _)
  apply le_trans (sum_le_sum (fun _ _ => le_abs_self _))
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by nlinarith))
    fun _ _ _ => abs_nonneg _

/-- Excess over the linear per-window target. The sum of the positive
parts, not just the signed sum, will be small. -/
def excess (L n : ℕ) := 100 * L * (windowPrimes n).card - 396 * n

private lemma one_excess {L u n : ℕ} (hL : 4096 ≤ L) (hu : u = 73 * L / 100)
    (hn : 2^u ≤ n^2) (h : ℕ) :
    (h:ℚ)*excess L n ≤ 100*L*((h:ℚ)^2 +
      ∑ t ∈ Ico (n^2) ((n+1)^2), |remainder u h t|) := by
  have hu₀ : 4 ≤ u := by omega
  by_cases hx : 396*n ≤ 100*L*(windowPrimes n).card
  · have hm : 200*(L:ℚ) ≤ 396 * mass (2^u) := by
      have hh : 200000 * (L:ℚ) ≤ 396 * (693*u+500) :=
        by exact_mod_cast (show 200000 * L ≤ 396 * (693*u+500) by omega)
      linarith only [hh,mass_lower hu₀]
    have hc : 200*(L:ℚ)*(h / mass (2^u)) ≤ 396*h := by
      rw [← mul_div_assoc,div_le_iff₀ (mass_pos hu₀)]
      linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℚ) h)]
    unfold excess
    rw [Nat.cast_sub hx]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (smoothed_window hu₀ hn h)
      (by positivity : 0 ≤ 100*(L:ℚ)),mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) n)]
  · rw [excess,Nat.sub_eq_zero_of_le (le_of_not_ge hx),Nat.cast_zero,mul_zero]
    positivity


private lemma scale_power {j : ℕ} (hj : 16 ≤ j) :
    256*(j+1) ≤ 2^(j-3) := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [show j+1-3=j-3+1 by omega,pow_succ]
    omega

private lemma budgets {L z u h : ℕ} (hL : 4096 ≤ L)
    (hz : 2^(L-2) ≤ z) (hu : u = 73*L/100) (hh : h = 2^(L-2-L/128)) :
    100000 * L * h ≤ z ∧ 4000000000000 * L^17 * 2^(4*u) ≤ h*z^2 := by
  let j := L / 256
  have hj : 16 ≤ j := by unfold j; omega
  have hp : L ≤ 2^(j-3) := (show L ≤ 256*(j+1) by unfold j; omega).trans (scale_power hj)
  constructor
  · have ht := Nat.mul_le_mul_right h (Nat.mul_le_mul (by decide : 100000 ≤ 2^17) hp)
    rw [hh,← pow_add,← pow_add] at ht
    rw [hh]
    exact ht.trans ((Nat.pow_le_pow_right (by decide) (by unfold j; omega :
      17+(j-3)+(L-2-L/128) ≤ L-2)).trans hz)
  · have ht := Nat.mul_le_mul_right (2^(4*u))
      (Nat.mul_le_mul (by decide : 4000000000000 ≤ 2^42) (Nat.pow_le_pow_left hp 17))
    rw [← pow_mul,← pow_add,← pow_add] at ht
    refine ht.trans (le_trans ?_ (Nat.mul_le_mul_left h (Nat.pow_le_pow_left hz 2)))
    rw [hh,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold j
    omega

private lemma total_remainder {L z u h : ℕ} (hL : 4096 ≤ L)
    (hz : 2^(L-2) ≤ z) (hz' : z ≤ 2^L)
    (hu : u = 73*L/100) (hh : h = 2^(L-2-L/128)) :
    100000 * (L:ℚ) * (∑ t ∈ range ((2*z)^2), |remainder u h t|) ≤ h * (z:ℚ)^2 := by
  have hc := sum_mul_sq_le_sq_mul_sq (range ((2*z)^2)) (fun _ => (1:ℚ))
    (fun t => |remainder u h t|)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,sq_abs] at hc
  have hv := selberg_variance (by omega : 4 ≤ u) ((2*z)^2) h
  have hscale : (z:ℚ)^2 ≤ (2^u:ℚ)^4 := by
    have hh := (Nat.pow_le_pow_left hz' 2)
    rw [← pow_mul] at hh
    have hh' : z^2 ≤ (2^u)^4 := by
      rw [← pow_mul]
      exact hh.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast hh'
  have hg : ((u:ℚ)+1)^15 ≤ (L:ℚ)^15 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show u+1 ≤ L by omega)) _
  have hb : 4000000000000 * (L:ℚ)^17 * (2^u:ℚ)^4 ≤ h * (z:ℚ)^2 := by
    have hb' := (budgets hL hz hu hh).2
    rw [Nat.mul_comm 4 u,pow_mul] at hb'
    exact_mod_cast hb'
  push_cast at hc hv
  have hcoef : 6*((2:ℚ)*z)^2 + (2^u:ℚ)^4 ≤ 25*(2^u:ℚ)^4 := by
    linarith only [hscale]
  have hs := hc.trans (mul_le_mul_of_nonneg_left (hv.trans
    (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoef (by norm_num : (0:ℚ)≤4)) (Nat.cast_nonneg h))
        hg (by positivity) (by positivity))) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (h:ℚ)*z^2)]

private lemma square_rows (x y : ℕ) (hxy : x ≤ y) (f : ℕ → ℚ) :
    (∑ n ∈ Ico x y, ∑ t ∈ Ico (n^2) ((n+1)^2), f t) = ∑ t ∈ Ico (x^2) (y^2), f t := by
  induction y, hxy using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    rw [sum_Ico_succ_top hy,ih,sum_Ico_consecutive _ (Nat.pow_le_pow_left hy _)
      (Nat.pow_le_pow_left (Nat.le_succ _) _)]

/-- The budget bounds the sum of *all positive* row excesses. The starting
row may be as low as the square root of the reference scale z. -/
theorem total_excess {x y z : ℕ} (hx : z ≤ x^2) (hxy : x ≤ y) (hy : y ≤ 2*z)
    (hL : 4096 ≤ Nat.log 2 z + 2) :
    100 * (∑ n ∈ Ico x y, excess (Nat.log 2 z + 2) n) ≤ z^2 := by
  let L := Nat.log 2 z + 2
  let u := 73*L/100
  let h := (2:ℕ)^(L-2-L/128)
  have hz0 : z ≠ 0 := by intro he; subst z; norm_num at hL
  have hz : 2^(L-2) ≤ z := Nat.pow_log_le_self _ hz0
  have hz' : z ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) z).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold L; omega))
  have hs := sum_le_sum (s:=Ico x y) (fun n hn =>
    one_excess hL (rfl : u = 73*L/100)
      ((Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by unfold u L; omega : u ≤ L-2)).trans
        (hz.trans (hx.trans (Nat.pow_le_pow_left (mem_Ico.mp hn).1 2)))) h)
  rw [← mul_sum, ← mul_sum,sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,
    square_rows x y hxy (fun t => |remainder u h t|)] at hs
  have hsub : Ico (x^2) (y^2) ⊆ range ((2*z)^2) := fun t ht =>
    mem_range.mpr ((mem_Ico.mp ht).2.trans_le (Nat.pow_le_pow_left hy _))
  have ht := (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (f:=fun t => |remainder u h t|) hsub (fun _ _ _ => abs_nonneg _))
      (by positivity : 0 ≤ 100000*(L:ℚ))).trans
        (total_remainder hL hz hz' (rfl : u = 73*L/100) (rfl : h = 2^(L-2-L/128)))
  have hb : 100000*(L:ℚ)*h ≤ (z:ℚ) := by
    exact_mod_cast (budgets hL hz (rfl : u = 73*L/100) (rfl : h = 2^(L-2-L/128))).1
  have hy' : ((y-x:ℕ):ℚ) ≤ 2*z := by exact_mod_cast (show y-x ≤ 2*z by omega)
  have hp : 0 < (h:ℚ) := by unfold h; positivity
  change _ ≤ 100*(L:ℚ)*_ at hs
  rw [← Nat.cast_sum] at hs
  have he : 100 * ((∑ n ∈ Ico x y, excess L n : ℕ):ℚ) ≤ (z:ℚ)^2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hs,ht,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (h:ℚ)*z),
      mul_le_mul_of_nonneg_right hy' (by positivity : 0 ≤ (L:ℚ)*h^2),
      show 0 ≤ (h:ℚ)*z^2 by positivity]
  exact_mod_cast he

end Legendre.Spectral
