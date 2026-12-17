import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fejér approximation of the sawtooth

Integrate the Fejér kernel by writing its primitive explicitly.
On the nearer half of a period, the residual is bounded both by
one half and by the reciprocal distance to the jump divided by 4H.
A second average, over kernels of orders one through H, gives a
pointwise trigonometric majorant including at the discontinuity.
-/

open Finset Real
namespace Legendre.Fejer

noncomputable def taper (q h : ℕ) : ℝ := ((q:ℝ)-h)/q

noncomputable def kernel (q : ℕ) (t : ℝ) :=
  1 + 2 * ∑ h ∈ Ico 1 q, taper q h * Real.cos (2*π*h*t)

noncomputable def wave (q : ℕ) (t : ℝ) :=
  ∑ h ∈ Ico 1 q, taper q h / (π*h) * Real.sin (2*π*h*t)

noncomputable def average (H : ℕ) (t : ℝ) :=
  ∑ q ∈ Icc 1 H, kernel q t / q

private noncomputable def raw (q : ℕ) (t : ℝ) :=
  (q:ℝ) + 2 * ∑ h ∈ Ico 1 q, ((q:ℝ)-h) * Real.cos (2*π*h*t)

private noncomputable def dirichlet (q : ℕ) (t : ℝ) :=
  1 + 2 * ∑ h ∈ Icc 1 q, Real.cos (2*π*h*t)

private theorem raw_eq (q : ℕ) (t : ℝ) : raw q t = q * kernel q t := by
  by_cases hq : q = 0
  · simp [hq,raw,kernel]
  have hp : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  rw [raw,kernel,mul_add,mul_one,mul_left_comm (q:ℝ) 2,mul_sum _ _ (q:ℝ)]
  congr 2
  refine sum_congr rfl fun h _ => ?_
  unfold taper
  field_simp

private theorem raw_succ (q : ℕ) (t : ℝ) :
    raw (q+1) t = raw q t + dirichlet q t := by
  by_cases hq : q = 0
  · simp [hq,raw,dirichlet]
  have h : 1 ≤ q := by omega
  have he : Ico 1 (q+1) = Icc 1 q := by ext h; simp
  have he' : (∑ j ∈ Ico 1 (q+1), ((q:ℝ)-j)*Real.cos (2*π*j*t)) =
      ∑ j ∈ Ico 1 q, ((q:ℝ)-j)*Real.cos (2*π*j*t) := by
    rw [sum_Ico_succ_top h]
    simp
  have hl : (∑ j ∈ Ico 1 (q+1), ((q:ℝ)+1-j)*Real.cos (2*π*j*t)) =
      (∑ j ∈ Ico 1 q, ((q:ℝ)-j)*Real.cos (2*π*j*t)) +
        ∑ j ∈ Icc 1 q, Real.cos (2*π*j*t) := by
    rw [← he',← he,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [raw,raw,dirichlet,Nat.cast_succ,hl]
  ring

private theorem dirichlet_sin (q : ℕ) (t : ℝ) :
    dirichlet q t * Real.sin (π*t) = Real.sin ((2*q+1)*π*t) := by
  induction q with
  | zero => simp [dirichlet]
  | succ q ih =>
    have he : dirichlet (q+1) t = dirichlet q t + 2 * Real.cos (2*π*(q+1)*t) := by
      rw [dirichlet,dirichlet,sum_Icc_succ_top (by omega : 1 ≤ q+1), Nat.cast_succ]
      ring
    rw [he,add_mul,ih,Nat.cast_succ,show (2*(q:ℝ)+1)*π*t = 2*π*(q+1)*t - π*t by ring,
      show (2*((q:ℝ)+1)+1)*π*t = 2*π*(q+1)*t + π*t by ring,Real.sin_sub,Real.sin_add]
    ring

private theorem sine_diff (x y : ℝ) :
    Real.sin (x+y)*Real.sin (x-y) = Real.sin x ^ 2 - Real.sin y ^ 2 := by
  rw [Real.sin_add,Real.sin_sub]
  linarith only [congrArg (fun z => Real.sin x ^ 2 * z) (Real.sin_sq_add_cos_sq y),
    congrArg (fun z => Real.sin y ^ 2 * z) (Real.sin_sq_add_cos_sq x)]

private theorem kernel_identity (q : ℕ) (t : ℝ) :
    q * kernel q t * Real.sin (π*t)^2 = Real.sin (q*π*t)^2 := by
  rw [← raw_eq]
  induction q with
  | zero => simp [raw]
  | succ q ih =>
    have h := sine_diff ((q.succ:ℝ)*π*t) (q*π*t)
    rw [Nat.cast_succ, show ((q:ℝ)+1)*π*t + q*π*t = (2*q+1)*π*t by ring,
      show ((q:ℝ)+1)*π*t - q*π*t = π*t by ring] at h
    rw [raw_succ,add_mul,ih,Nat.cast_succ,pow_two (Real.sin (π*t)),← mul_assoc,dirichlet_sin]
    linarith only [h]

private theorem raw_zero (q : ℕ) : raw q 0 = (q:ℝ)^2 := by
  induction q with
  | zero => simp [raw]
  | succ q ih =>
    rw [raw_succ,ih,dirichlet]
    simp [Nat.card_Icc]
    ring

private theorem kernel_zero {q : ℕ} (hq : 0 < q) : kernel q 0 = q := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  apply mul_left_cancel₀ hp.ne'
  rw [← raw_eq,raw_zero,pow_two]

private theorem sine_small {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    2*t ≤ Real.sin (π*t) := by
  have h := Real.le_sin_mul (by linarith : 0 ≤ 2*t) (by linarith)
  rwa [show π/2 * (2*t) = π*t by ring] at h

private theorem kernel_nonneg {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    0 ≤ kernel q t := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [kernel_zero hq]
    positivity
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hs := (show 0 < 2*t by positivity).trans_le (sine_small ht.le hu)
  have he := kernel_identity q t
  have h : 0 ≤ (q:ℝ) * kernel q t * Real.sin (π*t)^2 := he.symm ▸ sq_nonneg _
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h (by positivity)) hp

private theorem kernel_upper {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    kernel q t ≤ 1/(4*q)/t^2 := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have h₁ := pow_le_pow_left₀ (by positivity) (sine_small ht.le hu) 2
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hp.le (kernel_nonneg hq ht.le hu))
  rw [kernel_identity] at h₂
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  linarith only [h₂,Real.sin_sq_le_one (q*π*t)]

private theorem kernel_lower {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t)
    (hu : q*t ≤ 1/2) : 1/4 ≤ kernel q t / q := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp' : (0:ℝ) < q := by exact_mod_cast hq
  rcases ht.eq_or_lt with rfl|ht
  · rw [kernel_zero hq,div_self hp'.ne']
    norm_num
  have hh : t ≤ 1/2 := (le_mul_of_one_le_left ht.le hp).trans hu
  have hs := (show 0 < 2*t by positivity).trans_le (sine_small ht.le hh)
  have h₁ := pow_le_pow_left₀ (by positivity) (sine_small (by positivity) hu) 2
  rw [show π*(q*t) = q*π*t by ring, ← kernel_identity] at h₁
  have h₂ := (Real.sin_le (by positivity : 0 ≤ π*t)).trans
    (mul_le_mul_of_nonneg_right Real.pi_le_four ht.le)
  have h₃ := pow_le_pow_left₀ hs.le h₂ 2
  rw [le_div_iff₀ hp']
  apply le_of_mul_le_mul_left _ (mul_pos hp' (pow_pos hs 2))
  linarith only [h₁, mul_le_mul_of_nonneg_left h₃ (sq_nonneg (q:ℝ))]

private noncomputable def residual (q : ℕ) (t : ℝ) := t-1/2+wave q t

private theorem residual_half (q : ℕ) : residual q (1/2) = 0 := by
  have hw : wave q (1/2) = 0 := by
    refine sum_eq_zero fun h _ => ?_
    rw [show 2*π*(h:ℝ)*(1/2) = h*π by ring,Real.sin_nat_mul_pi,mul_zero]
  rw [residual,hw,sub_self,add_zero]

private theorem residual_deriv (q : ℕ) (t : ℝ) :
    HasDerivAt (residual q) (kernel q t) t := by
  unfold residual kernel wave
  rw [mul_sum]
  refine ((hasDerivAt_id' t).sub_const (1/2)).add (HasDerivAt.fun_sum ?_)
  intro h hh
  have hp : (0:ℝ) < h := by exact_mod_cast (mem_Ico.mp hh).1
  have hd := (((hasDerivAt_id' t).const_mul (2*π*h)).sin).const_mul (taper q h / (π*h))
  have he : taper q h / (π*h) * (Real.cos (2*π*h*t)*(2*π*h*1)) =
      2 * (taper q h * Real.cos (2*π*h*t)) := by
    have := Real.pi_pos
    field_simp
  rwa [he] at hd

/-- The derivative of the truncated sine series has no constant term. -/
theorem wave_deriv (q : ℕ) (t : ℝ) :
    HasDerivAt (wave q) (kernel q t - 1) t := by
  rw [show wave q = residual q - (fun x : ℝ => x-1/2) by
    funext x
    rw [Pi.sub_apply,residual,add_sub_cancel_left]]
  exact (residual_deriv q t).sub ((hasDerivAt_id' t).sub_const (1/2))

private theorem residual_sign {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    -1/2 ≤ residual q t ∧ residual q t ≤ 0 := by
  have hmono : MonotoneOn (residual q) (Set.Icc (0:ℝ) (1/2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (residual_deriv q x).continuousAt.continuousWithinAt)
      (f' := kernel q) (fun x _ => (residual_deriv q x).hasDerivWithinAt) ?_
    intro x hx
    obtain ⟨hl,hh⟩ := interior_subset hx
    exact kernel_nonneg hq hl hh
  have hzero : residual q 0 = -1/2 := by simp [residual,wave]; ring
  rw [← residual_half q, ← hzero]
  exact ⟨hmono (Set.left_mem_Icc.mpr (by norm_num)) ⟨ht,hu⟩ ht,
    hmono ⟨ht,hu⟩ (Set.right_mem_Icc.mpr (by norm_num)) hu⟩

private theorem residual_decay {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    -residual q t ≤ 1/(4*q)/t := by
  let f := fun x => residual q x + 1/(4*q)/x
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (kernel q x - 1/(4*q)/x^2) x := by
    have hr := (hasDerivAt_const x (1/(4*q):ℝ)).fun_div (hasDerivAt_id' x) hx.ne'
    simp only [zero_mul, mul_one, zero_sub,neg_div] at hr
    rw [sub_eq_add_neg]
    exact (residual_deriv q x).add hr
  have hanti : AntitoneOn f (Set.Icc t (1/2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (hd x (ht.trans_le hx.1)).continuousAt.continuousWithinAt)
      (f' := fun x => kernel q x - 1/(4*q)/x^2)
      (fun x hx => (hd x (ht.trans_le (interior_subset hx).1)).hasDerivWithinAt) ?_
    intro x hx
    obtain ⟨hl,hh⟩ := interior_subset hx
    exact sub_nonpos.mpr (kernel_upper hq (ht.trans_le hl) hh)
  have he := hanti (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  dsimp only [f] at he
  rw [residual_half] at he
  linarith only [he,show (0:ℝ) ≤ 1/(4*q)/(1/2) by positivity]

private theorem prefix_mass {H m : ℕ} (hm : m ≤ H) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2)
    (hmt : m*t ≤ 1/2) : (m:ℝ)/4 ≤ average H t := by
  calc
    _ = ∑ _ ∈ Icc 1 m, (1:ℝ)/4 := by
      rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      ring
    _ ≤ ∑ q ∈ Icc 1 m, kernel q t / q := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hl,hh⟩ := mem_Icc.mp hq
      exact kernel_lower hl ht ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) ht).trans hmt)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hm)
      (fun q hq _ => div_nonneg (kernel_nonneg (mem_Icc.mp hq).1 ht hu) (Nat.cast_nonneg _))

private theorem first_half {H : ℕ} (hH : 0 < H) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    |residual H t| ≤ 4 * average H t / H := by
  have hp : (0:ℝ) < H := by exact_mod_cast hH
  obtain ⟨h₁,h₂⟩ := residual_sign hH ht hu
  rw [abs_of_nonpos h₂]
  by_cases hl : H*t ≤ 1/2
  · rw [le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h₁ hp.le,prefix_mass le_rfl ht hu hl,hp]
  have hpos : 0 < t := by
    rcases ht.eq_or_lt with rfl|h
    · norm_num at hl
    · exact h
  let m := ⌊1/(2*t)⌋₊
  have hml : 1 ≤ m := Nat.le_floor (by push_cast; rw [le_div_iff₀ (by positivity)]; linarith)
  have hmf : (m:ℝ) ≤ 1/(2*t) := Nat.floor_le (by positivity)
  have hmt : m*t ≤ 1/2 := by linarith only [(le_div_iff₀ (by positivity)).mp hmf]
  have hm : m ≤ H := by
    exact_mod_cast (show (m:ℝ) ≤ H by
      apply le_of_mul_le_mul_right _ hpos
      linarith)
  have ha := prefix_mass hm ht hu hmt
  have hm' : (1:ℝ)/(4*t) ≤ m := by
    have h : 1/(2*t) < (m:ℝ) + 1 := Nat.lt_floor_add_one _
    have hh : (1:ℝ) ≤ m := by exact_mod_cast hml
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at h
    linarith only [h,mul_le_mul_of_nonneg_right hh hpos.le]
  refine (residual_decay hH hpos hu).trans ?_
  rw [show 1/(4*(H:ℝ))/t = 1/(4*t)/H by ring]
  exact div_le_div_of_nonneg_right (by linarith only [hm',ha]) hp.le

private theorem reflect (H : ℕ) (t : ℝ) :
    residual H (1-t) = -residual H t ∧ average H (1-t) = average H t := by
  have he (h : ℕ) : 2*π*h*(1-t) = -(2*π*h*t - h*(2*π)) := by ring
  have hw : wave H (1-t) = -wave H t := by
    rw [wave,wave,← sum_neg_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [he, Real.sin_neg,Real.sin_sub_nat_mul_two_pi,mul_neg]
  constructor
  · rw [residual,residual,hw]
    ring
  · refine sum_congr rfl fun q _ => ?_
    simp only [kernel,he,Real.cos_neg,Real.cos_sub_nat_mul_two_pi]

private theorem periodic (H : ℕ) (x : ℝ) :
    wave H (Int.fract x) = wave H x ∧ average H (Int.fract x) = average H x := by
  have he (h : ℕ) : 2*π*h*Int.fract x = 2*π*h*x - (↑((h:ℤ)*⌊x⌋):ℝ)*(2*π) := by
    rw [Int.fract]
    push_cast
    ring
  constructor
  · simp only [wave,he,Real.sin_sub_int_mul_two_pi]
  · simp only [average,kernel,he,Real.cos_sub_int_mul_two_pi]

/-- Pointwise approximation of the centered fractional part by a sine
polynomial with a nonnegative trigonometric majorant for its error. -/
theorem approximation {H : ℕ} (hH : 0 < H) (x : ℝ) :
    |Int.fract x - 1/2 + wave H x| ≤ 4 * average H x / H := by
  rw [← (periodic H x).1, ← (periodic H x).2]
  change |residual H (Int.fract x)| ≤ _
  by_cases ht : Int.fract x ≤ 1/2
  · exact first_half hH (Int.fract_nonneg x) ht
  · have h := first_half hH (sub_nonneg.mpr (Int.fract_lt_one x).le)
      (by linarith : 1 - Int.fract x ≤ 1/2)
    rwa [(reflect H _).1,(reflect H _).2,abs_neg] at h

end Legendre.Fejer
