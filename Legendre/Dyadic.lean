import Legendre.IntervalWave
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Sqrt

/-!
# Bilinear discrepancy across a dyadic box

The difference of the endpoint waves is estimated before summing absolute
values. At frequencies up to H the two waves partly cancel. Frequencies
from H to F are grouped by their ratio with the denominator. This supports
F² ≤ V H rather than F² ≤ V; even short intervals can have H large.
-/

open Finset
namespace Legendre.Reciprocal

theorem harmonic_dyadic (g : ℕ) : harmonic (2^g) ≤ (g:ℝ)+1 := by
  induction g with
  | zero => norm_num [harmonic]
  | succ g ih =>
    have hc (N : ℕ) : Icc 1 N = Ioc 0 N := by
      ext h
      rw [mem_Icc,mem_Ioc]
      omega
    rw [harmonic,hc,← sum_Ioc_consecutive _ (Nat.zero_le (2^g))
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ g)),← hc]
    have hs : ∑ h ∈ Ioc (2^g:ℕ) (2^(g+1)), (1:ℝ)/h ≤ 1 := by
      refine (sum_le_sum (g:=fun _ => 1/((2^g:ℕ):ℝ)) fun h hh => ?_).trans_eq ?_
      · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ioc.mp hh).1.le)
      · rw [sum_const,Nat.card_Ioc,pow_succ,show 2^g*2-2^g=2^g by omega,nsmul_eq_mul]
        field_simp
    rw [Nat.cast_succ]
    exact add_le_add ih hs

private noncomputable def term (θ : ℕ → ℝ) (q : ℕ) (X Y : ℝ) (α β : ℕ → ℝ) (u v : ℕ) :=
  α u * β v * (Int.fract (Y/((u:ℝ)*v)+θ ((u*v)%q)) - Int.fract (X/((u:ℝ)*v)+θ ((u*v)%q)))

private theorem abs_term (θ : ℕ → ℝ) (q : ℕ) (X Y : ℝ) {α β : ℕ → ℝ} {u v : ℕ} (ha : |α u| ≤ 1) (hb : |β v| ≤ 1) :
    |term θ q X Y α β u v| ≤ 1 := by
  unfold term
  rw [abs_mul,abs_mul]
  have h (x y : ℝ) : |Int.fract y - Int.fract x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [Int.fract_nonneg x, Int.fract_lt_one x, Int.fract_nonneg y,
      Int.fract_lt_one y]
  exact ((mul_le_of_le_one_left (abs_nonneg _) (((mul_le_of_le_one_left (abs_nonneg _) ha).trans hb))).trans (h _ _))

private theorem small_side {u t m r : ℕ} {X Y : ℝ} (hw : 2^(t-r) ≤ Y-X)
    (hu : u+m+r ≤ t) : (2:ℝ)^u ≤ (Y-X)/2^m := by
  rw [le_div_iff₀ (by positivity),← pow_add]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : u+m ≤ t-r)).trans hw

/-- Integral majorant for 429 / √(t+1). It retains the square root
of the harmonic loss in the frequency mean. -/
def waveCost (t : ℕ) := 429 / Nat.sqrt (t+1) + 1

private theorem cost_sq (t : ℕ) :
    7*((t:ℝ)+1)/40 ≤ (((t:ℝ)+1)*waveCost t/1024)^2 := by
  have hh : 429 ≤ waveCost t * Nat.sqrt (t+1) := by
    rw [waveCost,Nat.succ_mul]
    exact (Nat.lt_div_mul_add (Nat.sqrt_pos.mpr (Nat.succ_pos t))).le
  have hs : 429^2 ≤ waveCost t ^ 2 * (t+1) := by
    refine (Nat.pow_le_pow_left hh 2).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
  have hr : (429:ℝ)^2 ≤ (waveCost t:ℝ)^2 * (t+1) := by exact_mod_cast hs
  linarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (t:ℝ)+1)]

/-- Each reciprocal is at most the logarithmic increment ending there. -/
private theorem harmonic_log (N : ℕ) : harmonic (N+1) ≤ 1 + Real.log (N+1) := by
  induction N with
  | zero => norm_num [harmonic]
  | succ N ih =>
    have hc (M : ℕ) : Icc 1 M = Ioc 0 M := by
      ext h
      rw [mem_Icc,mem_Ioc]
      omega
    have hs : harmonic (N+1+1) = harmonic (N+1) + 1/((N+1+1:ℕ):ℝ) := by
      rw [harmonic,harmonic,hc,hc,sum_Ioc_succ_top (by omega)]
    have hp : (0:ℝ) < N+1 := by positivity
    have hl := Real.one_sub_inv_le_log_of_pos (x := ((N:ℝ)+1+1)/(N+1)) (by positivity)
    rw [Real.log_div (by positivity) hp.ne',inv_div] at hl
    have he : 1 - ((N:ℝ)+1)/(N+1+1) = 1/(N+1+1) := by field_simp; ring
    rw [hs]
    push_cast
    linarith only [ih,hl,he]

/-- The harmonic sum up to a power of two grows like log 2 per doubling. -/
private theorem harmonic_fine {f t : ℕ} (hf : 4*(f+1) ≤ t+1) (ht : 180 ≤ t) :
    harmonic (2^f) ≤ 7*((t:ℝ)+1)/40 := by
  have h₁ := harmonic_log (2^f-1)
  have hc : ((2^f-1 : ℕ) : ℝ) + 1 = 2^f := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  rw [Nat.sub_add_cancel Nat.one_le_two_pow,hc,Real.log_pow] at h₁
  have hl : Real.log 2 ≤ 6931471808/10000000000 :=
    (lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)).le
  have h₂ : f*Real.log 2 ≤ f*(6931471808/10000000000) :=
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg f)
  have hf' : (4:ℝ)*(f+1) ≤ t+1 := by exact_mod_cast hf
  have ht' : (180:ℝ) ≤ t := by exact_mod_cast ht
  rcases le_total f 44 with h|h
  · have h' : (f:ℝ) ≤ 44 := by exact_mod_cast h
    linarith only [h₁,h₂,h',ht']
  · have h' : (44:ℝ) ≤ f := by exact_mod_cast h
    linarith only [h₁,h₂,h',hf']

private theorem rectangle (θ : ℕ → ℝ) {i j t m r q : ℕ} (hm : 1 ≤ m)
    (hq : 0 < q) (hqs : q ≤ 2^(r+1)) {X Y : ℝ} (hl : 2^(2*t-1) ≤ X*q)
    (hu : Y*q ≤ 2^(2*t+5)) (hw : 2^(t-r) ≤ Y-X)
    (h₁ : 3*i+4*j+6*m+6*r+11 ≤ 4*t) (h₂ : i+2*m+r ≤ t) (h180 : 180 ≤ t)
    {α β : ℕ → ℝ} (ha : ∀ u, |α u| ≤ 1) (hb : ∀ v, |β v| ≤ 1) :
    |∑ u ∈ Ioc (2^i) (2*2^i), ∑ v ∈ Ioc (2^j) (2*2^j), term θ q X Y α β u v| ≤
      (waveCost t:ℝ)*((Y-X)/2^m)*((t:ℝ)+1)^2*7/40 := by
  have hw0 : 0 < Y-X := lt_of_lt_of_le (by positivity) hw
  by_cases h : i+j+m+r ≤ t
  · have hh : |∑ u ∈ Ioc (2^i) (2*2^i), ∑ v ∈ Ioc (2^j) (2*2^j), term θ q X Y α β u v| ≤
        (2:ℝ)^(i+j) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun u _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => abs_term θ q X Y (ha u) (hb v))).trans_eq ?_
      rw [sum_const,sum_const,Nat.card_Ioc,Nat.card_Ioc,show 2*2^i-2^i=2^i by omega,
        show 2*2^j-2^j=2^j by omega,nsmul_eq_mul,nsmul_eq_mul,mul_one,pow_add]
      push_cast
      rfl
    refine hh.trans ((small_side hw h).trans ?_)
    have hc : (1:ℝ) ≤ waveCost t := by exact_mod_cast (show 1 ≤ waveCost t from Nat.succ_pos _)
    have ht : (6:ℝ) ≤ t+1 := by exact_mod_cast (show 6 ≤ t+1 by omega)
    have hs := mul_le_mul hc (pow_le_pow_left₀ (by norm_num) ht 2) (by norm_num) (by positivity)
    have hA : 0 ≤ (Y-X)/2^m := by positivity
    linarith only [mul_le_mul_of_nonneg_right hs hA,hA]
  let g := i+j+r-t
  let f := i+j+m+r-t
  have hF : (2^f)^2 ≤ (2:ℕ)^j * 2^g := by
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [f,g]; omega)
  have hq' : (q:ℝ) ≤ 2^(r+1) := by exact_mod_cast hqs
  have hlo : 4*((2^i:ℕ):ℝ)*((2^j:ℕ):ℝ)^2*((2^f:ℕ):ℝ)^2 ≤ X := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < q by exact_mod_cast hq)
    refine (mul_le_mul_of_nonneg_left hq' (by positivity)).trans (le_trans ?_ hl)
    push_cast
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [f,g]; omega)
  have hhi : 64*Y*q*((2^f:ℕ):ℝ)^6 ≤ ((2^i:ℕ):ℝ)^3*((2^j:ℕ):ℝ)^2 := by
    rw [mul_assoc 64 Y]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 64)) (by positivity)).trans ?_
    push_cast
    rw [show (64:ℝ)=2^6 by norm_num,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [f,g]; omega)
  have hsize : 256*(q:ℝ)^2*((2^f:ℕ):ℝ)^4 ≤ ((2^i:ℕ):ℝ) := by
    refine le_trans (b:=256*((2:ℝ)^(r+1))^2*((2^f:ℕ):ℝ)^4) (by gcongr) ?_
    push_cast
    rw [show (256:ℝ)=2^8 by norm_num,←pow_mul,←pow_mul,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [f,g]; omega)
  have hHF : (2:ℕ)^g ≤ 2^f := Nat.pow_le_pow_right (by decide) (by dsimp [g,f]; omega)
  have hfirst : (2:ℝ)^i*2^j/2^f ≤ (Y-X)/2^m := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),← pow_add,← pow_add,
      show i+j+m=t-r+f by dsimp [f]; omega,pow_add]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  have hsecond : (2:ℕ)^g = 1 ∨ (Y-X)*(2:ℝ)^g/2^f ≤ (Y-X)/2^m := by
    by_cases he : g = 0
    · left; rw [he,pow_zero]
    right
    rw [show (2:ℝ)^f=2^g*2^m by rw [←pow_add]; congr 1; unfold g f at *; omega]
    exact le_of_eq (by field_simp)
  have hft : 4*(f+1) ≤ t+1 := by dsimp [f,g]; omega
  have hh : harmonic (2^f) ≤ 7*((t:ℝ)+1)/40 := harmonic_fine hft h180
  have hc := hh.trans (cost_sq t)
  have hc₁ : (1:ℝ) ≤ ((t:ℝ)+1)*waveCost t/1024 := by
    nlinarith only [hc,harmonic_one (by positivity : 0 < 2^f),
      show (0:ℝ) ≤ ((t:ℝ)+1)*waveCost t/1024 by positivity]
  have hi := interval_bound (fun u v => θ ((u*v)%q)) q hq (by positivity)
    (by positivity) (by positivity) hHF hF (sub_nonneg.mp hw0.le) hlo hhi hsize
    (fun u _ => ha u) (fun v _ => hb v) hc₁ hc
    (A:=(Y-X)/2^m) (by push_cast; exact hfirst) (by push_cast; exact hsecond)
  simp only [Nat.mod_mul_mod] at hi
  refine hi.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_)
  ring

private theorem blocks_sum (f : ℕ → ℝ) (u : ℕ) :
    ∑ p ∈ Ioc 1 (2^u), f p = ∑ i ∈ range u, ∑ p ∈ Ioc (2^i) (2*2^i), f p := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ,← ih,pow_succ',sum_Ioc_consecutive f
      (one_le_pow₀ (by decide)) (by omega)]

private noncomputable def decay (d i : ℕ) : ℝ := 1/2^(i/d)

private theorem decay_sum {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∑ i ∈ range n, decay d (n-1-i) ≤ 2*(d:ℝ) := by
  rw [sum_range_reflect (decay d)]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have first (a : ℕ) (ha : a ≤ d) : ∑ i ∈ range a, decay d i ≤ d := by
      refine le_trans (b := ∑ _ ∈ range a, (1:ℝ)) (sum_le_sum fun i hi => ?_) ?_
      · rw [decay,Nat.div_eq_of_lt ((mem_range.mp hi).trans_le ha),pow_zero,div_one]
      · simpa using ha
    by_cases h : n ≤ d
    · linarith only [first n h,Nat.cast_nonneg (α:=ℝ) d]
    have he (i : ℕ) : decay d (d+i) = decay d i / 2 := by
      rw [decay,decay,Nat.add_comm d,Nat.add_div_right _ hd,pow_succ,div_mul_eq_div_div]
    have hb := ih (n-d) (by omega)
    have hs := sum_range_add (decay d) d (n-d)
    rw [Nat.add_sub_of_le (by omega : d ≤ n)] at hs
    simp_rw [he,← sum_div] at hs
    linarith only [first d le_rfl,hb,hs]

/-- The two restrictions on the frequency exponent give independent
geometric sums. Only the second one is constant along a whole row. -/
private theorem grid (θ : ℕ → ℝ) {u v t h r q : ℕ} (hm : 40 ≤ h)
    (hq : 0 < q) (hqs : q ≤ 2^(r+1)) {X Y : ℝ} (hl : 2^(2*t-1) ≤ X*q)
    (hu : Y*q ≤ 2^(2*t+5)) (hw : 2^(t-r) ≤ Y-X)
    (h₁ : 3*u+4*v+6*(h-9)+6*r+4 ≤ 4*t) (h₂ : u+2*h+r ≤ t+1) (h180 : 180 ≤ t)
    {α β : ℕ → ℝ} (ha : ∀ p, |α p| ≤ 1) (hb : ∀ d, |β d| ≤ 1) :
    |∑ p ∈ Ioc 1 (2^u), ∑ d ∈ Ioc 1 (2^v), term θ q X Y α β p d| ≤
      (512*4*4+4*(t:ℝ))*((waveCost t:ℝ)*((Y-X)/2^h)*((t:ℝ)+1)^2*7/40) := by
  have hw0 : 0 < Y-X := lt_of_lt_of_le (by positivity) hw
  let C := (waveCost t:ℝ)*((Y-X)/2^h)*((t:ℝ)+1)^2*7/40
  have hc : 0 ≤ C := by unfold C; positivity
  let w := fun i j => 512 * decay 2 (u-1-i) * decay 2 (v-1-j) + decay 2 (u-1-i)
  have hsum : ∑ i ∈ range u, ∑ j ∈ range v, w i j ≤ 512*4*4+4*(t:ℝ) := by
    unfold w
    simp_rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
    rw [← sum_mul,← mul_sum,← mul_sum]
    have h₂ (z : ℕ) : ∑ i ∈ range z, decay 2 (z-1-i) ≤ 4 := by
      exact (decay_sum (by decide : 0 < 2) z).trans (by norm_num)
    have hv : (v:ℝ) ≤ t := by exact_mod_cast (show v ≤ t by omega)
    have pos (z : ℕ) : 0 ≤ ∑ i ∈ range z, decay 2 (z-1-i) :=
      sum_nonneg fun _ _ => by unfold decay; positivity
    linarith only [mul_le_mul (h₂ u) (h₂ v) (pos v) (by norm_num), mul_le_mul hv (h₂ u) (pos u) (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum hc)
  rw [blocks_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  simp_rw [blocks_sum (term θ q X Y α β _) v]
  rw [sum_comm,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [mem_range] at hi hj
  let e := h-9+(u-1-i)/2+(v-1-j)/2
  let f := h+(u-1-i)/2
  refine (rectangle θ (m:=min e f) (by unfold e f; omega) hq hqs hl hu hw
    (by unfold e f; omega) (by unfold e f; omega) h180 ha hb).trans ?_
  have hratio : (2:ℝ)^h / 2^(min e f) ≤ w i j := by
    have he : (2:ℝ)^h / 2^e = 512 * decay 2 (u-1-i) * decay 2 (v-1-j) := by
      unfold e decay
      rw [pow_add,pow_add,show (2:ℝ)^h = 2^(h-9)*2^9 by rw [←pow_add,Nat.sub_add_cancel (by omega)]]
      field_simp
      norm_num
    have hf : (2:ℝ)^h / 2^f = decay 2 (u-1-i) := by
      unfold f decay
      rw [pow_add]
      field_simp
    unfold w
    rw [← he,← hf]
    rcases le_total e f with hl'|hl'
    · rw [min_eq_left hl']; exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hl']; exact le_add_of_nonneg_left (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hratio hc)
  field_simp

/-- Admissible rectangle of label exponents. Either side may play the
Cauchy–Schwarz variable, but the choice is fixed for the whole grid. -/
def admissible (t m u v : ℕ) : Prop :=
  (3*u+4*v+6*m+2 ≤ 4*t ∧ u+m ≤ t+1) ∨
  (3*v+4*u+6*m+2 ≤ 4*t ∧ v+m ≤ t+1)

/-- Separate the frequency savings in the interior and on the long side. -/
def boxRange (t h r u v : ℕ) : Prop :=
  (3*u+4*v+6*(h-9)+6*r+4 ≤ 4*t ∧ u+2*h+r ≤ t+1) ∨
  (3*v+4*u+6*(h-9)+6*r+4 ≤ 4*t ∧ v+2*h+r ≤ t+1)

private theorem grid_bound (θ : ℕ → ℝ) {u v t m r q : ℕ} (hm : 40 ≤ m)
    (hq : 0 < q) (hqs : q ≤ 2^(r+1)) {X Y : ℝ} (hl : 2^(2*t-1) ≤ X*q)
    (hu : Y*q ≤ 2^(2*t+5)) (hw : 2^(t-r) ≤ Y-X) (h : boxRange t m r u v) (h180 : 180 ≤ t)
    {α β : ℕ → ℝ} (ha : ∀ p, |α p| ≤ 1) (hb : ∀ d, |β d| ≤ 1) :
    |∑ p ∈ Ioc 1 (2^u), ∑ d ∈ Icc 1 (2^v), term θ q X Y α β p d| ≤
      7*(waveCost t:ℝ)*((t:ℝ)+2049)*((Y-X)/2^m)*((t:ℝ)+1)^2/10 := by
  have hw0 : 0 < Y-X := lt_of_lt_of_le (by positivity) hw
  have hg : |∑ p ∈ Ioc 1 (2^u), ∑ d ∈ Ioc 1 (2^v), term θ q X Y α β p d| ≤
      (512*4*4+4*(t:ℝ))*((waveCost t:ℝ)*((Y-X)/2^m)*((t:ℝ)+1)^2*7/40) := by
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact grid θ hm hq hqs hl hu hw h₁ h₂ h180 ha hb
    · have he (p d) : term θ q X Y α β p d = term θ q X Y β α d p := by
        unfold term
        rw [mul_comm (α p),mul_comm (p:ℝ),mul_comm p d]
      simp_rw [he]
      rw [sum_comm]
      exact grid θ hm hq hqs hl hu hw h₁ h₂ h180 hb ha
  have hh : |∑ p ∈ Ioc 1 (2^u), term θ q X Y α β p 1| ≤ ((Y-X)/2^m) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => abs_term θ q X Y (ha p) (hb 1)).trans ?_)
    rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one]
    refine le_trans (b := (2:ℝ)^u) (by exact_mod_cast Nat.sub_le _ _) ?_
    exact small_side hw (by unfold boxRange at h; omega)
  have hs : Icc 1 (2^v:ℕ) = insert 1 (Ioc 1 (2^v)) := by
    have := one_le_pow₀ (n:=v) (by decide : 1 ≤ (2:ℕ))
    ext d
    rw [mem_Icc,mem_insert,mem_Ioc]
    omega
  simp_rw [hs,sum_insert (by simp : 1 ∉ Ioc 1 (2^v:ℕ))]
  rw [sum_add_distrib]
  refine (abs_add_le _ _).trans ((add_le_add hh hg).trans ?_)
  have hp : 2 ≤ ((t:ℝ)+1)^2 := by
    have ht : (2:ℝ) ≤ t+1 := by exact_mod_cast (show 2 ≤ t+1 by omega)
    nlinarith only [ht]
  have hz : 0 < (Y-X)/2^m := by positivity
  have hc : (1:ℝ) ≤ waveCost t := by exact_mod_cast (show 1 ≤ waveCost t from Nat.succ_pos _)
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hc hp zero_le_two (by positivity)) hz.le,hz]

theorem exponential {m t : ℕ} (hm : 800 ≤ m) (ht : t ≤ 11000*m) :
    2049*(t+1)^9 ≤ 2^(m/3-1) := by
  have grow (q : ℕ) (hq : 28 ≤ q) : 1000000*(q+1) ≤ 2^q := by
    induction q,hq using Nat.le_induction with
    | base => norm_num
    | succ q _ ih => rw [pow_succ]; omega
  let q := (m/3-13)/9
  have he : t+1 ≤ 2^q := by
    refine le_trans ?_ (grow q (by unfold q; omega))
    unfold q
    omega
  refine le_trans (Nat.mul_le_mul (by decide : 2049 ≤ 2^12) (Nat.pow_le_pow_left he 9)) ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold q; omega)

/-- A signed sum of fractional-part differences with arbitrary label
masks, allowing a shift depending on the product modulo q. -/
theorem dyadic_sum_bound (θ : ℕ → ℝ) {u v t m r q : ℕ}
    {scale : ℕ} (hm : 40 ≤ m) (ht : 7*waveCost t*(t+2049)*(t+1)^2*scale ≤ 10*2^m)
    (h180 : 180 ≤ t)
    (hq : 0 < q) (hqs : q ≤ 2^(r+1))
    {X Y : ℝ} (hl : 2^(2*t-1) ≤ X*q) (hu : Y*q ≤ 2^(2*t+5)) (hw : 2^(t-r) ≤ Y-X)
    (h : boxRange t m r u v)
    {P D : Finset ℕ} (hp : ∀ p ∈ P, 1 < p ∧ p ≤ 2^u) (hd : D ⊆ Icc 1 (2^v))
    {α β : ℕ → ℝ} (ha : ∀ p ∈ P, |α p| ≤ 1) (hb : ∀ d, |β d| ≤ 1) :
    (scale:ℝ) * |∑ p ∈ P, ∑ d ∈ D,
      α p * β d * (Int.fract (Y/((p:ℝ)*d)+θ ((p*d)%q)) -
        Int.fract (X/((p:ℝ)*d)+θ ((p*d)%q)))| ≤ Y-X := by
  have hw0 : 0 < Y-X := lt_of_lt_of_le (by positivity) hw
  let a := fun p => if p ∈ P then α p else 0
  let b := fun d => if d ∈ D then β d else 0
  have ha' (p : ℕ) : |a p| ≤ 1 := by
    by_cases h : p ∈ P
    · simpa only [a,ite_eq_left h] using ha p h
    · simp [a,h]
  have hb' (d : ℕ) : |b d| ≤ 1 := by
    by_cases h : d ∈ D
    · simpa only [b,ite_eq_left h] using hb d
    · simp [b,h]
  have he : (∑ p ∈ P, ∑ d ∈ D, term θ q X Y α β p d) =
      ∑ p ∈ Ioc 1 (2^u), ∑ d ∈ Icc 1 (2^v), term θ q X Y a b p d := by
    refine Eq.trans ?_ (sum_subset (fun p h => mem_Ioc.mpr (hp p h))
      (fun p _ h => by simp [term,a,h]))
    refine sum_congr rfl fun p hp => ?_
    refine Eq.trans ?_ (sum_subset hd fun d _ h => by simp [term,b,h])
    exact sum_congr rfl fun d hd => by simp [term,a,b,hp,hd]
  have hs : 7*(waveCost t:ℝ)*((t:ℝ)+2049)*((t:ℝ)+1)^2*scale ≤ 10*(2:ℝ)^m := by exact_mod_cast ht
  change (scale:ℝ) * |∑ p ∈ P, ∑ d ∈ D, term θ q X Y α β p d| ≤ Y-X
  rw [he]
  refine (mul_le_mul_of_nonneg_left (grid_bound θ hm hq hqs hl hu hw h h180 ha' hb')
    (Nat.cast_nonneg scale)).trans ?_
  calc
    _ = 7*(waveCost t:ℝ)*((t:ℝ)+2049)*((t:ℝ)+1)^2*scale*((Y-X)/2^m)/10 := by ring
    _ ≤ 10*(2:ℝ)^m*((Y-X)/2^m)/10 := by gcongr
    _ = _ := by field_simp

theorem box_of_admissible {t m r u v : ℕ} (hm : 279 ≤ m)
    (h : admissible t (m+r) u v) :
    boxRange t (m/3-1) r u v := by
  unfold admissible at h
  unfold boxRange
  omega

theorem cost_of_power {t m r u v z : ℕ} (hm : 279 ≤ m)
    (h : admissible t (m+r) u v) (ht : 2049*(t+1)^(z+4) ≤ 2^(m/3-1)) :
    waveCost t*(t+2049)*(t+1)^2*t^z ≤ 2^(m/3-1) := by
  have hl : 400 ≤ t := by unfold admissible at h; omega
  refine le_trans ?_ ht
  rw [show z+4=4+z by omega,pow_add,←mul_assoc]
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (by omega : t ≤ t+1) _)
  rw [show (t+1)^4=(t+1)^2*(t+1)^2 by ring,←mul_assoc]
  apply Nat.mul_le_mul_right
  have hc : waveCost t ≤ 513 := (Nat.succ_le_succ (Nat.div_le_self _ _)).trans (by norm_num)
  refine (Nat.mul_le_mul_right (t+2049) hc).trans ?_
  nlinarith

private theorem term_le (θ : ℕ → ℝ) (q : ℕ) (X Y : ℝ) {α β : ℕ → ℝ} {u v : ℕ} (hb : |β v| ≤ 1) :
    |term θ q X Y α β u v| ≤ |α u| := by
  unfold term
  rw [abs_mul,abs_mul]
  have h (x y : ℝ) : |Int.fract y - Int.fract x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [Int.fract_nonneg x, Int.fract_lt_one x, Int.fract_nonneg y,
      Int.fract_lt_one y]
  exact (mul_le_of_le_one_right (by positivity) (h _ _)).trans
    (mul_le_of_le_one_right (abs_nonneg _) hb)

private theorem norm_small_side {u t m r : ℕ} {X Y : ℝ} (hw : 2^(t-r) ≤ Y-X)
    (hu : u+(m/3-1)+r ≤ t) : (2:ℝ)^u ≤ (Y-X)/2^(m/3-1) := by
  rw [le_div_iff₀ (by positivity),← pow_add]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : u+(m/3-1) ≤ t-r)).trans hw

theorem rectangle_of_sq (θ : ℕ → ℝ) {i j t m r q : ℕ} (hm : 800 ≤ m)
    (hq : 0 < q) (hqs : q ≤ 2^(r+1)) {X Y : ℝ} (hl : 2^(2*t-1) ≤ X*q)
    (hu : Y*q ≤ 2^(2*t+5)) (hw : 2^(t-r) ≤ Y-X)
    (h₁ : 3*i+4*j+6*(m+r)+2 ≤ 4*t) (h₂ : i+(m+r) ≤ t+1)
    {α β : ℕ → ℝ} (ha : (∑ u ∈ Ioc (2^i) (2*2^i), |α u|^2) ≤ ((2^i:ℕ):ℝ))
    (hb : ∀ v ∈ Ioc (2^j) (2*2^j), |β v| ≤ 1) :
    |∑ u ∈ Ioc (2^i) (2*2^i), ∑ v ∈ Ioc (2^j) (2*2^j),
      α u * β v * (Int.fract (Y/((u:ℝ)*v)+θ ((u*v)%q)) -
        Int.fract (X/((u:ℝ)*v)+θ ((u*v)%q)))| ≤
      2048*((Y-X)/2^(m/3-1))*((t:ℝ)+1)^2 := by
  change |∑ u ∈ Ioc (2^i) (2*2^i), ∑ v ∈ Ioc (2^j) (2*2^j), term θ q X Y α β u v| ≤ _
  have hw0 : 0 < Y-X := lt_of_lt_of_le (by positivity) hw
  by_cases h : i+j+(m/3-1)+r ≤ t
  · have hh : |∑ u ∈ Ioc (2^i) (2*2^i), ∑ v ∈ Ioc (2^j) (2*2^j), term θ q X Y α β u v| ≤
        (2:ℝ)^(i+j) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun u _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv =>
          term_le θ q X Y (α:=α) (u:=u) (hb v hv))).trans ?_
      simp only [sum_const,Nat.card_Ioc,show 2*2^j-2^j=2^j by omega,nsmul_eq_mul,←mul_sum]
      refine (mul_le_mul_of_nonneg_left (sum_abs_of_sq ha) (by positivity)).trans_eq ?_
      push_cast
      rw [pow_add,mul_comm]
    refine hh.trans ((norm_small_side hw h).trans ?_)
    exact le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2048))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) t])))
  let g := i+j+(m/3-1)+r-t
  let f := g + (m/3-1)
  have hF : (2^f)^2 ≤ (2:ℕ)^j * 2^g := by
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [f,g]; omega)
  have hq' : (q:ℝ) ≤ 2^(r+1) := by exact_mod_cast hqs
  have hlo : 4*((2^i:ℕ):ℝ)*((2^j:ℕ):ℝ)^2*((2^f:ℕ):ℝ)^2 ≤ X := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < q by exact_mod_cast hq)
    refine (mul_le_mul_of_nonneg_left hq' (by positivity)).trans (le_trans ?_ hl)
    push_cast
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [f,g]; omega)
  have hhi : 64*Y*q*((2^f:ℕ):ℝ)^6 ≤ ((2^i:ℕ):ℝ)^3*((2^j:ℕ):ℝ)^2 := by
    rw [mul_assoc 64 Y]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 64)) (by positivity)).trans ?_
    push_cast
    rw [show (64:ℝ)=2^6 by norm_num,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [f,g]; omega)
  have hsize : 256*(q:ℝ)^2*((2^f:ℕ):ℝ)^4 ≤ ((2^i:ℕ):ℝ) := by
    refine le_trans (b:=256*((2:ℝ)^(r+1))^2*((2^f:ℕ):ℝ)^4) (by gcongr) ?_
    push_cast
    rw [show (256:ℝ)=2^8 by norm_num,←pow_mul,←pow_mul,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [f,g]; omega)
  have hHF : (2:ℕ)^g ≤ 2^f := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hi := interval_bound_of_sq (fun u v => θ ((u*v)%q)) q hq (by positivity)
    (by positivity) (by positivity) hHF hF (sub_nonneg.mp hw0.le) hlo hhi hsize
    ha hb
  simp only [Nat.mod_mul_mod] at hi
  refine hi.trans ?_
  have hfirst : (2:ℝ)^i*2^j/2^g ≤ (Y-X)/2^(m/3-1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),← pow_add,← pow_add,
      show i+j+(m/3-1)=t-r+g by dsimp [g]; omega,pow_add]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  have hsecond : (Y-X)*(2:ℝ)^g/2^f = (Y-X)/2^(m/3-1) := by
    rw [show (2:ℝ)^f=2^g*2^(m/3-1) by rw [← pow_add]]
    field_simp
  have hft : f ≤ t := by dsimp [f,g]; omega
  have hh : harmonic (2^f) ≤ (t:ℝ)+1 :=
    (harmonic_dyadic f).trans (by gcongr)
  push_cast
  rw [hsecond]
  refine le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (add_le_add_left hfirst _) (by norm_num : (0:ℝ) ≤ 1024))
    (pow_le_pow_left₀ (by unfold harmonic; positivity) hh 2)
    (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)


theorem dyadic_scaled (θ : ℕ → ℝ) {u v t m r q : ℕ}
    (hm : 800 ≤ m) {R : ℕ} (ht : 2049*(t+1)^4*R ≤ 2^(m/3-1)) (hq : 0 < q) (hqs : q ≤ 2^(r+1))
    {X Y : ℝ} (hl : 2^(2*t-1) ≤ X*q) (hu : Y*q ≤ 2^(2*t+5)) (hw : 2^(t-r) ≤ Y-X)
    (h : admissible t (m+r) u v)
    {P D : Finset ℕ} (hp : ∀ p ∈ P, 1 < p ∧ p ≤ 2^u) (hd : D ⊆ Icc 1 (2^v))
    {α β : ℕ → ℝ} (ha : ∀ p ∈ P, |α p| ≤ 1) (hb : ∀ d, |β d| ≤ 1) :
    (R:ℝ) * |∑ p ∈ P, ∑ d ∈ D,
      α p * β d * (Int.fract (Y/((p:ℝ)*d)+θ ((p*d)%q)) -
        Int.fract (X/((p:ℝ)*d)+θ ((p*d)%q)))| ≤ Y-X := by
  have t0 : 799 ≤ t := by unfold admissible at h; omega
  have c : waveCost t ≤ 513 := (Nat.succ_le_succ (Nat.div_le_self _ _)).trans (by norm_num)
  have a : waveCost t*(t+2049) ≤ 2049*(t+1)^2 := by
    calc
      _ ≤ (t+1)*(2049*(t+1)) := Nat.mul_le_mul (c.trans (by omega)) (by omega)
      _ = _ := by ring
  have d := Nat.mul_le_mul_right ((t+1)^2*R) a
  have hR : waveCost t*(t+2049)*(t+1)^2*R ≤ 2^(m/3-1) := by
    refine le_trans ?_ ht
    calc
      _ = waveCost t*(t+2049)*((t+1)^2*R) := by ring
      _ ≤ _ := d
      _ = _ := by ring
  exact dyadic_sum_bound θ (by omega) (by rw [show 7*waveCost t*(t+2049)*(t+1)^2*R=7*(waveCost t*(t+2049)*(t+1)^2*R) by ring]; omega)
    (by omega) hq hqs hl hu hw (box_of_admissible (by omega) h) hp hd ha hb

end Legendre.Reciprocal
