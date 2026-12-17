import Legendre.IntervalWave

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

private noncomputable def term (θ : ℕ → ℕ → ℝ) (X Y : ℝ) (α β : ℕ → ℝ) (u v : ℕ) :=
  α u * β v * (Int.fract (Y/((u:ℝ)*v)+θ u v) - Int.fract (X/((u:ℝ)*v)+θ u v))

private theorem abs_term (θ : ℕ → ℕ → ℝ) (X Y : ℝ) {α β : ℕ → ℝ} {u v : ℕ} (ha : |α u| ≤ 1) (hb : |β v| ≤ 1) :
    |term θ X Y α β u v| ≤ 1 := by
  unfold term
  rw [abs_mul,abs_mul]
  have h (x y : ℝ) : |Int.fract y - Int.fract x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [Int.fract_nonneg x, Int.fract_lt_one x, Int.fract_nonneg y,
      Int.fract_lt_one y]
  exact mul_le_one₀ (mul_le_one₀ ha (abs_nonneg _) hb) (abs_nonneg _) (h _ _)

private theorem small_side {u t m r : ℕ} {X Y : ℝ} (hw : 2^(t-r) ≤ Y-X)
    (hu : u+(m/3-1)+r ≤ t) : (2:ℝ)^u ≤ (Y-X)/2^(m/3-1) := by
  rw [le_div_iff₀ (by positivity),← pow_add]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : u+(m/3-1) ≤ t-r)).trans hw

private theorem rectangle (σ : ℕ → ℝ) {i j t m r s : ℕ} (hm : 800 ≤ m) (hs : 3*s ≤ m)
    {X Y : ℝ} (hl : 2^(2*(t-s)) ≤ X)
    (hu : Y ≤ 2^(2*t+2)) (hw : 2^(t-r) ≤ Y-X)
    (h₁ : 3*i+4*j+6*(m+r)+2 ≤ 4*t) (h₂ : i+(m+r) ≤ t+1)
    {α β : ℕ → ℝ} (ha : ∀ u, |α u| ≤ 1) (hb : ∀ v, |β v| ≤ 1) :
    |∑ u ∈ Ioc (2^i) (2*2^i), ∑ v ∈ Ioc (2^j) (2*2^j), term (fun _ => σ) X Y α β u v| ≤
      2048*((Y-X)/2^(m/3-1))*((t:ℝ)+1)^2 := by
  have hw0 : 0 < Y-X := lt_of_lt_of_le (by positivity) hw
  by_cases h : i+j+(m/3-1)+r ≤ t
  · have hh : |∑ u ∈ Ioc (2^i) (2*2^i), ∑ v ∈ Ioc (2^j) (2*2^j), term (fun _ => σ) X Y α β u v| ≤
        (2:ℝ)^(i+j) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun u _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => abs_term (fun _ => σ) X Y (ha u) (hb v))).trans_eq ?_
      rw [sum_const,sum_const,Nat.card_Ioc,Nat.card_Ioc,show 2*2^i-2^i=2^i by omega,
        show 2*2^j-2^j=2^j by omega,nsmul_eq_mul,nsmul_eq_mul,mul_one,pow_add]
      push_cast
      rfl
    refine hh.trans ((small_side hw h).trans ?_)
    exact le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2048))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) t])))
  let g := i+j+(m/3-1)+r-t
  let f := g + (m/3-1)
  have hF : (2^f)^2 ≤ (2:ℕ)^j * 2^g := by
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [f,g]; omega)
  have hlo : ((2^i:ℕ):ℝ)*((2^j:ℕ):ℝ)^2*((2^f:ℕ):ℝ)^2 ≤ X := by
    apply le_trans _ hl
    push_cast
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [f,g]; omega)
  have hhi : Y*((2^f:ℕ):ℝ)^6 ≤ ((2^i:ℕ):ℝ)^3*((2^j:ℕ):ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
    push_cast
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [f,g]; omega)
  have hHF : (2:ℕ)^g ≤ 2^f := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  refine (interval_bound σ (by positivity) (by positivity) (by positivity) hHF hF
    (sub_nonneg.mp hw0.le) hlo hhi (fun u _ => ha u) (fun v _ => hb v)).trans ?_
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

private def shift (θ : ℕ → ℝ) (q u v : ℕ) := θ ((u*v)%q)

/-- Split only the first coordinate modulo q: after that the phase
translation is a function of the second coordinate. The extra 3s
in the level supplies s additional frequency bits, paying for all q
classes without a second split. -/
private theorem split_rectangle (θ : ℕ → ℝ) {i j t m r s q : ℕ}
    (hm : 800 ≤ m) (hq : 0 < q) (hqs : q ≤ 2^s) {X Y : ℝ} (hl : 2^(2*(t-s)) ≤ X)
    (hu : Y ≤ 2^(2*t+2)) (hw : 2^(t-r) ≤ Y-X)
    (h₁ : 3*i+4*j+6*(m+r+3*s)+2 ≤ 4*t) (h₂ : i+(m+r+3*s) ≤ t+1)
    {α β : ℕ → ℝ} (ha : ∀ u, |α u| ≤ 1) (hb : ∀ v, |β v| ≤ 1) :
    |∑ u ∈ Ioc (2^i) (2*2^i), ∑ v ∈ Ioc (2^j) (2*2^j), term (shift θ q) X Y α β u v| ≤
      2048*((Y-X)/2^(m/3-1))*((t:ℝ)+1)^2 := by
  let a := fun z u : ℕ => if u%q = z then α u else 0
  let C := 2048*((Y-X)/2^((m+3*s)/3-1))*((t:ℝ)+1)^2
  have he : (∑ u ∈ Ioc (2^i) (2*2^i), ∑ v ∈ Ioc (2^j) (2*2^j), term (shift θ q) X Y α β u v) =
      ∑ z ∈ range q, ∑ u ∈ Ioc (2^i) (2*2^i), ∑ v ∈ Ioc (2^j) (2*2^j),
        term (fun _ => shift θ q z) X Y (a z) β u v := by
    rw [sum_comm (s:=range q)]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm (s:=range q)]
    refine sum_congr rfl fun v _ => ?_
    simp [term,shift,a,ite_mul,Nat.mod_lt _ hq]
  have hw0 : 0 < Y-X := lt_of_lt_of_le (by positivity) hw
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => C) fun z _ => ?_).trans ?_)
  · refine rectangle (shift θ q z) (m:=m+3*s) (by omega) (by omega) hl hu hw
      (by omega) (by omega) (fun u => ?_) hb
    unfold a
    split
    · exact ha u
    · norm_num
  rw [sum_const,card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hqs : (q:ℝ) ≤ 2^s)
    (by unfold C; positivity)).trans_eq ?_
  unfold C
  rw [show (m+3*s)/3-1=m/3-1+s by omega,pow_add]
  field_simp

private theorem blocks_sum (f : ℕ → ℝ) (u : ℕ) :
    ∑ p ∈ Ioc 1 (2^u), f p = ∑ i ∈ range u, ∑ p ∈ Ioc (2^i) (2*2^i), f p := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ,← ih,pow_succ',sum_Ioc_consecutive f
      (one_le_pow₀ (by decide)) (by omega)]

private theorem grid (θ : ℕ → ℝ) {u v t m r s q : ℕ} (hm : 800 ≤ m)
    (hq : 0 < q) (hqs : q ≤ 2^s) {X Y : ℝ} (hl : 2^(2*(t-s)) ≤ X)
    (hu : Y ≤ 2^(2*t+2)) (hw : 2^(t-r) ≤ Y-X) (h₁ : 3*u+4*v+6*(m+r+3*s)+2 ≤ 4*t) (h₂ : u+(m+r+3*s) ≤ t+1)
    {α β : ℕ → ℝ} (ha : ∀ p, |α p| ≤ 1) (hb : ∀ d, |β d| ≤ 1) :
    |∑ p ∈ Ioc 1 (2^u), ∑ d ∈ Ioc 1 (2^v), term (shift θ q) X Y α β p d| ≤
      (u:ℝ)*v*(2048*((Y-X)/2^(m/3-1))*((t:ℝ)+1)^2) := by
  rw [blocks_sum]
  let C := 2048*((Y-X)/2^(m/3-1))*((t:ℝ)+1)^2
  have he : (u:ℝ)*v*C = ∑ _i ∈ range u, ∑ _j ∈ range v, C := by
    rw [sum_const,sum_const,card_range,card_range,nsmul_eq_mul,nsmul_eq_mul,mul_assoc]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  simp_rw [blocks_sum (term (shift θ q) X Y α β _) v]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [mem_range] at hi hj
  exact split_rectangle θ hm hq hqs hl hu hw (by omega) (by omega) ha hb

/-- Admissible rectangle of label exponents. Either side may play the
Cauchy–Schwarz variable, but the choice is fixed for the whole grid. -/
def admissible (t m u v : ℕ) : Prop :=
  (3*u+4*v+6*m+2 ≤ 4*t ∧ u+m ≤ t+1) ∨
  (3*v+4*u+6*m+2 ≤ 4*t ∧ v+m ≤ t+1)

private theorem grid_bound (θ : ℕ → ℝ) {u v t m r s q : ℕ} (hm : 800 ≤ m)
    (hq : 0 < q) (hqs : q ≤ 2^s) {X Y : ℝ} (hl : 2^(2*(t-s)) ≤ X)
    (hu : Y ≤ 2^(2*t+2)) (hw : 2^(t-r) ≤ Y-X) (h : admissible t (m+r+3*s) u v)
    {α β : ℕ → ℝ} (ha : ∀ p, |α p| ≤ 1) (hb : ∀ d, |β d| ≤ 1) :
    |∑ p ∈ Ioc 1 (2^u), ∑ d ∈ Icc 1 (2^v), term (shift θ q) X Y α β p d| ≤
      2049*((Y-X)/2^(m/3-1))*((t:ℝ)+1)^4 := by
  have hw0 : 0 < Y-X := lt_of_lt_of_le (by positivity) hw
  have hg : |∑ p ∈ Ioc 1 (2^u), ∑ d ∈ Ioc 1 (2^v), term (shift θ q) X Y α β p d| ≤
      (u:ℝ)*v*(2048*((Y-X)/2^(m/3-1))*((t:ℝ)+1)^2) := by
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact grid θ hm hq hqs hl hu hw h₁ h₂ ha hb
    · have he (p d) : term (shift θ q) X Y α β p d = term (shift θ q) X Y β α d p := by
        unfold term shift
        rw [mul_comm (α p),mul_comm (p:ℝ),mul_comm p d]
      simp_rw [he]
      rw [sum_comm,mul_comm (u:ℝ)]
      exact grid θ hm hq hqs hl hu hw h₁ h₂ hb ha
  have hh : |∑ p ∈ Ioc 1 (2^u), term (shift θ q) X Y α β p 1| ≤ ((Y-X)/2^(m/3-1)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => abs_term (shift θ q) X Y (ha p) (hb 1)).trans ?_)
    rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one]
    refine le_trans (b := (2:ℝ)^u) (by exact_mod_cast Nat.sub_le _ _) ?_
    exact small_side hw (by unfold admissible at h; omega)
  have hs : Icc 1 (2^v:ℕ) = insert 1 (Ioc 1 (2^v)) := by
    have := one_le_pow₀ (n:=v) (by decide : 1 ≤ (2:ℕ))
    ext d
    rw [mem_Icc,mem_insert,mem_Ioc]
    omega
  simp_rw [hs,sum_insert (by simp : 1 ∉ Ioc 1 (2^v:ℕ))]
  rw [sum_add_distrib]
  refine (abs_add_le _ _).trans ((add_le_add hh hg).trans ?_)
  have h₁ : (u:ℝ) ≤ t+1 := by exact_mod_cast (by unfold admissible at h; omega : u ≤ t+1)
  have h₂ : (v:ℝ) ≤ t+1 := by exact_mod_cast (by unfold admissible at h; omega : v ≤ t+1)
  have h₃ : (1:ℝ) ≤ ((t:ℝ)+1)^4 :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity :
      0 ≤ 2048*((Y-X)/2^(m/3-1))*((t:ℝ)+1)^2)
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ ((Y-X)/2^(m/3-1)))]

private theorem exponential {m t : ℕ} (hm : 800 ≤ m) (ht : t ≤ 10700*m) :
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
theorem dyadic_discrepancy (θ : ℕ → ℝ) {u v t m r s q : ℕ}
    (hm : 800 ≤ m) (ht : t ≤ 10700*m) (hq : 0 < q) (hqs : q ≤ 2^s)
    {X Y : ℝ} (hl : 2^(2*(t-s)) ≤ X) (hu : Y ≤ 2^(2*t+2)) (hw : 2^(t-r) ≤ Y-X)
    (h : admissible t (m+r+3*s) u v)
    {P D : Finset ℕ} (hp : ∀ p ∈ P, 1 < p ∧ p ≤ 2^u) (hd : D ⊆ Icc 1 (2^v))
    {α β : ℕ → ℝ} (ha : ∀ p ∈ P, |α p| ≤ 1) (hb : ∀ d, |β d| ≤ 1) :
    (t:ℝ)^5 * |∑ p ∈ P, ∑ d ∈ D,
      α p * β d * (Int.fract (Y/((p:ℝ)*d)+θ ((p*d)%q)) -
        Int.fract (X/((p:ℝ)*d)+θ ((p*d)%q)))| ≤ Y-X := by
  have hw0 : 0 < Y-X := lt_of_lt_of_le (by positivity) hw
  let a := fun p => if p ∈ P then α p else 0
  let b := fun d => if d ∈ D then β d else 0
  have ha' (p : ℕ) : |a p| ≤ 1 := by
    by_cases h : p ∈ P
    · simpa only [a,if_pos h] using ha p h
    · simp [a,h]
  have hb' (d : ℕ) : |b d| ≤ 1 := by
    by_cases h : d ∈ D
    · simpa only [b,if_pos h] using hb d
    · simp [b,h]
  have he : (∑ p ∈ P, ∑ d ∈ D, term (shift θ q) X Y α β p d) =
      ∑ p ∈ Ioc 1 (2^u), ∑ d ∈ Icc 1 (2^v), term (shift θ q) X Y a b p d := by
    refine Eq.trans ?_ (sum_subset (fun p h => mem_Ioc.mpr (hp p h))
      (fun p _ h => by simp [term,a,h]))
    refine sum_congr rfl fun p hp => ?_
    refine Eq.trans ?_ (sum_subset hd fun d _ h => by simp [term,b,h])
    exact sum_congr rfl fun d hd => by simp [term,a,b,hp,hd]
  have hs : 2049*((t:ℝ)+1)^9 ≤ (2:ℝ)^(m/3-1) := by exact_mod_cast exponential hm ht
  change (t:ℝ)^5 * |∑ p ∈ P, ∑ d ∈ D, term (shift θ q) X Y α β p d| ≤ Y-X
  rw [he]
  refine (mul_le_mul
    (pow_le_pow_left₀ (Nat.cast_nonneg t) (le_add_of_nonneg_right zero_le_one) 5)
    (grid_bound θ hm hq hqs hl hu hw h ha' hb') (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = 2049*((t:ℝ)+1)^9*((Y-X)/2^(m/3-1)) := by ring
    _ ≤ (2:ℝ)^(m/3-1)*((Y-X)/2^(m/3-1)) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by field_simp

end Legendre.Reciprocal
