import Legendre.Bilinear
import Legendre.Saw

/-!
# Bilinear discrepancy across a dyadic box

At frequency h ≤ F, split the short variable into blocks of length F².
This gives a full factor F of cancellation, provided F² ≤ V,
UV²F² ≤ Y and YF⁷ ≤ U³V². This choice is made afresh on each dyadic
rectangle, so the final hypotheses depend just on the two upper cutoffs.
-/

open Finset
namespace Legendre.Reciprocal

private theorem full_block {U V : ℕ} :
    productBlock U V 0 (2*U*(2*V)) = (Ioc U (2*U)) ×ˢ (Ioc V (2*V)) := by
  apply filter_true_of_mem
  intro z hz
  obtain ⟨hu,hv⟩ := mem_product.mp hz
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hu
  obtain ⟨h₃,h₄⟩ := mem_Ioc.mp hv
  exact ⟨Nat.mul_pos (Nat.zero_lt_of_lt h₁) (Nat.zero_lt_of_lt h₃), Nat.mul_le_mul h₂ h₄⟩

private theorem flat_wave {U V F : ℕ} (hU : 0 < U) (hV : 0 < V) (hF : 0 < F)
    (hf : F^2 ≤ V) {X : ℝ} (hlo : (U:ℝ)*V^2*F^2 ≤ X)
    (hhi : X*F^6 ≤ (U:ℝ)^3*V^2) {α β : ℕ → ℂ}
    (ha : ∀ u ∈ Ioc U (2*U), ‖α u‖ ≤ 1) (hb : ∀ v ∈ Ioc V (2*V), ‖β v‖ ≤ 1) :
    ‖∑ z ∈ (Ioc U (2*U)) ×ˢ (Ioc V (2*V)),
      α z.1 * β z.2 * e (X/((z.1:ℝ)*z.2))‖ ≤ 25*U*V/(F:ℝ) := by
  let T := X*(F:ℝ)^2/(U*(V:ℝ)^2)
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hlo
  have ht : 0 < T := by unfold T; positivity
  have h₁ : (F:ℝ)^2 ≤ Real.sqrt T := by
    apply (Real.le_sqrt (by positivity) ht.le).mpr
    unfold T
    field_simp
    linarith only [hlo]
  have h₂ : (F:ℝ)^2 * Real.sqrt T ≤ U := by
    rw [mul_comm,← le_div_iff₀ (by positivity),Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    unfold T
    field_simp
    linarith only [hhi]
  have h₃ : (F:ℝ)^2 * (U/Real.sqrt T) ≤ U := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h₄ : (U:ℝ) + 32*F^2*(Real.sqrt T + 8*U/Real.sqrt T) ≤ 289*U := by
    rw [mul_div_assoc 8]
    linarith only [h₂,h₃]
  have h := bilinear 0 (2*U*(2*V)) hU hV (pow_pos hF 2) hf hx ha hb
  rw [full_block] at h
  simp only [Nat.cast_pow] at h
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_comm]
  refine h.trans ((mul_le_mul_of_nonneg_left h₄ (by positivity)).trans ?_)
  nlinarith only [show (0:ℝ) ≤ (U*V:ℝ)^2 from sq_nonneg _]

private theorem harmonic_dyadic (g : ℕ) : harmonic (2^g) ≤ (g:ℝ)+1 := by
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

private theorem flat_bound {U V g : ℕ} (hU : 0 < U) (hV : 0 < V)
    (hf : (2^g)^2 ≤ V) {Y : ℝ} (hlo : (U:ℝ)*V^2*(2^g)^2 ≤ Y)
    (hhi : Y*(2^g)^7 ≤ (U:ℝ)^3*V^2) {α β : ℕ → ℝ}
    (ha : ∀ u ∈ Ioc U (2*U), |α u| ≤ 1) (hb : ∀ v ∈ Ioc V (2*V), |β v| ≤ 1) :
    |∑ u ∈ Ioc U (2*U), ∑ v ∈ Ioc V (2*V),
      α u * β v * (Int.fract (Y/((u:ℝ)*v)) - 1/2)| ≤ 416*U*V/2^g*((g:ℝ)+1) := by
  let S := (Ioc U (2*U)) ×ˢ (Ioc V (2*V))
  let F : ℕ := 2^g
  let w := fun z : ℕ × ℕ => α z.1 * β z.2
  let x := fun z : ℕ × ℕ => Y/((z.1:ℝ)*z.2)
  have hc : S.card = U*V := by
    unfold S
    rw [card_product,Nat.card_Ioc,Nat.card_Ioc,show 2*U-U=U by omega,show 2*V-V=V by omega]
  have hw : ∀ z ∈ S, |w z| ≤ 1 := by
    intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    unfold w
    rw [abs_mul]
    exact mul_le_one₀ (ha _ hu) (abs_nonneg _) (hb _ hv)
  have hf' : (F:ℝ) = 2^g := by simp [F]
  have hF : 0 < F := pow_pos (by decide) g
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hlo
  have hat (a b : ℕ → ℝ) (ha : ∀ u ∈ Ioc U (2*U), |a u| ≤ 1)
      (hb : ∀ v ∈ Ioc V (2*V), |b v| ≤ 1) (h : ℕ) (hh : h ∈ Icc 1 F) :
      ‖∑ z ∈ S, (↑(a z.1 * b z.2):ℂ) * e (h * x z)‖ ≤ 25*U*V/(F:ℝ) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hh
    have hl : (U:ℝ)*V^2*F^2 ≤ h*Y := by
      rw [hf']
      exact hlo.trans (le_mul_of_one_le_left hy.le (by exact_mod_cast h₁))
    have hu : h*Y*F^6 ≤ (U:ℝ)^3*V^2 := by
      calc
        _ ≤ F*Y*F^6 := by gcongr
        _ = Y*(2^g)^7 := by rw [hf']; ring
        _ ≤ _ := hhi
    simpa only [S,x,Complex.ofReal_mul,mul_div_assoc] using
      flat_wave hU hV hF hf hl hu (α:=fun u => (a u:ℂ)) (β:=fun v => (b v:ℂ))
        (by simpa only [Complex.norm_real,Real.norm_eq_abs] using ha)
        (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb)
  have ht := saw_bound (x:=x) hF (by positivity) hw (hat α β ha hb)
    (by simpa only [w,abs_mul] using
      hat (fun u => |α u|) (fun v => |β v|) (by simpa using ha) (by simpa using hb))
  rw [hc,Nat.cast_mul,hf',show harmonic F = harmonic (2^g) from rfl] at ht
  change |∑ z ∈ S, w z * (Int.fract (x z) - 1/2)| ≤ _ at ht
  unfold S at ht
  rw [sum_product] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left (harmonic_dyadic g) (by positivity)).trans_eq (by ring))

private noncomputable def term (Y : ℝ) (α β : ℕ → ℝ) (u v : ℕ) :=
  α u * β v * (Int.fract (Y/((u:ℝ)*v)) - 1/2)

private theorem abs_term (Y : ℝ) {α β : ℕ → ℝ} {u v : ℕ} (ha : |α u| ≤ 1) (hb : |β v| ≤ 1) :
    |term Y α β u v| ≤ 1 := by
  unfold term
  rw [abs_mul,abs_mul]
  have h (x : ℝ) : |Int.fract x - 1/2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [Int.fract_nonneg x, Int.fract_lt_one x]
  exact mul_le_one₀ (mul_le_one₀ ha (abs_nonneg _) hb) (abs_nonneg _) (h _)

private theorem rectangle {i j t m : ℕ} {Y : ℝ} (hl : 2^(2*t) ≤ Y)
    (hu : Y ≤ 2^(2*t+2)) (h₁ : 4*i+5*j+7*m+2 ≤ 5*t) (h₂ : 2*i+j+2*m ≤ 2*t)
    {α β : ℕ → ℝ} (ha : ∀ u, |α u| ≤ 1) (hb : ∀ v, |β v| ≤ 1) :
    |∑ u ∈ Ioc (2^i) (2*2^i), ∑ v ∈ Ioc (2^j) (2*2^j), term Y α β u v| ≤
      416*2^(t-m)*((t:ℝ)+1) := by
  by_cases h : i+j+m ≤ t
  · have hh : |∑ u ∈ Ioc (2^i) (2*2^i), ∑ v ∈ Ioc (2^j) (2*2^j), term Y α β u v| ≤
        (2:ℝ)^(i+j) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun u _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => abs_term Y (ha u) (hb v))).trans_eq ?_
      rw [sum_const,sum_const,Nat.card_Ioc,Nat.card_Ioc,show 2*2^i-2^i=2^i by omega,
        show 2*2^j-2^j=2^j by omega,nsmul_eq_mul,nsmul_eq_mul,mul_one,pow_add]
      push_cast
      rfl
    refine hh.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : i+j ≤ t-m)).trans ?_)
    exact le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 416))
      (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) t]))
  let g := i+j+m-t
  have hF : (2^g)^2 ≤ (2:ℕ)^j := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [g]; omega)
  have hlo : ((2^i:ℕ):ℝ)*((2^j:ℕ):ℝ)^2*(2^g)^2 ≤ Y := by
    apply le_trans _ hl
    push_cast
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [g]; omega)
  have hhi : Y*(2^g)^7 ≤ ((2^i:ℕ):ℝ)^3*((2^j:ℕ):ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
    push_cast
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [g]; omega)
  refine (flat_bound (by positivity) (by positivity) hF hlo hhi
    (fun u _ => ha u) (fun v _ => hb v)).trans ?_
  have he : 416*((2^i:ℕ):ℝ)*((2^j:ℕ):ℝ)/2^g = 416*2^(t-m) := by
    push_cast
    rw [div_eq_iff (by positivity),mul_assoc,mul_assoc,← pow_add,← pow_add,
      show i+j=t-m+g by dsimp [g]; omega]
  rw [he]
  gcongr
  dsimp [g]
  omega

private theorem blocks_sum (f : ℕ → ℝ) (u : ℕ) :
    ∑ p ∈ Ioc 1 (2^u), f p = ∑ i ∈ range u, ∑ p ∈ Ioc (2^i) (2*2^i), f p := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ,← ih,pow_succ',sum_Ioc_consecutive f
      (one_le_pow₀ (by decide)) (by omega)]

private theorem grid {u v t m : ℕ} {Y : ℝ} (hl : 2^(2*t) ≤ Y)
    (hu : Y ≤ 2^(2*t+2)) (h₁ : 4*u+5*v+7*m+2 ≤ 5*t) (h₂ : 2*u+v+2*m ≤ 2*t)
    {α β : ℕ → ℝ} (ha : ∀ p, |α p| ≤ 1) (hb : ∀ d, |β d| ≤ 1) :
    |∑ p ∈ Ioc 1 (2^u), ∑ d ∈ Ioc 1 (2^v), term Y α β p d| ≤
      (u:ℝ)*v*(416*2^(t-m)*((t:ℝ)+1)) := by
  rw [blocks_sum]
  let C := 416*2^(t-m)*((t:ℝ)+1)
  have he : (u:ℝ)*v*C = ∑ _i ∈ range u, ∑ _j ∈ range v, C := by
    rw [sum_const,sum_const,card_range,card_range,nsmul_eq_mul,nsmul_eq_mul,mul_assoc]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  simp_rw [blocks_sum (term Y α β _) v]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [mem_range] at hi hj
  exact rectangle hl hu (by omega) (by omega) ha hb

/-- Admissible rectangle of label exponents. Either side may play the
Cauchy–Schwarz variable, but the choice is fixed for the whole grid. -/
def admissible (t m u v : ℕ) : Prop :=
  (4*u+5*v+7*m+2 ≤ 5*t ∧ 2*u+v+2*m ≤ 2*t) ∨
  (4*v+5*u+7*m+2 ≤ 5*t ∧ 2*v+u+2*m ≤ 2*t)

private theorem grid_bound {u v t m : ℕ} {Y : ℝ} (hl : 2^(2*t) ≤ Y)
    (hu : Y ≤ 2^(2*t+2)) (h : admissible t m u v)
    {α β : ℕ → ℝ} (ha : ∀ p, |α p| ≤ 1) (hb : ∀ d, |β d| ≤ 1) :
    |∑ p ∈ Ioc 1 (2^u), ∑ d ∈ Icc 1 (2^v), term Y α β p d| ≤
      417*2^(t-m)*((t:ℝ)+1)^3 := by
  have hg : |∑ p ∈ Ioc 1 (2^u), ∑ d ∈ Ioc 1 (2^v), term Y α β p d| ≤
      (u:ℝ)*v*(416*2^(t-m)*((t:ℝ)+1)) := by
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact grid hl hu h₁ h₂ ha hb
    · have he (p d) : term Y α β p d = term Y β α d p := by
        unfold term
        rw [mul_comm (α p),mul_comm (p:ℝ)]
      simp_rw [he]
      rw [sum_comm,mul_comm (u:ℝ)]
      exact grid hl hu h₁ h₂ hb ha
  have hh : |∑ p ∈ Ioc 1 (2^u), term Y α β p 1| ≤ (2:ℝ)^(t-m) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => abs_term Y (ha p) (hb 1)).trans ?_)
    rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one]
    exact_mod_cast (Nat.sub_le (2^u) 1).trans
      (Nat.pow_le_pow_right (by decide) (by unfold admissible at h; omega : u ≤ t-m))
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
  have h₃ : (1:ℝ) ≤ ((t:ℝ)+1)^3 :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity :
      0 ≤ 416*2^(t-m)*((t:ℝ)+1))
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (2:ℝ)^(t-m))]

private theorem exponential {m t : ℕ} (hm : 800 ≤ m) (ht : t ≤ 10001*m) :
    834*(t+1)^8 ≤ 2^m := by
  have grow (q : ℕ) (hq : 100 ≤ q) : 100000000*(q+1) ≤ 2^q := by
    induction q,hq using Nat.le_induction with
    | base => norm_num
    | succ q _ ih => rw [pow_succ]; omega
  have he : 834*(t+1) ≤ 2^(m/8) := by
    refine le_trans ?_ (grow _ (by omega))
    omega
  calc
    _ ≤ 834^8*(t+1)^8 := Nat.mul_le_mul_right _ (by decide)
    _ = (834*(t+1))^8 := (mul_pow _ _ _).symm
    _ ≤ (2^(m/8))^8 := Nat.pow_le_pow_left he _
    _ ≤ 2^m := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A signed sawtooth sum over an arbitrary set of first coordinates and
all second coordinates up to the selected level, including the unit. -/
theorem dyadic_discrepancy {u v t m : ℕ} (hm : 800 ≤ m) (ht : t ≤ 10001*m)
    {Y : ℝ} (hl : 2^(2*t) ≤ Y) (hu : Y ≤ 2^(2*t+2)) (h : admissible t m u v)
    {P : Finset ℕ} (hp : ∀ p ∈ P, 1 < p ∧ p ≤ 2^u)
    {α β : ℕ → ℝ} (ha : ∀ p ∈ P, |α p| ≤ 1) (hb : ∀ d, |β d| ≤ 1) :
    2*(t:ℝ)^5 * |∑ p ∈ P, ∑ d ∈ Icc 1 (2^v),
      α p * β d * (Int.fract (Y/((p:ℝ)*d)) - 1/2)| ≤ 2^t := by
  let a := fun p => if p ∈ P then α p else 0
  have ha' (p : ℕ) : |a p| ≤ 1 := by
    by_cases h : p ∈ P
    · simpa only [a,if_pos h] using ha p h
    · simp [a,h]
  have he : (∑ p ∈ P, ∑ d ∈ Icc 1 (2^v), term Y α β p d) =
      ∑ p ∈ Ioc 1 (2^u), ∑ d ∈ Icc 1 (2^v), term Y a β p d := by
    calc
      _ = ∑ p ∈ P, ∑ d ∈ Icc 1 (2^v), term Y a β p d := by
        exact sum_congr rfl fun p hp => by simp [term,a,hp]
      _ = _ := sum_subset (fun p h => mem_Ioc.mpr (hp p h)) fun p _ h => by simp [term,a,h]
  have hs : 834*((t:ℝ)+1)^8 ≤ (2:ℝ)^m := by exact_mod_cast exponential hm ht
  change 2*(t:ℝ)^5 * |∑ p ∈ P, ∑ d ∈ Icc 1 (2^v), term Y α β p d| ≤ 2^t
  rw [he]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg t) (le_add_of_nonneg_right zero_le_one) 5)
    (by norm_num : (0:ℝ) ≤ 2)) (grid_bound hl hu h ha' hb) (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = 834*((t:ℝ)+1)^8*2^(t-m) := by ring
    _ ≤ (2:ℝ)^m*2^(t-m) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by
      rw [← pow_add,Nat.add_sub_of_le (by unfold admissible at h; omega : m ≤ t)]

end Legendre.Reciprocal
