import Legendre.Reciprocal

/-!
# Bilinear reciprocal phases on a hyperbolic strip

The two coefficients may be arbitrary and the moving product endpoints
are sharp. Cauchy–Schwarz removes the coefficient on the longer variable.
The two cutoff intervals for each pair of remaining labels intersect in
one interval, so a single second derivative estimate suffices. Summing
the inverse square roots of the label spacings on blocks of H labels
saves a factor √H over taking the maximum.
-/

open Finset
open scoped ComplexConjugate

namespace Legendre.Reciprocal

/-- The portion of a dyadic rectangle whose products lie in (a,b]. -/
def productBlock (U V a b : ℕ) :=
  ((Ioc U (2*U)) ×ˢ (Ioc V (2*V))).filter fun z => a < z.1*z.2 ∧ z.1*z.2 ≤ b

private theorem cauchy {s : Finset ℕ} {α : ℕ → ℂ} (ha : ∀ u ∈ s, ‖α u‖ ≤ 1)
    (F : ℕ → ℂ) :
    ‖∑ u ∈ s, α u * F u‖ ^ 2 ≤ s.card * ∑ u ∈ s, ‖F u‖ ^ 2 := by
  have hh : ‖∑ u ∈ s, α u * F u‖ ≤ ∑ u ∈ s, 1 * ‖F u‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ha u hu) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  simpa only [one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun u => ‖F u‖)

private theorem energy (s t : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ u ∈ s, ‖∑ v ∈ t, f u v‖ ^ 2) ≤
      ∑ v ∈ t, ∑ w ∈ t, ‖∑ u ∈ s, f u v * conj (f u w)‖ := by
  have he : (((∑ u ∈ s, ‖∑ v ∈ t, f u v‖ ^ 2):ℝ):ℂ) =
      ∑ v ∈ t, ∑ w ∈ t, ∑ u ∈ s, f u v * conj (f u w) := by
    rw [Complex.ofReal_sum]
    simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hn := congrArg norm he
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hn
  exact hn.trans_le ((norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _))

private noncomputable def invRoot (d : ℕ) : ℝ := 1 / Real.sqrt d

private theorem invRoot_sum (V : ℕ) :
    ∑ d ∈ Ioc 0 V, invRoot d ≤ 2 * Real.sqrt V := by
  induction V with
  | zero => simp
  | succ V ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    let p := Real.sqrt (V:ℝ)
    let q := Real.sqrt ((V+1:ℕ):ℝ)
    have hq : 0 < q := by unfold q; positivity
    have he : q ^ 2 = p ^ 2 + 1 := by
      unfold p q
      rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Nat.cast_succ]
    have hstep : 1/q ≤ 2*q - 2*p := by
      apply (div_le_iff₀ hq).mpr
      nlinarith only [he,sq_nonneg (q-p)]
    change _ + 1/q ≤ 2*q
    change _ ≤ 2*p at ih
    linarith only [ih,hstep]

private theorem gap_sum {H v : ℕ} {A : Finset ℕ} (hd : ∀ w ∈ A, w ≤ v+H) :
    ∑ w ∈ A, invRoot (w-v) ≤ 2 * Real.sqrt H := by
  let S := A.filter (fun w => v < w)
  have he : (∑ w ∈ A, invRoot (w-v)) = ∑ w ∈ S, invRoot (w-v) := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro w hw h
    have hh : w ≤ v := le_of_not_gt fun t => h (mem_filter.mpr ⟨hw,t⟩)
    simp [invRoot,Nat.sub_eq_zero_of_le hh]
  have hinj : Set.InjOn (· - v) (↑S : Set ℕ) := by
    intro w hw z hz h
    rw [mem_coe] at hw hz
    have h₁ := (mem_filter.mp hw).2
    have h₂ := (mem_filter.mp hz).2
    change w-v = z-v at h
    omega
  have hsub : S.image (· - v) ⊆ Ioc 0 H := by
    intro d hmem
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hmem
    obtain ⟨hi,h₁⟩ := mem_filter.mp hw
    have h₂ := hd _ hi
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  rw [he,← sum_image hinj]
  exact (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => by unfold invRoot; positivity)).trans (invRoot_sum H)

private noncomputable def col (a b : ℕ) (X : ℝ) (β : ℕ → ℂ) (u v : ℕ) :=
  if u ∈ Ioc (a/v) (b/v) then β v * e (X/((u:ℝ)*v)) else 0

private theorem phase_bounds {U V H v w : ℕ} (hU : 0 < U) (hV : 0 < V)
    (hv : v ∈ Ioc V (2*V)) (hw : w ∈ Ioc V (2*V)) (hlt : v < w) (hd : w ≤ v+H)
    {X : ℝ} (hx : 0 < X) :
    let T := X*H/(U*(V:ℝ)^2)
    let L := X * ((w-v:ℕ):ℝ) / ((U:ℝ)*v*w)
    0 < L ∧ Real.sqrt L ≤ Real.sqrt T ∧
      Real.sqrt T * Real.sqrt (w-v:ℕ) ≤ 2 * Real.sqrt H * Real.sqrt L := by
  intro T L
  obtain ⟨hlv,huv⟩ := mem_Ioc.mp hv
  obtain ⟨hlw,huw⟩ := mem_Ioc.mp hw
  have v0 : (0:ℝ) < v := by exact_mod_cast hV.trans hlv
  have w0 : (0:ℝ) < w := by exact_mod_cast hV.trans hlw
  have d0 : (0:ℝ) < ((w-v:ℕ):ℝ) := by exact_mod_cast (show 0 < w-v by omega)
  have V0 : (0:ℝ) < V := by exact_mod_cast hV
  have U0 : (0:ℝ) < U := by exact_mod_cast hU
  have H0 : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hl : 0 < L := by dsimp [L]; positivity
  have ht : 0 < T := by dsimp [T]; positivity
  have h₁ : ((w-v:ℕ):ℝ) * ((V:ℝ)*V) ≤ H*(v*w:ℝ) := by
    exact_mod_cast Nat.mul_le_mul (by omega : w-v ≤ H) (Nat.mul_le_mul hlv.le hlw.le)
  have h₂ : (v:ℝ)*w ≤ 4*V*V := by
    exact_mod_cast ((Nat.mul_le_mul huv huw).trans_eq (show 2*V*(2*V) = 4*V*V by ring))
  refine ⟨hl,Real.sqrt_le_sqrt ?_,?_⟩
  · dsimp [L,T]
    field_simp
    linarith only [h₁]
  · rw [← Real.sqrt_mul ht.le,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,Real.sq_sqrt hl.le,Real.sq_sqrt H0.le]
    dsimp [L,T]
    field_simp
    linarith only [h₂]

private theorem phase_id {U u v w : ℕ} (hU : 0 < U) (hu : 0 < u) (hv : 0 < v) (hw : v < w)
    (X : ℝ) :
    e (X/((u:ℝ)*v)) * conj (e (X/((u:ℝ)*w))) =
      e ((X*((w-v:ℕ):ℝ)/((U:ℝ)*v*w))*U/u) := by
  rw [← e_neg,← e_add,Nat.cast_sub hw.le]
  congr 1
  have w0 := hv.trans hw
  field_simp
  ring

private noncomputable def corr (s : Finset ℕ) (f : ℕ → ℕ → ℂ) (v w : ℕ) :=
  ‖∑ u ∈ s, f u v * conj (f u w)‖

private theorem corr_swap (s : Finset ℕ) (f : ℕ → ℕ → ℂ) (v w : ℕ) :
    corr s f v w = corr s f w v := by
  unfold corr
  rw [← Complex.norm_conj,map_sum]
  simp only [map_mul,starRingEnd_self_apply,mul_comm]

private theorem offdiag {U V H v w : ℕ} (a b : ℕ) (hU : 0 < U) (hV : 0 < V)
    (hv : v ∈ Ioc V (2*V)) (hw : w ∈ Ioc V (2*V)) (hlt : v < w) (hdist : w ≤ v+H)
    {X : ℝ} (hx : 0 < X) {β : ℕ → ℂ} (hb : ∀ i ∈ Ioc V (2*V), ‖β i‖ ≤ 1) :
    let T := X*H/(U*(V:ℝ)^2)
    corr (Ioc U (2*U)) (col a b X β) v w ≤
      32 * (Real.sqrt T + (2*U*Real.sqrt H/Real.sqrt T) * invRoot (w-v)) := by
  intro T
  have hH : 0 < H := by omega
  have ht : 0 < T := by unfold T; positivity
  let L := X * ((w-v:ℕ):ℝ) / ((U:ℝ)*v*w)
  let lo := max U (max (a/v) (a/w))
  let hi := min (2*U) (min (b/v) (b/w))
  let f := col a b X β
  have he : (∑ u ∈ Ioc U (2*U), f u v * conj (f u w)) =
      (β v * conj (β w)) * ∑ u ∈ Ioc lo hi, e (L * U / u) := by
    unfold lo hi
    rw [← Ioc_inter_Ioc,← Ioc_inter_Ioc,← filter_mem_eq_inter,mul_sum,sum_filter]
    refine sum_congr rfl fun u hu => ?_
    have hpu := hU.trans (mem_Ioc.mp hu).1
    have hpv := hV.trans (mem_Ioc.mp hv).1
    by_cases h₁ : u ∈ Ioc (a/v) (b/v)
    · by_cases h₂ : u ∈ Ioc (a/w) (b/w)
      · rw [if_pos (mem_inter.mpr ⟨h₁,h₂⟩)]
        dsimp [f,col]
        rw [if_pos h₁,if_pos h₂,map_mul,← phase_id hU hpu hpv hlt X]
        ring
      · simp [f,col,h₂]
    · simp [f,col,h₁]
  obtain ⟨hl,hu,hd⟩ := phase_bounds hU hV hv hw hlt hdist hx
  have h₁ := second_derivative hU (show U ≤ lo from le_max_left _ _)
    (show hi ≤ 2*U from min_le_left _ _) hl
  have h₂ : (U:ℝ) / Real.sqrt L ≤ (2*U*Real.sqrt H/Real.sqrt T) * invRoot (w-v) := by
    have d0 : 0 < w-v := by omega
    have hL : 0 < L := hl
    unfold invRoot
    field_simp
    change Real.sqrt T * _ ≤ 2 * Real.sqrt H * Real.sqrt L at hd
    linarith only [hd]
  unfold corr
  rw [he,norm_mul,norm_mul,Complex.norm_conj]
  have hβ : ‖β v‖ * ‖β w‖ ≤ 1 := mul_le_one₀ (hb v hv) (norm_nonneg _) (hb w hw)
  exact (mul_le_of_le_one_left (norm_nonneg _) hβ).trans
    (h₁.trans (mul_le_mul_of_nonneg_left (add_le_add hu h₂) (by norm_num)))

private theorem diag {U v : ℕ} (a b : ℕ) (X : ℝ) {β : ℕ → ℂ} (hb : ‖β v‖ ≤ 1) :
    corr (Ioc U (2*U)) (col a b X β) v v ≤ U := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _u ∈ Ioc U (2*U), (1:ℝ) := by
      refine sum_le_sum fun u _ => ?_
      rw [norm_mul,Complex.norm_conj]
      have h : ‖col a b X β u v‖ ≤ 1 := by
        unfold col
        split
        · rw [norm_mul,norm_e,mul_one]; exact hb
        · simp
      exact mul_le_one₀ h (norm_nonneg _) h
    _ = _ := by rw [sum_const,Nat.card_Ioc,show 2*U-U=U by omega,nsmul_eq_mul,mul_one]

private theorem total {U V H : ℕ} (a b : ℕ) (hU : 0 < U) (hV : 0 < V) (hH : 0 < H)
    {X : ℝ} (hx : 0 < X) {β : ℕ → ℂ} (hb : ∀ i ∈ Ioc V (2*V), ‖β i‖ ≤ 1)
    {S : Finset ℕ} (hsub : S ⊆ Ioc V (2*V)) (hc : S.card ≤ H)
    (hdist : ∀ v ∈ S, ∀ w ∈ S, w ≤ v+H) :
    let T := X*H/(U*(V:ℝ)^2)
    (∑ v ∈ S, ∑ w ∈ S, corr (Ioc U (2*U)) (col a b X β) v w) ≤
      S.card * (U + 32*H*(Real.sqrt T + 8*U/Real.sqrt T)) := by
  intro T
  have ht : 0 < T := by unfold T; positivity
  let B := 2*U*Real.sqrt H/Real.sqrt T
  have hs : (∑ v ∈ S, ∑ w ∈ S, invRoot (w-v)) ≤ S.card*(2*Real.sqrt H) := by
    refine (sum_le_sum (fun v hv => gap_sum (hdist v hv))).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  have hr : (∑ v ∈ S, ∑ w ∈ S, invRoot (v-w)) ≤ S.card*(2*Real.sqrt H) := by
    rw [sum_comm]
    exact hs
  have hd : (∑ v ∈ S, ∑ w ∈ S, if v = w then (U:ℝ) else 0) = S.card*(U:ℝ) := by
    calc
      _ = ∑ _v ∈ S, (U:ℝ) := by
        refine sum_congr rfl fun v hv => ?_
        rw [sum_ite_eq,if_pos hv]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ ∑ v ∈ S, ∑ w ∈ S, ((if v = w then (U:ℝ) else 0) +
        32*(Real.sqrt T + B*(invRoot (w-v) + invRoot (v-w)))) := by
      refine sum_le_sum fun v hv => sum_le_sum fun w hw => ?_
      rcases lt_trichotomy v w with h|h|h
      · rw [if_neg h.ne,zero_add,Nat.sub_eq_zero_of_le h.le,
          show invRoot 0 = 0 by simp [invRoot],add_zero]
        exact offdiag a b hU hV (hsub hv) (hsub hw) h (hdist v hv w hw) hx hb
      · subst w
        rw [if_pos rfl]
        exact (diag a b X (hb v (hsub hv))).trans (le_add_of_nonneg_right
          (by unfold B invRoot; positivity))
      · rw [if_neg h.ne',zero_add,Nat.sub_eq_zero_of_le h.le,
          show invRoot 0 = 0 by simp [invRoot],zero_add,corr_swap]
        exact offdiag a b hU hV (hsub hw) (hsub hv) h (hdist w hw v hv) hx hb
    _ ≤ S.card*(U:ℝ) + 32*(S.card*(H*Real.sqrt T) + B*(S.card*(2*Real.sqrt H) + S.card*(2*Real.sqrt H))) := by
      simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hd]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (by gcongr) (mul_le_mul_of_nonneg_left (add_le_add hs hr)
          (by unfold B; positivity))) (by norm_num))
    _ = _ := by
      unfold B
      have hh := Real.sq_sqrt (Nat.cast_nonneg H)
      field_simp
      ring_nf
      rw [hh]

private theorem fiber {V H : ℕ} (hH : 0 < H) (j : ℕ) :
    let S := (Ioc V (2*V)).filter (fun v => (v-V-1)/H = j)
    S.card ≤ H ∧ ∀ v ∈ S, ∀ w ∈ S, w ≤ v+H := by
  intro S
  have hs : S ⊆ Ioc (V+j*H) (V+j*H+H) := by
    intro v hv
    obtain ⟨hl,he⟩ := mem_filter.mp hv
    have hh := (mem_Ioc.mp hl).1
    have hu := Nat.lt_div_mul_add (a:=v-V-1) hH
    have hd := Nat.div_mul_le_self (v-V-1) H
    rw [he] at hu hd
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  constructor
  · exact (card_le_card hs).trans_eq (by rw [Nat.card_Ioc]; omega)
  · intro v hv w hw
    have h₁ := (mem_Ioc.mp (hs hv)).1
    have h₂ := (mem_Ioc.mp (hs hw)).2
    omega

/-- Blocked bilinear bound. The free block length H lets us keep the
oscillation on the short diagonal in the second-derivative range.
Coefficients and sharp product cutoffs are uniform. -/
theorem bilinear {U V H : ℕ} (a b : ℕ) (hU : 0 < U) (hV : 0 < V)
    (hH : 0 < H) (hh : H ≤ V) {X : ℝ} (hx : 0 < X) {α β : ℕ → ℂ}
    (ha : ∀ u ∈ Ioc U (2*U), ‖α u‖ ≤ 1) (hb : ∀ v ∈ Ioc V (2*V), ‖β v‖ ≤ 1) :
    let T := X*H/(U*(V:ℝ)^2)
    H*‖∑ z ∈ productBlock U V a b, α z.1 * β z.2 * e (X/((z.1:ℝ)*z.2))‖ ^ 2 ≤
      2*(U:ℝ)*(V:ℝ)^2*( U + 32*H*(Real.sqrt T + 8*U/Real.sqrt T)) := by
  intro T
  let s := Ioc U (2*U)
  let t := Ioc V (2*V)
  let f := col a b X β
  let g := fun v : ℕ => (v-V-1)/H
  let J := range (V/H+1)
  let S := fun j => t.filter (fun v => g v = j)
  let F := fun j => ∑ u ∈ s, α u * ∑ v ∈ S j, f u v
  let C := (U:ℝ) + 32*H*(Real.sqrt T + 8*U/Real.sqrt T)
  have hc : s.card = U := by unfold s; rw [Nat.card_Ioc]; omega
  have hm : ∀ v ∈ t, g v ∈ J := by
    intro v hv
    have h := (mem_Ioc.mp hv).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : v-V-1 ≤ V)))
  have ht : ∑ j ∈ J, ((S j).card:ℝ) = V := by
    have ht' : ∑ j ∈ J, (S j).card = V := by
      exact (card_eq_sum_card_fiberwise (s:=t) (f:=g) (t:=J) (fun _ hv => hm _ hv)).symm.trans
        (by unfold t; rw [Nat.card_Ioc]; omega)
    exact_mod_cast ht'
  have hj : (H:ℝ)*J.card ≤ 2*V := by
    suffices H*J.card ≤ 2*V by exact_mod_cast this
    unfold J
    rw [card_range,mul_comm,add_mul,one_mul]
    have := Nat.div_mul_le_self V H
    omega
  have he : (∑ z ∈ productBlock U V a b, α z.1 * β z.2 * e (X/((z.1:ℝ)*z.2))) =
      ∑ j ∈ J, (1:ℂ)* F j := by
    simp only [one_mul,F]
    rw [productBlock,sum_filter,sum_product,sum_comm (s:=J)]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sum,show (∑ j ∈ J, ∑ v ∈ S j, f u v) = ∑ v ∈ t, f u v from
      sum_fiberwise_of_maps_to hm (f u),mul_sum]
    refine sum_congr rfl fun v hv => ?_
    have h := hV.trans (mem_Ioc.mp hv).1
    have hcut : u ∈ Ioc (a/v) (b/v) ↔ a < u*v ∧ u*v ≤ b := by
      rw [mem_Ioc,Nat.div_lt_iff_lt_mul h,Nat.le_div_iff_mul_le h]
    by_cases hmem : u ∈ Ioc (a/v) (b/v)
    · rw [if_pos (hcut.mp hmem),mul_assoc]
      simp only [f,col,if_pos hmem]
    · rw [if_neg (mt hcut.mpr hmem)]
      simp only [f,col,if_neg hmem,mul_zero]
  have hsum : ∑ j ∈ J, ‖F j‖ ^ 2 ≤ (U:ℝ)*(V*C) := by
    rw [← ht,sum_mul,mul_sum]
    refine sum_le_sum fun j _ => ?_
    obtain ⟨hcard,hdist⟩ := fiber (V:=V) hH j
    refine (cauchy ha (fun u => ∑ v ∈ S j, f u v)).trans ?_
    rw [hc]
    exact mul_le_mul_of_nonneg_left ((energy s (S j) f).trans
      (total a b hU hV hH hx hb (filter_subset _ _) hcard hdist)) (Nat.cast_nonneg _)
  rw [he]
  refine (mul_le_mul_of_nonneg_left (cauchy (s:=J) (α:=fun _ => 1) (by simp) F)
    (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul hj hsum (by positivity) (by positivity)).trans_eq ?_
  unfold C
  ring

end Legendre.Reciprocal
