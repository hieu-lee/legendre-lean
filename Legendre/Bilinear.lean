import Legendre.Collision
import Legendre.PeriodicBand

/-!
# Coherent reciprocal-frequency cancellation

Group the frequency and second-variable labels (h,v) by h/v **before**
applying Cauchy. Fine labels have width 1/(4V²), so a collision means
equal rational ratios. A coarse bin joins F² fine labels. On distinct
ratios in one bin the first- and second-derivative bounds both save F²
after differencing, even with arbitrary translations periodic in the
first variable. Fourier completion is applied to the correlations, not
to the original sum, so its square-root price enters the upper scale.
-/

open Finset
open scoped ComplexConjugate

namespace Legendre.Reciprocal

private def fine (V : ℕ) (z : ℕ × ℕ) := 4*V^2*z.1/z.2

private theorem close {V D : ℕ} (hD : 0 < D) {z w : ℕ × ℕ}
    (hv : 0 < z.2) (hw : 0 < w.2)
    (he : fine V z / D = fine V w / D) (hlt : w.1*z.2 < z.1*w.2) :
    4*V^2*(z.1*w.2-w.1*z.2) < D*z.2*w.2 := by
  unfold fine at he
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul] at he
  have ha := Nat.lt_div_mul_add (a:=4*V^2*z.1) (Nat.mul_pos hv hD)
  rw [he] at ha
  have hb := Nat.div_mul_le_self (4*V^2*w.1) (w.2*D)
  have hc := Nat.sub_add_cancel hlt.le
  linarith only [Nat.mul_lt_mul_of_pos_right ha hw,Nat.mul_le_mul_right z.2 hb,
    congrArg (fun x : ℕ => 4*V^2*x) hc]

private theorem coincident {V : ℕ} {z w : ℕ × ℕ}
    (hv : z.2 ∈ Ioc V (2*V)) (hw : w.2 ∈ Ioc V (2*V)) (he : fine V z = fine V w) :
    z.1*w.2 = w.1*z.2 := by
  have hn {a b : ℕ × ℕ} (ha : a.2 ∈ Ioc V (2*V)) (hb : b.2 ∈ Ioc V (2*V))
      (he : fine V a = fine V b) (hlt : b.1*a.2 < a.1*b.2) : False := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hb
    have hc := close (D:=1) (by decide) (Nat.zero_lt_of_lt hl)
      (Nat.zero_lt_of_lt h₁) (by simpa using he) hlt
    have hd : 1 ≤ a.1*b.2-b.1*a.2 := by omega
    linarith only [hc,Nat.mul_le_mul hu h₂,Nat.mul_le_mul_left (4*V^2) hd]
  exact le_antisymm (le_of_not_gt (hn hv hw he)) (le_of_not_gt (hn hw hv he.symm))

private def multiplicity (S : Finset (ℕ × ℕ)) (z : ℕ × ℕ) :=
  (S.filter (fun w => z.1*w.2 = w.1*z.2)).card

private theorem packing {V D j : ℕ} (hD : 0 < D) {B S : Finset (ℕ × ℕ)}
    (hB : B ⊆ S) (hv : ∀ z ∈ B, z.2 ∈ Ioc V (2*V))
    (he : ∀ z ∈ B, fine V z / D = j) :
    (B.card:ℝ)^2 ≤ D * ∑ z ∈ B, (multiplicity S z : ℝ) := by
  let T := Ico (j*D) (j*D+D)
  let m := fun i => (B.filter fun z => fine V z = i).card
  have hmap : ∀ z ∈ B, fine V z ∈ T := by
    intro z hz
    unfold T
    rw [← he z hz]
    exact mem_Ico.mpr ⟨Nat.div_mul_le_self _ _,Nat.lt_div_mul_add hD⟩
  have hc : B.card = ∑ i ∈ T, m i := card_eq_sum_card_fiberwise
    (f:=fine V) (s:=B) (t:=T) hmap
  have hs : (∑ i ∈ T, (m i:ℝ)^2) = ∑ z ∈ B, (m (fine V z) : ℝ) := by
    rw [← sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun i _ => ?_
    rw [show (m i:ℝ)^2 = ∑ _z ∈ B with fine V _z = i, (m i:ℝ) by
      rw [sum_const,nsmul_eq_mul,sq]]
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => (m i:ℝ))
  have ht : T.card = D := by rw [Nat.card_Ico]; omega
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,ht,hs] at hcs
  rw [hc,Nat.cast_sum]
  refine hcs.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => ?_) (by positivity))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  obtain ⟨hw,hwz⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hB hw,coincident (hv z hz) (hv w hw) hwz.symm⟩

private theorem cauchy {s : Finset ℕ} {α : ℕ → ℂ}
    (ha : (∑ u ∈ s, ‖α u‖^2) ≤ (s.card:ℝ)) (F : ℕ → ℂ) :
    ‖∑ u ∈ s, α u * F u‖ ^ 2 ≤ s.card * ∑ u ∈ s, ‖F u‖ ^ 2 := by
  have hh : ‖∑ u ∈ s, α u * F u‖ ≤ ∑ u ∈ s, ‖α u‖ * ‖F u‖ :=
    (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
    ((sum_mul_sq_le_sq_mul_sq s (fun u => ‖α u‖) (fun u => ‖F u‖)).trans
      (mul_le_mul_of_nonneg_right ha (by positivity)))

private theorem energy {ι : Type*} (s : Finset ℕ) (t : Finset ι) (f : ℕ → ι → ℂ) :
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

private noncomputable def corr {ι : Type*} (s : Finset ℕ) (f : ℕ → ι → ℂ) (v w : ι) :=
  ‖∑ u ∈ s, f u v * conj (f u w)‖

private theorem corr_swap {ι : Type*} (s : Finset ℕ) (f : ℕ → ι → ℂ) (v w : ι) :
    corr s f v w = corr s f w v := by
  unfold corr
  rw [← Complex.norm_conj,map_sum]
  simp only [map_mul,starRingEnd_self_apply,mul_comm]


private noncomputable def modulation (θ : ℕ → ℕ → ℝ)
    (z : ℕ × ℕ) (i : ℕ) := e (z.1 * θ i z.2)

private noncomputable def joint (q : ℕ) (θ : ℕ → ℕ → ℝ) (Y : ℝ) (A B : ℕ × ℕ → ℕ) (β : ℕ × ℕ → ℂ)
    (u : ℕ) (z : ℕ × ℕ) :=
  if u ∈ Ioc (A z) (B z) then β z * (modulation θ z (u%q) * e (z.1 * (Y/((u:ℝ)*z.2)))) else 0

private theorem scale {U V F q : ℕ} (hU : 0 < U) (hV : 0 < V) (hF : 0 < F)
    {Y : ℝ} (hlo : 4*(U:ℝ)*V^2*F^2 ≤ Y) (hhi : 64*Y*q*F^6 ≤ (U:ℝ)^3*V^2)
    {z w : ℕ × ℕ} (hv : z.2 ∈ Ioc V (2*V)) (hw : w.2 ∈ Ioc V (2*V))
    (he : fine V z / F^2 = fine V w / F^2) (hlt : w.1*z.2 < z.1*w.2) :
    let L := Y * ((z.1*w.2-w.1*z.2:ℕ):ℝ) / ((U:ℝ)*z.2*w.2)
    (F:ℝ)^2 ≤ L ∧ 256*q*L*(F:ℝ)^4 ≤ (U:ℝ)^2 := by
  intro L
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hv
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hw
  have v0 := hV.trans hl
  have w0 := hV.trans h₁
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hlo
  let d := z.1*w.2-w.1*z.2
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by unfold d; omega)
  have hc : 4*(V:ℝ)^2*d ≤ (F:ℝ)^2*z.2*w.2 := by
    exact_mod_cast (close (pow_pos hF 2) v0 w0 he hlt).le
  have hvw : (z.2:ℝ)*w.2 ≤ 4*(V:ℝ)^2 := by
    exact_mod_cast ((Nat.mul_le_mul hu h₂).trans_eq (show 2*V*(2*V) = 4*V^2 by ring))
  constructor
  · unfold L
    have hl := mul_le_mul hlo hd (by norm_num) hY.le
    field_simp
    linarith only [hl,mul_le_mul_of_nonneg_left hvw (by positivity : 0 ≤ (U:ℝ)*F^2)]
  · unfold L
    field_simp
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (V:ℝ)^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ Y*q*F^4),
      mul_le_mul_of_nonneg_right hhi (by positivity : 0 ≤ (z.2:ℝ)*w.2)]

private theorem offdiag (θ : ℕ → ℕ → ℝ) {U V F q : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V) (hF : 0 < F)
    {Y : ℝ} (hlo : 4*(U:ℝ)*V^2*F^2 ≤ Y) (hhi : 64*Y*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U)
    {z w : ℕ × ℕ} (hv : z.2 ∈ Ioc V (2*V)) (hw : w.2 ∈ Ioc V (2*V))
    (he : fine V z / F^2 = fine V w / F^2) (hlt : w.1*z.2 < z.1*w.2)
    {β : ℕ × ℕ → ℂ} (hz : ‖β z‖ ≤ 1) (hw' : ‖β w‖ ≤ 1) (A B : ℕ × ℕ → ℕ) :
    corr (Ioc U (2*U)) (joint q θ Y A B β) z w ≤ 48*U/(F:ℝ)^2 := by
  let L := Y * ((z.1*w.2-w.1*z.2:ℕ):ℝ) / ((U:ℝ)*z.2*w.2)
  let lo := max U (max (A z) (A w))
  let hi := min (2*U) (min (B z) (B w))
  let f := joint q θ Y A B β
  let W := fun i => modulation θ z i * conj (modulation θ w i)
  have hc : (∑ u ∈ Ioc U (2*U), f u z * conj (f u w)) =
      (β z * conj (β w)) * ∑ u ∈ Ioc lo hi, W (u%q) * e (L * U / u) := by
    unfold lo hi
    rw [← Ioc_inter_Ioc,← Ioc_inter_Ioc,← filter_mem_eq_inter,mul_sum,sum_filter]
    refine sum_congr rfl fun u hu => ?_
    have hpu := hU.trans (mem_Ioc.mp hu).1
    have hpv := hV.trans (mem_Ioc.mp hv).1
    have hpw := hV.trans (mem_Ioc.mp hw).1
    by_cases h₁ : u ∈ Ioc (A z) (B z)
    · by_cases h₂ : u ∈ Ioc (A w) (B w)
      · rw [ite_eq_left (mem_inter.mpr ⟨h₁,h₂⟩)]
        dsimp [f,joint]
        unfold W
        rw [ite_eq_left h₁,ite_eq_left h₂,map_mul,map_mul,mul_mul_mul_comm,
          mul_mul_mul_comm (modulation θ z _),← e_neg,← e_add]
        congr 3
        unfold L
        rw [Nat.cast_sub hlt.le,Nat.cast_mul,Nat.cast_mul]
        field_simp
        ring
      · simp [f,joint,h₂]
    · simp [f,joint,h₁]
  obtain ⟨hl,hu⟩ := scale hU hV hF hlo hhi hv hw he hlt
  have h₁ := periodic_band hq hU hF (show U ≤ lo from le_max_left _ _)
    (show hi ≤ 2*U from min_le_left _ _) hl hu hsize W
    (fun i => by simp [W,modulation])
  unfold corr
  rw [hc,norm_mul,norm_mul,Complex.norm_conj]
  have hβ : ‖β z‖ * ‖β w‖ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg _) hz).trans hw'
  exact (mul_le_of_le_one_left (norm_nonneg _) hβ).trans h₁

private theorem total (θ : ℕ → ℕ → ℝ) {U V F j q : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V) (hF : 0 < F)
    {Y : ℝ} (hlo : 4*(U:ℝ)*V^2*F^2 ≤ Y) (hhi : 64*Y*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U)
    {T S : Finset (ℕ × ℕ)} (hT : T ⊆ S) (hv : ∀ z ∈ T, z.2 ∈ Ioc V (2*V))
    (he : ∀ z ∈ T, fine V z / F^2 = j) {β : ℕ × ℕ → ℂ}
    (hb : ∀ z ∈ T, ‖β z‖ ≤ 1) (A B : ℕ × ℕ → ℕ) :
    let f := joint q θ Y A B β
    (∑ z ∈ T, ∑ w ∈ T, corr (Ioc U (2*U)) f z w) ≤
      49 * U * ∑ z ∈ T, (multiplicity S z : ℝ) := by
  intro f
  let C := 48*U/(F:ℝ)^2
  have hc : 0 ≤ C := by unfold C; positivity
  have hdiag (z : ℕ × ℕ) (hz : z ∈ T) (u : ℕ) : ‖f u z‖ ≤ 1 := by
    unfold f joint
    split
    · simp only [modulation,norm_mul,norm_e,mul_one]; exact hb z hz
    · simp
  have hrow (z : ℕ × ℕ) (hz : z ∈ T) :
      ∑ w ∈ T, corr (Ioc U (2*U)) f z w ≤
        (multiplicity S z:ℝ)*U + T.card*C := by
    let r := fun w : ℕ × ℕ => z.1*w.2 = w.1*z.2
    rw [← sum_filter_add_sum_filter_not T r]
    apply add_le_add
    · refine (sum_le_sum (g:=fun _ => (U:ℝ)) fun w hw => ?_).trans ?_
      · refine (norm_sum_le _ _).trans ?_
        refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun u _ => ?_).trans_eq ?_
        · rw [norm_mul,Complex.norm_conj]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hdiag z hz u)).trans (hdiag w (mem_filter.mp hw).1 u)
        · rw [sum_const,Nat.card_Ioc,show 2*U-U=U by omega,nsmul_eq_mul,mul_one]
      · rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          (card_le_card (filter_subset_filter r hT))) (by positivity)
    · refine (sum_le_sum (g:=fun _ => C) fun w hw => ?_).trans ?_
      · obtain ⟨hw,hne⟩ := mem_filter.mp hw
        have h := (he z hz).trans (he w hw).symm
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · rw [corr_swap]
          exact offdiag θ hq hU hV hF hlo hhi hsize (hv w hw) (hv z hz) h.symm hlt (hb w hw) (hb z hz) A B
        · exact offdiag θ hq hU hV hF hlo hhi hsize (hv z hz) (hv w hw) h hlt (hb z hz) (hb w hw) A B
      · rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hc
  refine (sum_le_sum hrow).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul]
  have hp := packing (pow_pos hF 2) hT hv he
  rw [Nat.cast_pow] at hp
  have hm := mul_le_mul_of_nonneg_right hp hc
  have hfc : (F:ℝ)^2*C = 48*U := by unfold C; field_simp
  rw [mul_right_comm _ _ C,hfc] at hm
  linarith only [hm]

/-- Simultaneous denominator/frequency sum. The sharp interval in the
first variable is allowed to depend on both labels. -/
private theorem coherent_norm (θ : ℕ → ℕ → ℝ) {U V F H q : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V) (hF : 0 < F)
    (hH : 0 < H) {C : ℝ} (hc : 0 ≤ C) (hc₂ : harmonic H ≤ C^2) (hf : F^2 ≤ V*H) {Y : ℝ} (hlo : 4*(U:ℝ)*V^2*F^2 ≤ Y)
    (hhi : 64*Y*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U) {α : ℕ → ℂ} {β : ℕ × ℕ → ℂ}
    (ha : (∑ u ∈ Ioc U (2*U), ‖α u‖^2) ≤ (U:ℝ))
    (hb : ∀ z ∈ (Icc 1 H) ×ˢ (Ioc V (2*V)), ‖β z‖ ≤ 1) (A B : ℕ × ℕ → ℕ) :
    ‖∑ u ∈ Ioc U (2*U), α u * ∑ z ∈ (Icc 1 H) ×ˢ (Ioc V (2*V)),
      if u ∈ Ioc (A z) (B z) then β z * (e (z.1*θ (u%q) z.2) * e (z.1 * (Y/((u:ℝ)*z.2)))) else 0‖ ≤
      32*U*V*H/(F:ℝ)*C := by
  let s := Ioc U (2*U)
  let S := (Icc 1 H) ×ˢ (Ioc V (2*V))
  let f := joint q θ Y A B β
  let g := fun z => fine V z / F^2
  let J := range (4*V*H/F^2+1)
  let T := fun j => S.filter (fun z => g z = j)
  let W := fun j => ∑ u ∈ s, α u * ∑ z ∈ T j, f u z
  have hc : s.card = U := by unfold s; rw [Nat.card_Ioc]; omega
  have hm : ∀ z ∈ S, g z ∈ J := by
    intro z hz
    obtain ⟨hh,hv⟩ := mem_product.mp hz
    have hl := (mem_Ioc.mp hv).1
    have hu := (mem_Icc.mp hh).2
    have hx : fine V z ≤ 4*V*H := by
      unfold fine
      refine (Nat.div_le_div_left hl.le hV).trans ?_
      rw [show 4*V^2*z.1 = 4*V*z.1*V by ring,Nat.mul_div_cancel _ hV]
      exact Nat.mul_le_mul_left _ hu
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx))
  have hj : (F:ℝ)^2*J.card ≤ 5*V*H := by
    suffices F^2*J.card ≤ 5*V*H by exact_mod_cast this
    unfold J
    rw [card_range,mul_comm,add_mul,one_mul]
    linarith only [Nat.div_mul_le_self (4*V*H) (F^2),hf]
  have hw : (∑ u ∈ s, α u * ∑ z ∈ S, f u z) = ∑ j ∈ J, (1:ℂ)*W j := by
    simp only [one_mul,W]
    rw [sum_comm (s:=J)]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sum,show (∑ j ∈ J, ∑ z ∈ T j, f u z) = ∑ z ∈ S, f u z from
      sum_fiberwise_of_maps_to hm (f u)]
  have hs : ∑ j ∈ J, ‖W j‖ ^ 2 ≤ (U:ℝ)*(49*U*(4*H*V*harmonic H)) := by
    have hx : (∑ j ∈ J, ∑ z ∈ T j, (multiplicity S z:ℝ)) ≤ 4*H*V*harmonic H :=
      (sum_fiberwise_of_maps_to hm (fun z => (multiplicity S z : ℝ))).trans_le
        (bin_collision (H:=H) (V:=V))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity))
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun j _ => ?_
    refine (cauchy (s:=s) (α:=α) (by rwa [hc]) (fun u => ∑ z ∈ T j, f u z)).trans ?_
    rw [hc]
    exact mul_le_mul_of_nonneg_left ((energy s (T j) f).trans
      (total θ (j:=j) hq hU hV hF hlo hhi hsize (filter_subset _ _)
        (fun z hz => (mem_product.mp (mem_filter.mp hz).1).2)
        (fun z hz => (mem_filter.mp hz).2)
        (fun z hz => hb z (mem_filter.mp hz).1) A B)) (by positivity)
  have h₀ := zero_le_one.trans (harmonic_one hH)
  change ‖∑ u ∈ s, α u * ∑ z ∈ S, f u z‖ ≤ _
  rw [hw,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have hcs := cauchy (s:=J) (α:=fun _ => (1:ℂ)) (by simp) W
  refine (mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_left hs (by positivity))) (by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans ?_
  have hhh : 980*harmonic H ≤ 1024*C^2 := by linarith only [hc₂,h₀]
  linarith only [mul_le_mul_of_nonneg_right hhh (by positivity : 0 ≤ ((U:ℝ)*V*H)^2)]

private theorem unit_sq {U : ℕ} {α : ℕ → ℂ}
    (ha : ∀ u ∈ Ioc U (2*U), ‖α u‖ ≤ 1) :
    (∑ u ∈ Ioc U (2*U), ‖α u‖^2) ≤ (U:ℝ) := by
  refine (sum_le_sum fun u hu => pow_le_pow_left₀ (norm_nonneg _) (ha u hu) 2).trans_eq ?_
  rw [sum_const,Nat.card_Ioc,show 2*U-U=U by omega,nsmul_eq_mul,one_pow,mul_one]


theorem coherent (θ : ℕ → ℕ → ℝ) {U V F H q : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V) (hF : 0 < F)
    (hH : 0 < H) {C : ℝ} (hc : 0 ≤ C) (hc₂ : harmonic H ≤ C^2) (hf : F^2 ≤ V*H) {Y : ℝ} (hlo : 4*(U:ℝ)*V^2*F^2 ≤ Y)
    (hhi : 64*Y*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U) {α : ℕ → ℂ} {β : ℕ × ℕ → ℂ}
    (ha : ∀ u ∈ Ioc U (2*U), ‖α u‖ ≤ 1)
    (hb : ∀ z ∈ (Icc 1 H) ×ˢ (Ioc V (2*V)), ‖β z‖ ≤ 1) (A B : ℕ × ℕ → ℕ) :
    ‖∑ u ∈ Ioc U (2*U), α u * ∑ z ∈ (Icc 1 H) ×ˢ (Ioc V (2*V)),
      if u ∈ Ioc (A z) (B z) then β z * (e (z.1*θ (u%q) z.2) * e (z.1 * (Y/((u:ℝ)*z.2)))) else 0‖ ≤
      32*U*V*H/(F:ℝ)*C :=
  coherent_norm θ hq hU hV hF hH hc hc₂ hf hlo hhi hsize (unit_sq ha) hb A B

theorem mean_wave_norm (θ : ℕ → ℕ → ℝ) {U V F H q : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V) (hF : 0 < F)
    (hH : 0 < H) {C : ℝ} (hc : 0 ≤ C) (hc₂ : harmonic H ≤ C^2) (hf : F^2 ≤ V*H) {Y : ℝ} (hlo : 4*(U:ℝ)*V^2*F^2 ≤ Y)
    (hhi : 64*Y*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U) {α β : ℕ → ℂ}
    (ha : (∑ u ∈ Ioc U (2*U), ‖α u‖^2) ≤ (U:ℝ)) (hb : ∀ v ∈ Ioc V (2*V), ‖β v‖ ≤ 1) :
    (∑ h ∈ Icc 1 H, ‖∑ z ∈ (Ioc U (2*U)) ×ˢ (Ioc V (2*V)),
      α z.1 * β z.2 * e (h * (Y/((z.1:ℝ)*z.2) + θ (z.1%q) z.2))‖) ≤ 32*U*V*H/(F:ℝ)*C := by
  let W := fun h : ℕ => ∑ z ∈ (Ioc U (2*U)) ×ˢ (Ioc V (2*V)),
    α z.1 * β z.2 * e (h * (Y/((z.1:ℝ)*z.2) + θ (z.1%q) z.2))
  let γ := fun h => conj (W h) / (‖W h‖:ℂ)
  have hg (h : ℕ) : ‖γ h‖ ≤ 1 ∧ γ h * W h = ↑‖W h‖ := by
    by_cases hw : W h = 0
    · simp [γ,hw]
    have hn : (‖W h‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
    unfold γ
    constructor
    · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hw)]
    · rw [div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ hn]
  let b := fun z : ℕ × ℕ => γ z.1 * β z.2
  have hb' : ∀ z ∈ (Icc 1 H) ×ˢ (Ioc V (2*V)), ‖b z‖ ≤ 1 := by
    intro z hz
    unfold b
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg z.1).1).trans (hb _ (mem_product.mp hz).2)
  have hw : (∑ h ∈ Icc 1 H, ‖W h‖) = ‖∑ h ∈ Icc 1 H, γ h * W h‖ := by
    simp only [(hg _).2,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ ∑ h ∈ Icc 1 H, ‖W h‖ by positivity)]
  change (∑ h ∈ Icc 1 H, ‖W h‖) ≤ _
  rw [hw]
  refine le_trans (le_of_eq ?_) (coherent_norm θ hq hU hV hF hH hc hc₂ hf hlo hhi hsize ha hb'
    (fun _ => U) (fun _ => 2*U))
  congr 1
  simp only [W,sum_product,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => sum_congr rfl fun h _ => sum_congr rfl fun v _ => ?_
  rw [ite_eq_left hu,mul_add,e_add]
  dsimp only [b]
  ring


theorem mean_wave (θ : ℕ → ℕ → ℝ) {U V F H q : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V) (hF : 0 < F)
    (hH : 0 < H) {C : ℝ} (hc : 0 ≤ C) (hc₂ : harmonic H ≤ C^2) (hf : F^2 ≤ V*H) {Y : ℝ} (hlo : 4*(U:ℝ)*V^2*F^2 ≤ Y)
    (hhi : 64*Y*q*F^6 ≤ (U:ℝ)^3*V^2)
    (hsize : 256*(q:ℝ)^2*F^4 ≤ U) {α β : ℕ → ℂ}
    (ha : ∀ u ∈ Ioc U (2*U), ‖α u‖ ≤ 1) (hb : ∀ v ∈ Ioc V (2*V), ‖β v‖ ≤ 1) :
    (∑ h ∈ Icc 1 H, ‖∑ z ∈ (Ioc U (2*U)) ×ˢ (Ioc V (2*V)),
      α z.1 * β z.2 * e (h * (Y/((z.1:ℝ)*z.2) + θ (z.1%q) z.2))‖) ≤ 32*U*V*H/(F:ℝ)*C :=
  mean_wave_norm θ hq hU hV hF hH hc hc₂ hf hlo hhi hsize (unit_sq ha) hb

end Legendre.Reciprocal
