import Legendre.Distribution
import Legendre.P2Base
import Legendre.LogRatio

/-!
# Switching a large prime onto the divisor coordinate

For a fixed outer prime p and a shell of smaller primes q, put p on
the divisor side of the bilinear estimate.  After summing the errors
over p, each denominator can occur at most once per prime divisor.
This leaves the shorter q-coordinate free to buy more sieve depth.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough Legendre.Reciprocal

private theorem product_charge {D E t : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p*D ≤ E) (he : E ≤ 2^t)
    (f : ℕ → ℚ) (hf : ∀ d, 0 ≤ f d) :
    (∑ p ∈ P, ∑ d ∈ Icc 1 D, f (p*d)) ≤ (t:ℚ)*∑ d ∈ Icc 1 E, f d := by
  have hh (p : ℕ) (h : p ∈ P) :
      (∑ d ∈ Icc 1 D, f (p*d)) ≤ ∑ m ∈ Icc 1 E with p ∣ m, f m := by
    have hh : Set.InjOn (p * ·) ↑(Icc 1 D) :=
      fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (hp p h).1.pos he
    rw [← sum_image hh]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf _)
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (hp p h).1.pos hl,
      le_trans (Nat.mul_le_mul_left p hu) (hp p h).2⟩,dvd_mul_right _ _⟩
  refine (sum_le_sum hh).trans ?_
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  let T := P.filter (· ∣ m)
  have hlo : 2^T.card ≤ m := by
    have hdiv : (∏ p ∈ T, p) ∣ m :=
      prod_primes_dvd _ (fun p h => (hp p (mem_filter.mp h).1).1.prime)
        (fun _ h => (mem_filter.mp h).2)
    refine le_trans ?_ (Nat.le_of_dvd hl hdiv)
    rw [← prod_const]
    exact prod_le_prod' fun p h => (hp p (mem_filter.mp h).1).1.two_le
  have hcard : T.card ≤ t :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans (hu.trans he))
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf _)

private theorem image_count (a x p d : ℕ) (hp : 0 < p) (Q S : Finset ℕ) :
    B a x (Q.image (p * ·)) (fun _ => 1) d S = B a x Q (fun _ => 1) (p*d) S := by
  unfold B
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_comm p q,mul_assoc]

private theorem image_main (x p : ℕ) (hp : 0 < p) (Q : Finset ℕ) :
    X x (Q.image (p * ·)) (fun _ => 1) = X x Q (fun _ => 1) / p := by
  unfold X
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h),mul_div_assoc,div_eq_mul_inv (∑ q ∈ Q, (1:ℚ)/q),sum_mul]
  refine congrArg ((x:ℚ)*·) (sum_congr rfl fun q _ => ?_)
  dsimp only
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]

/-- Switched lower count for the loss to a smaller prime shell.
The large outer prime is joined to each divisor; only the q-coordinate
is averaged before summing the absolute errors. -/
theorem switched_lower {k n a x r u v j s : ℕ} (hk : 1000000 ≤ k)
    (seg : Segment k n a x r) (hj : 1000 ≤ j) (hs : 2 ≤ s)
    (hstep : j*s+320 ≤ 320*v) (hlevel : u+v ≤ 9997)
    {P Q : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^(u*k))
    (hq : ∀ q ∈ Q, 1 < q ∧ q ≤ 2^(2500*k))
    {w : ℕ → ℚ} (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) :
    let S := through (2^(j*k))
    let t := (Nat.log 2 n : ℚ)
    (1-fine_fee true s)*(X x P w * density S)*(∑ q ∈ Q, 1/(q:ℚ)) ≤
      (∑ q ∈ Q, B a x P w q S) + t*((x:ℚ)/t^5) := by
  intro S t
  let D := 2^(v*k)
  let E := 2^(9997*k)
  let U := fun _ : ℕ => (1:ℚ)
  let f := fun d : ℕ => |B a x Q U d ∅ - X x Q U / d|
  have hD : 2^(sieveCost (j*k) s) ≤ D := by
    have hu := Nat.mul_le_mul_right k hstep
    rw [add_mul,mul_assoc 320] at hu
    have h2 := Nat.mul_le_mul_left j hs
    have h3 := Nat.mul_le_mul_right s hj
    have hc := sieveCost_le (k := k) (L := j*k) (s := s) hk
      (Nat.mul_le_mul_right k (by omega : j ≤ 2^22)) (by omega)
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_right_comm j k s] at hc
    omega
  have hc : ∀ p ∈ P,
      (1-fine_fee true s)*(X x Q U / p * density S) ≤
        B a x Q U p S + ∑ d ∈ Icc 1 D, f (p*d) := by
    intro p h
    have hp₀ := (hp p h).1.pos
    let T := Q.image (p * ·)
    have hS : ∀ l ∈ S, l.Prime ∧ l ≤ 2^(j*k) :=
      fun l hl => ⟨(mem_filter.mp hl).2, (mem_Ioc.mp (mem_filter.mp hl).1).2⟩
    have h₁ := (aggregate_profile (j*k) s a x D
      (by have := Nat.le_mul_of_pos_left k (by omega : 0 < j); omega)
      hs hD T U (by simp [U]) S hS).1
    dsimp only [T,U] at h₁
    simp only [image_main x p hp₀, image_count a x p _ hp₀, mul_one,div_div] at h₁
    simpa only [f,U,Nat.cast_mul] using sub_le_iff_le_add.mp h₁
  have ht := seg.deep
  have hA : admissible (Nat.log 2 n) (k+r) (2500*k) (9997*k) := by right; omega
  have hr : (∑ d ∈ Icc 1 E, f d) ≤ (x:ℚ)/t^5 :=
    divisor_remainder (by omega) seg hA hq (w:=U) (by simp [U])
  have he : (∑ p ∈ P, w p*(∑ d ∈ Icc 1 D, f (p*d))) ≤ t*((x:ℚ)/t^5) := by
    refine le_trans (sum_le_sum (fun p h => mul_le_of_le_one_left
      (sum_nonneg (fun _ _ => abs_nonneg _)) (hw p h).2)) ?_
    have hlev : ∀ p ∈ P, p.Prime ∧ p*D ≤ E := by
      intro p h
      refine ⟨(hp p h).1, (Nat.mul_le_mul_right D (hp p h).2).trans ?_⟩
      unfold D E
      rw [←pow_add,←add_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k hlevel)
    exact (product_charge hlev (Nat.pow_le_pow_right (by decide)
      (by omega : 9997*k ≤ Nat.log 2 n)) f (fun _ => abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
  have hs' := sum_le_sum (s:=P) (fun p h =>
    mul_le_mul_of_nonneg_left (hc p h) (hw p h).1)
  simp only [mul_add,sum_add_distrib] at hs'
  have hu : (∑ p ∈ P, w p*(B a x Q U p S)) = ∑ q ∈ Q, B a x P w q S := by
    unfold B U
    simp only [one_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by rw [Nat.mul_comm q]
  rw [hu] at hs'
  refine le_trans (le_of_eq ?_) (hs'.trans (add_le_add_right he _))
  unfold X U
  rw [mul_sum (s:=P),sum_mul,mul_sum (s:=P),sum_mul]
  exact sum_congr rfl fun p _ => by ring

private theorem counted_exit (a x : ℕ) {P : Finset ℕ} {w : ℕ → ℚ}
    (hw : ∀ p ∈ P, 0 ≤ w p) {T S : Finset ℕ}
    (hS : primes S) (hT : T ⊆ S) :
    B a x P w 1 S + ∑ q ∈ S \ T, B a x P w q S ≤ B a x P w 1 T := by
  induction S using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hr : R ⊆ T
    · simp [Subset.antisymm hr hT]
    obtain ⟨q,hq₁,hq₂⟩ := Finset.not_subset.mp hr
    let S := R.erase q
    have hf : q ∉ S := notMem_erase _ _
    have hT : T ⊆ S := fun p h =>
      mem_erase.mpr ⟨fun h' => hq₂ (h' ▸ h),hT h⟩
    have hsub : S ⊂ R := erase_ssubset hq₁
    have he : R = insert q S := (insert_erase hq₁).symm
    rw [he] at hS ⊢
    have ih := fun hh : primes S => ih S hsub hh hT
    have hq := hS q (mem_insert_self _ _)
    have hS' : primes S := fun p h => hS p (mem_insert_of_mem h)
    have hh (d : ℕ) : B a x P w d (insert q S) ≤ B a x P w d S := by
      exact sum_le_sum fun p h =>
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sift_mono (subset_insert _ _) _ _)) (hw p h)
    have hs : B a x P w 1 (insert q S) + B a x P w q S = B a x P w 1 S := by
      unfold B
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [← mul_add,← Nat.cast_add,mul_one,←Nat.div_div_eq_div_mul,
        ←Nat.div_div_eq_div_mul,sift_insert hS' hq hf]
    have hn : q ∉ T := fun h => hf (hT h)
    rw [insert_sdiff_of_notMem _ hn,sum_insert (fun h => hf (mem_sdiff.mp h).1),← add_assoc]
    refine le_trans ?_ (ih hS')
    rw [← hs]
    exact add_le_add (add_le_add_right (hh q) _) (sum_le_sum (fun p _ => hh p))

private def mask (k l : ℕ) := through (2^(l*k))

private theorem mask_ok (k l : ℕ) : primes (mask k l) :=
  fun _ h => (mem_filter.mp h).2

private theorem mask_mono {l j : ℕ} (k : ℕ) (hlj : l ≤ j) :
    mask k l ⊆ mask k j := by
  intro p h
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp h).1
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k hlj))⟩,(mem_filter.mp h).2⟩

private def stretch (l j : ℕ) : ℚ := ((j:ℚ)+1/10000)/l

private theorem stretch_lower {l j : ℕ} (hl : 1000 ≤ l) (hlj : l ≤ j) :
    1 ≤ stretch l j := by
  have hp : (0:ℚ) < l := by exact_mod_cast (show 0 < l by omega)
  rw [stretch,le_div_iff₀ hp]
  linarith only [(Nat.cast_le.mpr hlj : (l:ℚ) ≤ j)]

private theorem mask_price {k l j : ℕ} (hk : 1000000 ≤ k) (hl : 1000 ≤ l)
    (hj : j ≤ 4500) (hlj : l ≤ j) :
    density (mask k l) ≤ stretch l j*density (mask k j) := by
  have hi := Level.ratio (Nat.mul_le_mul_right k hlj)
  push_cast at hi
  have hl' : (1000:ℚ) ≤ l := by exact_mod_cast hl
  have hj' : (j:ℚ) ≤ 4500 := by exact_mod_cast hj
  have hk' : (1000000:ℚ) ≤ k := by exact_mod_cast hk
  have hbig := mul_le_mul hl' hk' (by norm_num) (Nat.cast_nonneg _)
  have hc : (0:ℚ) < l*k-12/5 := by linarith only [hbig]
  have hl₀ : (0:ℚ) < l := by linarith
  apply le_of_mul_le_mul_left _ hc
  refine hi.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (density_pos (mask_ok _ _)).le
  rw [stretch,←mul_div_assoc,le_div_iff₀ hl₀]
  linarith only [hbig,hl',hj']

private def bill (F f R : ℚ) := F*R-f*(1-1/R)

private theorem bill_upper {N M R F f r : ℚ} (hR : 1 ≤ R) (hF : 1 ≤ F)
    (hf : 0 ≤ f) (hf' : f ≤ 1) (hr : 0 ≤ r) (hN : N ≤ R*M) (hm : N-M ≤ r*N) :
    F*N-f*M*r ≤ bill F f R*M := by
  have hh : 0 ≤ F*R-f := sub_nonneg.mpr (hf'.trans (one_le_mul_of_one_le_of_one_le hF hR))
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  apply le_of_mul_le_mul_left _ hR₀
  have he : R*(bill F f R*M) = (R*R*F-f*R+f)*M := by
    unfold bill
    field_simp
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hN hh,
    mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hN hr)) hf]

/-- Lift an upper bound from one mask to the next by crediting labels
with a unique small-shell factor. The debit is uniform in the outer set. -/
private theorem rebate {k n a x r u v l j s : ℕ} (hk : 1000000 ≤ k)
    (seg : Segment k n a x r) (hl : 1000 ≤ l) (hlj : l ≤ j) (hj : j ≤ 2500)
    (hs : 2 ≤ s) (hstep : j*s+320 ≤ 320*v) (hlevel : u+v ≤ 9997)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^(u*k))
    {w : ℕ → ℚ} (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1)
    {F err : ℚ} (hF : 1 ≤ F) (hf : fine_fee true s ≤ 1)
    (hprev : B a x P w 1 (mask k l) ≤ F*(X x P w*density (mask k l))+err) :
    let t := (Nat.log 2 n : ℚ)
    B a x P w 1 (mask k j) ≤
      bill F (1-fine_fee true s) (stretch l j)*(X x P w*density (mask k j)) +
        (err + t*((x:ℚ)/t^5)) := by
  intro t
  let T := mask k l
  let S := mask k j
  let Q := S \ T
  have ht : T ⊆ S := mask_mono k hlj
  have hq : ∀ q ∈ Q, 1 < q ∧ q ≤ 2^(2500*k) := by
    intro q h
    have hh := mask_mono k hj (mem_sdiff.mp h).1
    exact ⟨(mem_filter.mp hh).2.one_lt,(mem_Ioc.mp (mem_filter.mp hh).1).2⟩
  have hc := switched_lower hk seg (by omega : 1000 ≤ j) hs hstep hlevel hp hq hw
  have hpay := counted_exit a x (fun p h => (hw p h).1) (mask_ok k j) ht
  have hm : 0 ≤ X x P w := mul_nonneg (by positivity)
    (sum_nonneg fun p h => div_nonneg (hw p h).1 (Nat.cast_nonneg _))
  have hx : X x P w*density T - X x P w*density S ≤
      (∑ q ∈ Q, 1/(q:ℚ))*(X x P w*density T) := by
    have he : density Q*density T = density S := prod_sdiff ht
    rw [←he]
    have h₁ := union_bound (S:=Q) (fun _ h => mask_ok k j _ (mem_sdiff.mp h).1)
    linarith only [mul_le_mul_of_nonneg_right h₁
      (mul_nonneg hm (density_pos (mask_ok k l)).le)]
  have he : X x P w*density T ≤ stretch l j*(X x P w*density S) := by
    rw [mul_left_comm (stretch l j)]
    exact mul_le_mul_of_nonneg_left (mask_price hk hl (by omega) hlj) hm
  have hu := bill_upper (stretch_lower hl hlj) hF (sub_nonneg.mpr hf)
    (sub_le_self _ (fine_fee_nonneg true _)) (sum_nonneg fun _ _ => by positivity) he hx
  dsimp only [T,S,Q,mask,t] at *
  linarith only [hprev,hpay,hc,hu]

private theorem bill_lower {F f R : ℚ} (hR : 1 ≤ R) (hF : 1 ≤ F) (hf : f ≤ 1) :
    1 ≤ bill F f R := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hd : 0 ≤ 1-1/R := sub_nonneg.mpr (div_le_one_of_le₀ hR hR₀.le)
  have he : 1-1/R ≤ R-1 := by
    apply le_of_mul_le_mul_right _ hR₀
    rw [sub_mul,div_mul_cancel₀ _ hR₀.ne']
    linarith only [sq_nonneg (R-1)]
  unfold bill
  linarith only [he,mul_le_of_le_one_left hd hf,le_mul_of_one_le_left hR₀.le hF]

namespace Switch

/-- Last small-prime coordinate in the switched estimate. -/
private def top (u : ℕ) := min 2500 (320*(9996-u)/642)

private def level (u y i : ℕ) := y + (top u-y)*i/8

private def steps (v y : ℕ) := 320*(v-1)/y

private def trial (u v y : ℕ) : ℕ → ℚ
  | 0 => 1+fine_fee false (steps v y)
  | i+1 => bill (trial u v y i)
      (1-fine_fee true (steps (9997-u) (level u y (i+1))))
      (stretch (level u y i) (level u y (i+1)))

/-- An arithmetic certificate for one switched shell price. -/
def Valid (z u v y : ℕ) (rate : ℚ) : Prop :=
  1000 ≤ y ∧ y ≤ top u ∧ top u ≤ z ∧ u ≤ 9997 ∧
  2 ≤ steps v y ∧
  (∀ i : Fin 8, fine_fee true (steps (9997-u) (level u y (i.val+1))) ≤ 1) ∧
  trial u v y 8 * stretch (top u) z ≤ rate

instance (z u v y : ℕ) (rate : ℚ) : Decidable (Valid z u v y rate) := by
  unfold Valid
  infer_instance

private theorem scale_step {v y : ℕ} (h : 2 ≤ steps v y) :
    y*steps v y + 320 ≤ 320*v := by
  have h₀ : v ≠ 0 := by
    rintro rfl
    simp [steps] at h
  have h₁ := Nat.mul_div_le (320*(v-1)) y
  unfold steps
  omega

private theorem direct {k n a x r u v y : ℕ} (hk : 1000000 ≤ k)
    (seg : Segment k n a x r) (hy : 1000 ≤ y) (hs : 2 ≤ steps v y)
    (hadm : admissible (Nat.log 2 n) (k+r) (u*k) (v*k))
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^(u*k))
    {w : ℕ → ℚ} (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) :
    B a x P w 1 (mask k y) ≤ (1+fine_fee false (steps v y)) *
      (X x P w*density (mask k y)) + x/(Nat.log 2 n:ℚ)^5 := by
  have hl := Nat.le_mul_of_pos_left k (by omega : 0 < y)
  have hv : v ≤ 15000 := by
    have ht := seg.top
    have hvk : v*k ≤ 15000*k := by rcases hadm with h | h <;> omega
    exact Nat.le_of_mul_le_mul_right hvk (by omega)
  have hD : 2^(sieveCost (y*k) (steps v y)) ≤ (2:ℕ)^(v*k) := by
    have hu := Nat.mul_le_mul_right k (scale_step hs)
    rw [add_mul,mul_assoc 320] at hu
    have h0 := scale_step hs
    have h2 := Nat.mul_le_mul_left y hs
    have h3 := Nat.mul_le_mul_right (steps v y) hy
    have hc := sieveCost_le (k := k) (L := y*k) (s := steps v y) hk
      (Nat.mul_le_mul_right k (by omega : y ≤ 2^22)) (by omega)
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_right_comm y k (steps v y)] at hc
    omega
  have hS : ∀ p ∈ mask k y, p.Prime ∧ p ≤ 2^(y*k) :=
    fun p h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have h := (aggregate_profile _ _ a x _ (by omega : 40 ≤ y*k)
    hs hD P w (fun p h => (hw p h).1) _ hS).2
  exact h.trans (add_le_add_right
    (divisor_remainder (by omega) seg hadm (fun p h => ⟨(hp p h).1.one_lt,(hp p h).2⟩)
      (fun p h => by rw [abs_of_nonneg (hw p h).1]; exact (hw p h).2)) _)

private theorem stepped {k n a x r z u v y : ℕ} {rate : ℚ} (hk : 1000000 ≤ k)
    (seg : Segment k n a x r) (hv : Valid z u v y rate)
    (hadm : admissible (Nat.log 2 n) (k+r) (u*k) (v*k))
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^(u*k))
    {w : ℕ → ℚ} (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1)
    (i : ℕ) (hi : i ≤ 8) :
    let t := (Nat.log 2 n : ℚ)
    1 ≤ trial u v y i ∧
    B a x P w 1 (mask k (level u y i)) ≤
      trial u v y i * (X x P w*density (mask k (level u y i))) +
        (1+i*t) * ((x:ℚ)/t^5) := by
  intro t
  obtain ⟨hy,hyl,_,hu,hs,hfee,_⟩ := hv
  induction i with
  | zero =>
    simp only [trial,level,mul_zero,Nat.zero_div,add_zero,Nat.cast_zero,zero_mul,one_mul]
    exact ⟨le_add_of_nonneg_right (fine_fee_nonneg _ _),direct hk seg hy hs hadm hp hw⟩
  | succ i ih =>
    obtain ⟨hF,hprev⟩ := ih (by omega)
    have h₀ : 1000 ≤ level u y i := by unfold level; omega
    have h₁ : level u y i ≤ level u y (i+1) := by
      unfold level
      rw [Nat.mul_succ]
      omega
    have h₂ : level u y (i+1) ≤ top u := by
      unfold level
      have := Nat.mul_le_mul_left (top u-y) hi
      omega
    have h₃ : level u y (i+1) ≤ 2500 := h₂.trans (min_le_left _ _)
    have h₄ : 2 ≤ steps (9997-u) (level u y (i+1)) := by
      rw [steps,Nat.le_div_iff_mul_le (show 0 < level u y (i+1) by omega)]
      unfold top at h₂
      omega
    rw [trial]
    refine ⟨bill_lower (stretch_lower h₀ h₁) hF
      (sub_le_self _ (fine_fee_nonneg _ _)),?_⟩
    have h := rebate hk seg h₀ h₁ h₃ h₄ (scale_step h₄) (by omega) hp hw hF
      (hfee ⟨i,hi⟩) hprev
    refine h.trans (le_of_eq ?_)
    rw [Nat.cast_succ]
    unfold t
    ring


private theorem tiny {k t z : ℕ} (x : ℕ) (hk : 1000000 ≤ k) (ht : 10000*k ≤ t)
    (hz : 1000 ≤ z) (hz' : z ≤ 4500) :
    (1+8*(t:ℚ))*((x:ℚ)/t^5) ≤ ((x:ℚ)*density (mask k z))/10000000 := by
  let M := (x:ℚ)*density (mask k z)
  have hM : 0 ≤ M := mul_nonneg (by positivity) (density_pos (mask_ok _ _)).le
  have hl : k ≤ z*k := Nat.le_mul_of_pos_left k (by omega)
  have hu : z*k ≤ t := (Nat.mul_le_mul_right k hz').trans (by omega)
  have he := Mertens.euler_lower (k:=z*k) (by omega)
  have h₀ : (10000000000:ℚ) ≤ t := by exact_mod_cast (show 10000000000 ≤ t by omega)
  have h₁ : 0 < (t:ℚ) := by linarith
  have h₂ : (1:ℚ) ≤ t := by linarith
  have h₃ : (x:ℚ) ≤ 2*(t:ℚ)*M := by
    have hu' : ((z*k:ℕ):ℚ) ≤ t := by exact_mod_cast hu
    have ht' : (101:ℚ)/80*((z*k:ℕ):ℚ) ≤ 2*t := by linarith
    have h := mul_le_mul_of_nonneg_right ht' hM
    unfold M mask at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℚ) x)]
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  change _ ≤ M*(t:ℚ)^5
  have h₄ : (t:ℚ)^3 ≤ (t:ℚ)^5 := pow_le_pow_right₀ h₂ (by decide)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ hM)
  have h₅ := mul_le_mul (show 1+8*(t:ℚ) ≤ 9*t by linarith) h₃
    (Nat.cast_nonneg _) (by positivity)
  linarith only [h₅,mul_le_mul_of_nonneg_right (show (180000000:ℚ) ≤ t by linarith)
    (mul_nonneg hM (sq_nonneg (t:ℚ)))]

/-- Switched upper bound. The numerical certificate involves only the
small cutoff indices, independently of the size of the square window. -/
theorem upper {k n a x r z u v y : ℕ} {rate : ℚ} (hk : 1000000 ≤ k)
    (seg : Segment k n a x r) (hz : z ≤ 4500) (hv : Valid z u v y rate)
    (hadm : admissible (Nat.log 2 n) (k+r) (u*k) (v*k))
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^(u*k))
    {w : ℕ → ℚ} (hw : ∀ p ∈ P, 0 ≤ w p ∧ |w p| ≤ 1) :
    let A := clipped a x (2^(z*k))
    let M := (x:ℚ)*density (through (2^(z*k)))
    (∑ p ∈ P, w p*(A.filter (p ∣ ·)).card) ≤
      rate*M*(∑ p ∈ P, w p/p) + M/10000000 := by
  intro A M
  have hw' : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1 := fun p h =>
    ⟨(hw p h).1,(le_abs_self _).trans (hw p h).2⟩
  obtain ⟨hF,hb⟩ := stepped hk seg hv hadm hp hw' 8 le_rfl
  obtain ⟨hy,hyl,hle,_,_,_,hc⟩ := hv
  have he : level u y 8 = top u := by
    unfold level
    omega
  rw [he] at hb
  have hbound : (∑ p ∈ P, w p*(A.filter (p ∣ ·)).card) ≤ B a x P w 1 (mask k (top u)) := by
    unfold B
    refine sum_le_sum fun p h => mul_le_mul_of_nonneg_left ?_ (hw p h).1
    rw [mul_one]
    have hsub : A.filter (p ∣ ·) ⊆ (sift (mask k z) a (a+x)).filter (p ∣ ·) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    exact_mod_cast ((card_le_card hsub).trans (quotient_card (hp p h).1.pos)).trans
      (sift_mono (mask_mono k hle) _ _)
  have ht := seg.deep
  refine (hbound.trans hb).trans (add_le_add ?_ ?_)
  · have hm : 0 ≤ X x P w := mul_nonneg (by positivity)
      (sum_nonneg fun p h => div_nonneg (hw p h).1 (Nat.cast_nonneg _))
    have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mask_price hk (by omega : 1000 ≤ top u) hz hle) hm) (zero_le_one.trans hF)
    have hscale := mul_le_mul_of_nonneg_right hc (mul_nonneg hm (density_pos (mask_ok k z)).le)
    simp only [X,M,mask] at hu hscale ⊢
    linarith only [hu,hscale]
  · simpa only [M,mask,Nat.cast_ofNat] using
      tiny (k:=k) (t:=Nat.log 2 n) (z:=z) x hk (by omega) (by omega) hz

end Switch

end Legendre.LinearSieve
