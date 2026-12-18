import Legendre.PairSieve

/-!
# A staircase of overlapping rectangular Selberg scores

Cut the first coordinate at Dᵢ = 2^(ir) and the second at Dₖ₊₁₋ᵢ.
Each cell uses the difference of two successive scores on the first
coordinate. Mixed main terms for distinct cells therefore vanish. The
total diagonal mass is bounded by the area of a staircase rather than
a single rectangle, while the product of the cutoffs stays fixed.
-/

open Finset
namespace Legendre.PairSieve
open Density Rough

private def cut (r i : ℕ) := if i = 0 then 0 else 2^(i*r)
private def m (r i : ℕ) := mass (cut r i)
private def gain (r i : ℕ) := m r (i+1) - m r i
private def area (k r : ℕ) := ∑ i ∈ range k, gain r i * m r (k-i)

private theorem cut_le (r i : ℕ) : cut r i ≤ 2^(i*r) := by
  unfold cut
  split <;> simp

private theorem cut_mono (r : ℕ) : Monotone (cut r) := by
  intro i j h
  by_cases hj : j = 0
  · rw [show i = j by omega]
  exact (cut_le _ _).trans ((Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right r h)).trans_eq (ite_eq_right hj).symm)

private theorem m_mono (r : ℕ) : Monotone (m r) :=
  mass_mono.comp (cut_mono r)

private theorem m_nonneg (r i : ℕ) : 0 ≤ m r i := mass_nonneg _

private theorem gain_nonneg (r i : ℕ) : 0 ≤ gain r i :=
  sub_nonneg.mpr (m_mono r (Nat.le_succ i))

private theorem cumulative (r l : ℕ) : ∑ i ∈ range l, gain r i = m r l := by
  unfold gain
  rw [sum_range_sub]
  simp [m,cut]

private theorem rectangle {k i a : ℕ} (r : ℕ) (hi : i < k) (ha : a ≤ i+1) :
    m r a * m r (k-i) ≤ area k r := by
  refine le_trans (mul_le_mul_of_nonneg_right (m_mono r ha) (m_nonneg _ _)) ?_
  rw [← cumulative r (i+1),sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (show i+1 ≤ k by omega))
    (fun j _ _ => mul_nonneg (gain_nonneg r j) (m_nonneg r (k-j))))
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (m_mono r ?_) (gain_nonneg _ _)
  have := mem_range.mp hj
  omega

private theorem area_lower {r : ℕ} (hr : 4 ≤ r) (k : ℕ) :
    (k:ℚ)*(k+1)/2 * (693*r/1000:ℚ)^2 ≤ area k r := by
  let c := (693:ℚ)*r/1000
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
  have hm (i : ℕ) (hi : 0 < i) : i*c ≤ m r i := by
    have hh := mass_lower (show 4 ≤ i*r from hr.trans (Nat.le_mul_of_pos_left _ hi))
    unfold m cut c
    rw [ite_eq_right hi.ne']
    rw [Nat.cast_mul] at hh
    linarith only [hh]
  have hsum (d : ℕ) : ∑ i ∈ range d, ((i:ℚ)+1) = (d:ℚ)*(d+1)/2 := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ,ih,Nat.cast_succ]
      ring
  let f (i : ℕ) := ((k:ℚ)-i)*m r i
  calc
    _ = ∑ i ∈ range k, (((i:ℚ)+1)*c)*c := by
      rw [←sum_mul,←sum_mul,hsum]
      unfold c
      ring
    _ ≤ ∑ i ∈ range k, m r (i+1)*c := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ hc
      simpa only [Nat.cast_add,Nat.cast_one] using hm (i+1) (by omega)
    _ = ∑ i ∈ range k, (gain r i * ((k:ℚ)-i))*c := by
      have he (i : ℕ) : gain r i * ((k:ℚ)-i) = m r (i+1) + (f (i+1) - f i) := by
        unfold f gain
        push_cast
        ring
      simp only [he,← sum_mul,sum_add_distrib,sum_range_sub]
      have h0 : f 0 = 0 := by simp [f,m,cut]
      have hk : f k = 0 := by simp [f]
      rw [h0,hk,sub_zero,add_zero]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      have h := mem_range.mp hi
      rw [mul_assoc, ← Nat.cast_sub h.le]
      exact mul_le_mul_of_nonneg_left (hm (k-i) (by omega)) (gain_nonneg _ _)


private def cell (k r i a b : ℕ) :=
  (score (cut r (i+1)) a - score (cut r i) a) * score (cut r (k-i)) b

private def error (k r : ℕ) (A B : ℚ) :=
  A*((↑(k*r):ℚ)+1)^15 + B*2^(2*(k+1)*r)

private theorem depth {k a : ℕ} (r : ℕ) (h : a ≤ k) :
    cut r a ≤ 2^(k*r) :=
  (cut_mono r h).trans (cut_le _ _)

private theorem support {k i a : ℕ} (r : ℕ) (hi : i < k) (ha : a ≤ i+1) :
    cut r a * cut r (k-i) ≤ 2^((k+1)*r) := by
  refine (Nat.mul_le_mul (cut_le _ _) (cut_le _ _)).trans ?_
  rw [←pow_add,←add_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

variable {ι : Type*}

private def product (r a b u v : ℕ) (S : Finset ι) (f g : ι → ℕ) :=
  ∑ z ∈ S, (score (cut r a) (f z) * score (cut r b) (f z)) *
    (score (cut r u) (g z) * score (cut r v) (g z))

private theorem product_bound {k r i j a b : ℕ} (hi : i < k) (hj : j < k)
    (ha : a ≤ i+1) (hb : b ≤ j+1) (S : Finset ι) (f g : ι → ℕ)
    {X A B : ℚ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ d e : ℕ, 0 < d → 0 < e → d ≤ 2^(2*k*r) → e ≤ 2^(2*k*r) →
      |((joint S f g d e).card:ℚ) - X/((d:ℚ)*e)| ≤ A/((d:ℚ)*e)+B) :
    |product r a b (k-i) (k-j) S f g -
        X * (m r (min a b) * m r (min (k-i) (k-j)))| ≤
      error k r A B * area k r ^ 2 := by
  have ha' := depth r (show a ≤ k by omega)
  have hb' := depth r (show b ≤ k by omega)
  have hu := depth r (Nat.sub_le k i)
  have hv := depth r (Nat.sub_le k j)
  have he : (2^(k*r)) * (2^(k*r)) = (2:ℕ)^(2*k*r) := by
    rw [← pow_add,show k*r+k*r=2*k*r by ring]
  have hc := cross_bound ha' hb' hu hv S f g hA (X:=X) (B:=B) (by
    intro d e hd he' h₁ h₂
    exact h _ _ hd he' (h₁.trans ((Nat.mul_le_mul ha' hb').trans_eq he))
      (h₂.trans ((Nat.mul_le_mul hu hv).trans_eq he)))
  unfold product m
  rw [(cut_mono r).map_min,(cut_mono r).map_min]
  refine hc.trans (mul_le_mul ?_ ?_ ?_ ?_)
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hB)
    have hprod := Nat.mul_le_mul (support r hi ha) (support r hj hb)
    rw [mul_mul_mul_comm,← pow_add,show (k+1)*r+(k+1)*r = 2*(k+1)*r by ring] at hprod
    exact_mod_cast hprod
  · rw [mul_mul_mul_comm,pow_two]
    have hn (u v : ℕ) := mul_nonneg (m_nonneg r u) (m_nonneg r v)
    exact mul_le_mul (rectangle r hi ha) (rectangle r hj hb) (hn _ _)
      ((hn _ _).trans (rectangle r hi ha))
  · exact mul_nonneg (mul_nonneg (mass_nonneg _) (mass_nonneg _))
      (mul_nonneg (mass_nonneg _) (mass_nonneg _))
  · unfold error
    exact add_nonneg (mul_nonneg hA (by positivity)) (mul_nonneg hB (by positivity))

private theorem cell_bound {k r i j : ℕ} (hi : i < k) (hj : j < k)
    (S : Finset ι) (f g : ι → ℕ) {X A B : ℚ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ d e : ℕ, 0 < d → 0 < e → d ≤ 2^(2*k*r) → e ≤ 2^(2*k*r) →
      |((joint S f g d e).card:ℚ) - X/((d:ℚ)*e)| ≤ A/((d:ℚ)*e)+B) :
    ∑ z ∈ S, cell k r i (f z) (g z) * cell k r j (f z) (g z) ≤
      (if i = j then X * (gain r i * m r (k-i)) else 0) +
        4 * (error k r A B * area k r ^ 2) := by
  let V (a b : ℕ) := product r a b (k-i) (k-j) S f g
  let D (a b : ℕ) := X*(m r (min a b) * m r (min (k-i) (k-j)))
  have he (a b : ℕ) (ha : a ≤ i+1) (hb : b ≤ j+1) :
      |V a b - D a b| ≤ error k r A B * area k r ^ 2 :=
    product_bound hi hj ha hb S f g hA hB h
  have hv : (∑ z ∈ S, cell k r i (f z) (g z) * cell k r j (f z) (g z)) =
      V (i+1) (j+1) - V i (j+1) - V (i+1) j + V i j := by
    unfold V product
    rw [←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    unfold cell
    ring
  have hd : D (i+1) (j+1) - D i (j+1) - D (i+1) j + D i j =
      (if i = j then X * (gain r i * m r (k-i)) else 0) := by
    unfold D
    rcases lt_trichotomy i j with hij|rfl|hji
    · rw [ite_eq_right hij.ne, min_eq_left (by omega : i+1 ≤ j+1),min_eq_left (by omega : i ≤ j+1),
        min_eq_left (by omega : i+1 ≤ j),min_eq_left hij.le]
      ring
    · simp [gain]
      ring
    · rw [ite_eq_right hji.ne',min_eq_right (by omega : j+1 ≤ i+1),min_eq_right (by omega : j+1 ≤ i),
        min_eq_right (by omega : j ≤ i+1),min_eq_right hji.le]
      ring
  rw [hv,←hd]
  linarith only [(abs_le.mp (he (i+1) (j+1) le_rfl le_rfl)).2,
    (abs_le.mp (he i (j+1) (by omega) le_rfl)).1,
    (abs_le.mp (he (i+1) j le_rfl (by omega))).1,
    (abs_le.mp (he i j (by omega) (by omega))).2]


private theorem rough_score {r k a u : ℕ} (ha : a ≤ k)
    (hu : ∀ p ∈ through (2^(k*r)), ¬p ∣ u) : score (cut r a) u = m r a := by
  by_cases h : a = 0
  · simp [m,cut,h,score]
  refine score_rough (by rw [cut,ite_eq_right h]; exact Nat.one_le_pow _ _ (by decide)) ?_
  intro p hp
  obtain ⟨hl,hh⟩ := mem_filter.mp hp
  exact hu p (mem_filter.mpr ⟨Ioc_subset_Ioc_right (depth r ha) hl,hh⟩)

/-- A staircase of k cells has diagonal mass at least k(k+1)/2 times
the square of the lower mass per logarithmic step. The discrepancy
terms have the same product cutoff as a single rectangular tensor. -/
theorem staircase {k r : ℕ} (hk : 0 < k) (hr : 4 ≤ r)
    (S R : Finset ι) (f g : ι → ℕ) {X A B : ℚ} (hX : 0 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsub : R ⊆ S) (hR : ∀ z ∈ R, ∀ p ∈ through (2^(k*r)), ¬p ∣ f z ∧ ¬p ∣ g z)
    (h : ∀ d e : ℕ, 0 < d → 0 < e → d ≤ 2^(2*k*r) → e ≤ 2^(2*k*r) →
      |((joint S f g d e).card:ℚ) - X/((d:ℚ)*e)| ≤ A/((d:ℚ)*e)+B) :
    (R.card:ℚ) ≤ X / ((k:ℚ)*(k+1)/2 * (693*r/1000:ℚ)^2) +
      4*(k:ℚ)^2 * (A*((↑(k*r):ℚ)+1)^15 + B*2^(2*(k+1)*r)) := by
  let M := area k r
  let C := (k:ℚ)*(k+1)/2 * (693*r/1000:ℚ)^2
  let E := error k r A B
  let w (i : ℕ) (z : ι) := cell k r i (f z) (g z)
  let W (z : ι) := ∑ i ∈ range k, w i z
  have hc : 0 < C := by
    have hr' : 0 < r := by omega
    have hk' : (0:ℚ) < k := by exact_mod_cast hk
    have hrq : (0:ℚ) < r := by exact_mod_cast hr'
    exact mul_pos (div_pos (mul_pos hk' (by linarith)) (by norm_num))
      (pow_pos (div_pos (mul_pos (by norm_num) hrq) (by norm_num)) _)
  have hm : C ≤ M := area_lower hr k
  have hm' := hc.trans_le hm
  have hW (z : ι) (hz : z ∈ R) : W z = M := by
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    have hf := fun p hp => (hR z hz p hp).1
    have hg := fun p hp => (hR z hz p hp).2
    unfold w cell gain
    rw [rough_score (show i+1 ≤ k by omega) hf,rough_score hi.le hf,
      rough_score (Nat.sub_le k i) hg]
  have hlo : (R.card:ℚ)*M^2 ≤ ∑ z ∈ S, W z^2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun z hz => by rw [hW z hz]
  have hupper : (∑ z ∈ S, W z^2) ≤ X*M + 4*(k:ℚ)^2*E*M^2 := by
    calc
      _ = ∑ i ∈ range k, ∑ j ∈ range k, ∑ z ∈ S, w i z * w j z := by
        simp only [W,pow_two,sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ i ∈ range k, ∑ j ∈ range k, ((if i = j then X*(gain r i*m r (k-i)) else 0)
          + 4 * (E*M^2)) := by
        exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
          cell_bound (mem_range.mp hi) (mem_range.mp hj) S f g hA hB h
      _ = _ := by
        simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
        have he : (∑ i ∈ range k, ∑ j ∈ range k,
            if i = j then X*(gain r i*m r (k-i)) else 0) = X*M := by
          unfold M area
          rw [mul_sum]
          exact sum_congr rfl fun i hi => by simp [hi]
        rw [he]
        ring
  refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_left hX hc hm)
    (le_refl (4*(k:ℚ)^2*E)))
  apply le_of_mul_le_mul_right _ (show 0 < M^2 by positivity)
  have he : X/M*M^2 = X*M := by field_simp
  linarith only [hlo,hupper,he]

end Legendre.PairSieve
