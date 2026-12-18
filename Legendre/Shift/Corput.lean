import Legendre.KusminLandau

/-!
# Shifted Cauchy with a freely chosen stride

For a block in (M,2M], put H equally spaced translates inside [1,2M].
Keeping both cutoff indicators when differencing makes the off-diagonal
a single, shorter interval. No incomplete interval is charged as an error.
-/

open Finset
open scoped ComplexConjugate

namespace Legendre.SquareShift
open Legendre.Reciprocal

noncomputable section

private def supported (f : ℕ → ℝ) (a b n : ℕ) : ℂ :=
  if n ∈ Ioc a b then e (f n) else 0

private lemma translate_sum (f : ℕ → ℝ) {a b h : ℕ} (ha : h ≤ a) :
    ∑ n ∈ Ioc 0 b, supported f a b (n+h) = ∑ n ∈ Ioc a b, e (f n) := by
  unfold supported
  rw [← sum_filter]
  refine sum_nbij' (· + h) (· - h) (fun _ hx => (mem_filter.mp hx).2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    simp only [mem_filter, mem_Ioc] at *
    omega
  · intro n _
    exact Nat.add_sub_cancel n h
  · intro n hn
    exact Nat.sub_add_cancel (ha.trans (mem_Ioc.mp hn).1.le)

private def correlation (s : Finset ℕ) (g : ℕ → ℕ → ℂ) (i j : ℕ) :=
  ‖∑ n ∈ s, g n i * conj (g n j)‖

private lemma correlation_swap (s : Finset ℕ) (g : ℕ → ℕ → ℂ) (i j : ℕ) :
    correlation s g i j = correlation s g j i := by
  unfold correlation
  rw [← Complex.norm_conj,map_sum]
  simp only [map_mul,starRingEnd_self_apply,mul_comm]

private lemma shift_corr (f : ℕ → ℝ) {a b h k : ℕ} (ha : h ≤ a) (hh : h ≤ k) :
    (∑ n ∈ Ioc 0 b, supported f a b (n+h) * conj (supported f a b (n+k))) =
      ∑ n ∈ Ioc a (b-(k-h)), e (f n - f (n+(k-h))) := by
  have he (n : ℕ) :
      supported f a b (n+h) * conj (supported f a b (n+k)) =
        if n+h ∈ Ioc a (b-(k-h)) then e (f (n+h) - f (n+h+(k-h))) else 0 := by
    have hc : n+h ∈ Ioc a (b-(k-h)) ↔ n+h ∈ Ioc a b ∧ n+k ∈ Ioc a b := by
      simp only [mem_Ioc]
      omega
    rw [supported,supported,if_congr hc rfl rfl]
    by_cases hn : n+h ∈ Ioc a b
    · by_cases hn' : n+k ∈ Ioc a b
      · rw [ite_eq_left hn,ite_eq_left hn',ite_eq_left ⟨hn,hn'⟩,show n+h+(k-h) = n+k by omega,
          sub_eq_add_neg,e_add,e_neg]
      · simp [hn']
    · simp [hn]
  simp_rw [he]
  rw [← sum_filter]
  refine sum_nbij' (· + h) (· - h) (fun _ hx => (mem_filter.mp hx).2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    simp only [mem_filter, mem_Ioc] at *
    omega
  · intro n _
    exact Nat.add_sub_cancel n h
  · intro n hn
    exact Nat.sub_add_cancel (ha.trans (mem_Ioc.mp hn).1.le)

private lemma gram (s t : Finset ℕ) (g : ℕ → ℕ → ℂ) :
    ‖∑ n ∈ s, ∑ i ∈ t, g n i‖ ^ 2 ≤ s.card * ∑ i ∈ t, ∑ j ∈ t, correlation s g i j := by
  have hc : (∑ n ∈ s, ‖∑ i ∈ t, g n i‖) ^ 2 ≤
      s.card * (∑ n ∈ s, ‖∑ i ∈ t, g n i‖ ^ 2) := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun n => ‖∑ i ∈ t, g n i‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (hc.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : (((∑ n ∈ s, ‖∑ i ∈ t, g n i‖ ^ 2):ℝ):ℂ) =
      ∑ i ∈ t, ∑ j ∈ t, ∑ n ∈ s, g n i * conj (g n j) := by
    rw [Complex.ofReal_sum]
    simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hn := congrArg norm he
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hn
  exact hn.trans_le ((norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _))

/-- Uniform shift inequality that retains the complete off-diagonal budget instead of
a worst-case bound. For shift height H the diagonal costs exactly the interval length. -/
theorem mean_shift (f : ℕ → ℝ) {a b H : ℕ} (hH : 0 < H) (ha : H ≤ a)
    (B : ℕ → ℝ) (hB : ∀ h, 0 ≤ B h)
    (hoff : ∀ h, 0 < h → h < H →
      ‖∑ n ∈ Ioc a (b-h), e (f n - f (n+h))‖ ≤ B h) :
    (H:ℝ) * ‖∑ n ∈ Ioc a b, e (f n)‖^2 ≤
        b * ((b-a:ℕ) + 2 * ∑ h ∈ range H, B h) := by
  let s := Ioc 0 b
  let t := range H
  let g (n i : ℕ) := supported f a b (n+i)
  have he (i : ℕ) (hi : i ∈ t) : ∑ n ∈ s, g n i = ∑ n ∈ Ioc a b, e (f n) :=
    translate_sum f ((mem_range.mp hi).le.trans ha)
  have hs : (∑ n ∈ s, ∑ i ∈ t, g n i) = (H:ℂ) * ∑ n ∈ Ioc a b, e (f n) := by
    rw [sum_comm, sum_congr rfl he, sum_const, nsmul_eq_mul, card_range]
  have hrow (i : ℕ) (hi : i ∈ t) :
      ∑ j ∈ t, correlation s g i j ≤ (b-a:ℕ) + 2 * ∑ h ∈ range H, B h := by
    have le' (j : ℕ) (hj : j ∈ t) :
        correlation s g i j ≤ (if i = j then ((b-a:ℕ):ℝ) else 0) +
         (if j < i then B (i-j) else 0) + (if i < j then B (j-i) else 0) := by
      rcases lt_trichotomy i j with hij | rfl | hij
      · simp only [ite_eq_right hij.ne, ite_eq_right (not_lt.mpr hij.le), ite_eq_left hij, add_zero, zero_add]
        unfold correlation s g
        rw [shift_corr f ((mem_range.mp hi).le.trans ha) hij.le]
        exact hoff _ (by omega) ((Nat.sub_le _ _).trans_lt (mem_range.mp hj))
      · simp only [lt_irrefl, ite_false, add_zero]
        unfold correlation s g
        rw [shift_corr f ((mem_range.mp hi).le.trans ha) le_rfl]
        simp only [Nat.sub_self, Nat.sub_zero, Nat.add_zero, sub_self]
        refine (norm_sum_le _ _).trans ?_
        simp [norm_e, Nat.card_Ioc]
      · simp only [ite_eq_right hij.ne', ite_eq_left hij, ite_eq_right (not_lt.mpr hij.le), add_zero, zero_add]
        rw [correlation_swap]
        unfold correlation s g
        rw [shift_corr f ((mem_range.mp hj).le.trans ha) hij.le]
        exact hoff _ (by omega) ((Nat.sub_le _ _).trans_lt (mem_range.mp hi))
    have hminus : (∑ j ∈ t, if j < i then B (i-j) else 0) ≤ ∑ h ∈ range H, B h := by
      rw [← sum_filter]
      let J := t.filter (· < i)
      have hin : Set.InjOn (fun j : ℕ => i-j) (J : Set ℕ) := by
        intro j hj k hk heq
        have h1 := (mem_filter.mp (show j ∈ J from hj)).2
        have h2 := (mem_filter.mp (show k ∈ J from hk)).2
        change i-j=i-k at heq
        omega
      change ∑ j ∈ J, B (i-j) ≤ _
      rw [← sum_image hin]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => hB h)
      intro h hh
      obtain ⟨j,_,rfl⟩ := mem_image.mp hh
      exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp hi))
    have hplus : (∑ j ∈ t, if i < j then B (j-i) else 0) ≤ ∑ h ∈ range H, B h := by
      rw [← sum_filter]
      let J := t.filter (i < ·)
      have hin : Set.InjOn (fun j : ℕ => j-i) (J : Set ℕ) := by
        intro j hj k hk heq
        have h1 := (mem_filter.mp (show j ∈ J from hj)).2
        have h2 := (mem_filter.mp (show k ∈ J from hk)).2
        change j-i=k-i at heq
        omega
      change ∑ j ∈ J, B (j-i) ≤ _
      rw [← sum_image hin]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => hB h)
      intro h hh
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
      exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp (mem_filter.mp hj).1))
    refine (sum_le_sum le').trans ?_
    simp only [sum_add_distrib, sum_ite_eq, ite_eq_left hi]
    linarith
  have hh := gram s t g
  rw [hs, norm_mul, Complex.norm_natCast] at hh
  have hz : (s.card:ℝ) = b := by simp [s]
  have hi := sum_le_sum hrow
  rw [sum_const, nsmul_eq_mul, card_range] at hi
  rw [hz] at hh
  have hb' := hh.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hH : (0:ℝ)<H)
  nlinarith only [hb']
end
end Legendre.SquareShift
