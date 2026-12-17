import Legendre.PrimeMask
import Legendre.Research

/-!
# Transport to the weakest row

From each admissible start, move 1/D units of mass to a row of least
reciprocal prime mass among the next D rows, including the start. Across
any cut, at most D starts can contribute. On any prefix of N rows, at
most N starts can contribute to the total absolute mass. This yields a
balanced mask which is additionally sparse by a factor D.
-/

open Finset
namespace Legendre.Oscillation

/-- Reciprocal mass of actual primes strictly between the two squares. -/
def primeMass (n : ℕ) := size (windowPrimes n)

private noncomputable def target (D n : ℕ) : ℕ :=
  if hd : 0 < D then
    n + Classical.choose (exists_min_image (range D) (fun i => primeMass (n+i))
      (nonempty_range_iff.mpr hd.ne'))
  else n

private lemma target_bounds {D : ℕ} (hD : 0 < D) (n : ℕ) :
    n ≤ target D n ∧ target D n < n+D ∧
      ∀ i < D, primeMass (target D n) ≤ primeMass (n+i) := by
  let h := exists_min_image (range D) (fun i => primeMass (n+i)) (nonempty_range_iff.mpr hD.ne')
  obtain ⟨hl,hu⟩ := Classical.choose_spec h
  rw [target,dif_pos hD]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (mem_range.mp hl) n,
    fun i hi => hu i (mem_range.mpr hi)⟩

/-- Worst downward movement from a row within the next D rows. -/
noncomputable def drop (D n : ℕ) := primeMass n - primeMass (target D n)

theorem le_drop {i D : ℕ} (hi : i < D) (n : ℕ) :
    primeMass n - primeMass (n+i) ≤ drop D n :=
  sub_le_sub_left ((target_bounds (by omega : 0 < D) n).2.2 i hi) _

theorem drop_nonneg (D n : ℕ) : 0 ≤ drop D n := by
  rcases Nat.eq_zero_or_pos D with hz|hh
  · simp [drop,target,hz]
  · simpa only [Nat.add_zero,sub_self] using le_drop hh n

private def atom (a i : ℕ) : ℚ := if i = a then 1 else 0

private lemma atom_sum (S : Finset ℕ) (a : ℕ) :
    (∑ i ∈ S, atom a i) = if a ∈ S then 1 else 0 := by
  simp [atom]

private lemma atom_count (S P : Finset ℕ) :
    (∑ a ∈ S, if a ∈ P then (1:ℚ) else 0) ≤ P.card := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)

private noncomputable def flow (D : ℕ) (S : Finset ℕ) (i : ℕ) : ℚ :=
  (∑ a ∈ S, (atom a i - atom (target D a) i)) / D

private lemma flow_prefix {D : ℕ} (hd : 0 < D) (S : Finset ℕ) (N : ℕ) :
    |∑ i ∈ range N, flow D S i| ≤ 1 := by
  let F (a : ℕ) := (if a < N then (1:ℚ) else 0) - (if target D a < N then 1 else 0)
  have he : (∑ i ∈ range N, flow D S i) = (∑ a ∈ S, F a) / D := by
    unfold flow
    simp only [div_eq_mul_inv,← sum_mul]
    rw [sum_comm]
    simp only [sum_sub_distrib,atom_sum,mem_range,F]
  rw [he,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) D),
    div_le_iff₀ (by exact_mod_cast hd : (0:ℚ)<D),one_mul]
  have h (a : ℕ) (_ : a ∈ S) : |F a| ≤ if a ∈ Ico (N-D) N then (1:ℚ) else 0 := by
    obtain ⟨hl,hu,_⟩ := target_bounds hd a
    unfold F
    simp only [mem_Ico]
    split_ifs <;> first | norm_num1; done | omega
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h)).trans
    ((atom_count _ _).trans ?_)
  rw [Nat.card_Ico]
  exact Nat.cast_le.mpr (by omega)

private lemma flow_sparse {D : ℕ} (hd : 0 < D) (S : Finset ℕ) (N : ℕ) :
    (D:ℚ) * (∑ i ∈ range N, |flow D S i|) ≤ 2*N := by
  have hh (i : ℕ) (_ : i ∈ range N) : (D:ℚ)*|flow D S i| ≤
      ∑ a ∈ S, (atom a i + atom (target D a) i) := by
    unfold flow
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) D),
      mul_div_cancel₀ _ (by exact_mod_cast hd.ne' : (D:ℚ) ≠ 0)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    unfold atom
    split_ifs <;> norm_num
  rw [mul_sum]
  refine (sum_le_sum hh).trans ?_
  rw [sum_comm]
  have he (a : ℕ) (_ : a ∈ S) :
      (∑ i ∈ range N, (atom a i + atom (target D a) i)) ≤
        2*(if a ∈ range N then (1:ℚ) else 0) := by
    simp only [sum_add_distrib,atom_sum,mem_range]
    have hl := (target_bounds hd a).1
    split_ifs <;> first | norm_num1; done | omega
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((atom_count S (range N)).trans_eq (by rw [card_range]))
    (by norm_num)

private lemma sparse_mask {D : ℕ} (hd : 0 < D) (S : Finset ℕ) :
    Sparse (flow D S) 2 D := by
  refine ⟨⟨by norm_num,?_,fun N => (flow_prefix hd S N).trans (by norm_num)⟩,flow_sparse hd S⟩
  intro i
  have ht := (abs_sub _ _).trans (add_le_add (flow_prefix hd S (i+1)) (flow_prefix hd S i))
  rw [sum_range_succ,add_sub_cancel_left] at ht
  exact ht.trans (by norm_num)

private lemma flow_supported {X Y D : ℕ} (hd : 0 < D) :
    Supported (flow D (Ico X (Y-D))) X Y := by
  intro n hn
  rw [mem_Ico] at hn
  unfold flow
  rw [sum_eq_zero,zero_div]
  intro a ha
  obtain ⟨hl,hu⟩ := mem_Ico.mp ha
  obtain ⟨ha',hb',_⟩ := target_bounds hd a
  rw [atom,atom,if_neg (by omega),if_neg (by omega),sub_zero]

private lemma flow_drop {X Y D : ℕ} (hd : 0 < D) :
    (∑ n ∈ Ico X Y, flow D (Ico X (Y-D)) n * primeMass n) =
      (∑ n ∈ Ico X (Y-D), drop D n) / D := by
  have he (a : ℕ) (ha : a ∈ Ico X Y) : (∑ n ∈ Ico X Y, atom a n*primeMass n) = primeMass a := by
    simp [atom,ite_mul,ha]
  simp only [flow,div_eq_mul_inv,mul_right_comm _ ((D:ℚ)⁻¹),← sum_mul]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp ha
  obtain ⟨h₁,h₂,_⟩ := target_bounds hd a
  simp only [sub_mul,sum_sub_distrib]
  rw [he a (mem_Ico.mpr ⟨hl,by omega⟩),he _ (mem_Ico.mpr ⟨by omega,by omega⟩)]
  rfl

private lemma prime_rows {X Y k M D : ℕ} (hd : 0 < D) (hx : 2^k < X^2) (hy : Y^2 ≤ M) :
    (∑ p ∈ Ioc (2^k) M with p.Prime, label (flow D (Ico X (Y-D))) p/p) =
      ∑ n ∈ Ico X Y, flow D (Ico X (Y-D)) n * primeMass n := by
  rw [by_rows (flow_supported hd)]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have he : {m ∈ Ico (n^2) ((n+1)^2) | m ∈ (Ioc (2^k) M).filter Nat.Prime} =
      windowPrimes n := by
    ext p
    rw [mem_filter,mem_Ico,mem_filter,mem_Ioc,mem_windowPrimes, Nat.eq_sqrt']
    constructor
    · exact fun h => ⟨h.2.2,h.1⟩
    · rintro ⟨hp,hc⟩
      exact ⟨hc,⟨hx.trans_le ((Nat.pow_le_pow_left hl _).trans hc.1),
        hc.2.le.trans ((Nat.pow_le_pow_left hu _).trans hy)⟩,hp⟩
  rw [he]; rfl

/-- The sum of worst-row losses across the whole strip. -/
theorem total_drop {ε : ℚ} {D r A s t : ℕ}
    (hD : 0 < D) (hD' : D ≤ 2^r) (hA : 2 ≤ A) (hl : 20 ≤ r) (hr : r ≤ 2*A)
    (ht : (9+s)*2^r ≤ t) (ht' : t ≤ A*2^r) (he : 0 < ε)
    (h₁ : 2*(29+4*r) ≤ ε*2^r) (h₂ : 3981312000*(A:ℚ)^7 ≤ ε^2*2^r*D) :
    (∑ n ∈ Ico (2^t) (2^(2*t)-D), drop D n)
      ≤ (84*A/2^s + 50*A*ε)*D := by
  let X := (2:ℕ)^t
  let Y := (2:ℕ)^(2*t)
  have hk : 2^r < t := by
    have hh := Nat.mul_le_mul_right (2^r) (show 2 ≤ 9+s by omega)
    omega
  have hx : 2^(2^r) < X^2 :=
    (Nat.pow_lt_pow_right (by decide : 1 < 2) hk).trans_le (Nat.le_self_pow (by decide) _)
  have hh := prime_mask (sparse_mask hD (Ico X (Y-D))) hD hD' hA hl hr ht ht' he h₁
    (by norm_num; exact h₂) (flow_supported hD)
  rw [prime_rows hD hx (strip_endpoint ht'),flow_drop hD] at hh
  exact (div_le_iff₀ (by exact_mod_cast hD : (0:ℚ)<D)).mp
    (((le_abs_self _).trans hh).trans_eq (by ring))

/-- The dyadic blocks discard the last D starts in each block. -/
theorem dyadic_total (t D : ℕ) :
    (∑ j ∈ Ico t (2*t), ∑ n ∈ Ico (2^j) (2^(j+1)-D), drop D n) ≤
      ∑ n ∈ Ico (2^t) (2^(2*t)-D), drop D n := by
  let V (j : ℕ) := ∑ n ∈ Ico (2^t) (2^j-D), drop D n
  have hv : V t = 0 := by
    unfold V
    rw [Ico_eq_empty_of_le (Nat.sub_le _ _),sum_empty]
  have hsub (j : ℕ) (hj : j ∈ Ico t (2*t)) :
      (∑ n ∈ Ico (2^j) (2^(j+1)-D), drop D n) ≤ V (j+1)-V j := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (mem_Ico.mp hj).1
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j)
    by_cases h : 2^t ≤ 2^j-D
    · rw [le_sub_iff_add_le,add_comm]
      unfold V
      refine le_trans (add_le_add le_rfl ?_) (sum_Ico_consecutive (drop D) h
        (Nat.sub_le_sub_right he D)).le
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => by obtain ⟨hl,hu⟩ := mem_Ico.mp hi; exact mem_Ico.mpr ⟨by omega,hu⟩)
        fun _ _ _ => drop_nonneg _ _
    · unfold V
      rw [Ico_eq_empty_of_le (le_of_not_ge h),sum_empty,sub_zero]
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => by obtain ⟨hl,hu⟩ := mem_Ico.mp hi; exact mem_Ico.mpr ⟨by omega,hu⟩)
        fun _ _ _ => drop_nonneg _ _
  refine (sum_le_sum hsub).trans_eq ?_
  rw [sum_Ico_sub V (by omega),hv,sub_zero]

end Legendre.Oscillation
