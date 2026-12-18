import Legendre.PrimeMask

/-!
# Transport to the weakest cell

From each admissible start, move 1/D units of mass to a cell of least
reciprocal prime mass among the next D cells, including the start. Across
any cut, at most D starts can contribute. On any prefix of N cells, at
most N starts can contribute to the total absolute mass. This yields a
balanced mask which is additionally sparse by a factor D.
-/

open Finset
namespace Legendre.Oscillation

private noncomputable def target (g D n : ℕ) : ℕ :=
  if hd : 0 < D then
    n + Classical.choose (exists_min_image (range D) (fun i => cellMass g (n+i))
      (nonempty_range_iff.mpr hd.ne'))
  else n

private lemma target_bounds (g : ℕ) {D : ℕ} (hD : 0 < D) (n : ℕ) :
    n ≤ target g D n ∧ target g D n < n+D ∧
      ∀ i < D, cellMass g (target g D n) ≤ cellMass g (n+i) := by
  let h := exists_min_image (range D) (fun i => cellMass g (n+i)) (nonempty_range_iff.mpr hD.ne')
  obtain ⟨hl,hu⟩ := Classical.choose_spec h
  rw [target,dite_eq_left hD]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (mem_range.mp hl) n,
    fun i hi => hu i (mem_range.mpr hi)⟩

/-- Worst downward movement from a cell within the next D cells. -/
noncomputable def drop (g D n : ℕ) := cellMass g n - cellMass g (target g D n)

theorem le_drop (g : ℕ) {i D : ℕ} (hi : i < D) (n : ℕ) :
    cellMass g n - cellMass g (n+i) ≤ drop g D n :=
  sub_le_sub_left ((target_bounds g (by omega : 0 < D) n).2.2 i hi) _

theorem drop_nonneg (g D n : ℕ) : 0 ≤ drop g D n := by
  rcases Nat.eq_zero_or_pos D with hz|hh
  · simp [drop,target,hz]
  · simpa only [Nat.add_zero,sub_self] using le_drop g hh n

private def atom (a i : ℕ) : ℚ := if i = a then 1 else 0

private lemma atom_sum (S : Finset ℕ) (a : ℕ) :
    (∑ i ∈ S, atom a i) = if a ∈ S then 1 else 0 := by
  simp [atom]

private lemma atom_count (S P : Finset ℕ) :
    (∑ a ∈ S, if a ∈ P then (1:ℚ) else 0) ≤ P.card := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)

private noncomputable def flow (g D : ℕ) (S : Finset ℕ) (i : ℕ) : ℚ :=
  (∑ a ∈ S, (atom a i - atom (target g D a) i)) / D

private lemma flow_prefix (g : ℕ) {D : ℕ} (hd : 0 < D) (S : Finset ℕ) (N : ℕ) :
    |∑ i ∈ range N, flow g D S i| ≤ 1 := by
  let F (a : ℕ) := (if a < N then (1:ℚ) else 0) - (if target g D a < N then 1 else 0)
  have he : (∑ i ∈ range N, flow g D S i) = (∑ a ∈ S, F a) / D := by
    unfold flow
    simp only [div_eq_mul_inv,← sum_mul]
    rw [sum_comm]
    simp only [sum_sub_distrib,atom_sum,mem_range,F]
  rw [he,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) D),
    div_le_iff₀ (by exact_mod_cast hd : (0:ℚ)<D),one_mul]
  have h (a : ℕ) (_ : a ∈ S) : |F a| ≤ if a ∈ Ico (N-D) N then (1:ℚ) else 0 := by
    obtain ⟨hl,hu,_⟩ := target_bounds g hd a
    unfold F
    simp only [mem_Ico]
    split_ifs <;> first | norm_num1; done | omega
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h)).trans
    ((atom_count _ _).trans ?_)
  rw [Nat.card_Ico]
  exact Nat.cast_le.mpr (by omega)

private lemma flow_sparse (g : ℕ) {D : ℕ} (hd : 0 < D) (S : Finset ℕ) (N : ℕ) :
    (D:ℚ) * (∑ i ∈ range N, |flow g D S i|) ≤ 2*N := by
  have hh (i : ℕ) (_ : i ∈ range N) : (D:ℚ)*|flow g D S i| ≤
      ∑ a ∈ S, (atom a i + atom (target g D a) i) := by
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
      (∑ i ∈ range N, (atom a i + atom (target g D a) i)) ≤
        2*(if a ∈ range N then (1:ℚ) else 0) := by
    simp only [sum_add_distrib,atom_sum,mem_range]
    have hl := (target_bounds g hd a).1
    split_ifs <;> first | norm_num1; done | omega
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((atom_count S (range N)).trans_eq (by rw [card_range]))
    (by norm_num)

private lemma sparse_mask (g : ℕ) {D : ℕ} (hd : 0 < D) (S : Finset ℕ) :
    Narrow (flow g D S) 2 D := by
  refine ⟨⟨⟨by norm_num,?_⟩,fun N => (flow_prefix g hd S N).trans (by norm_num)⟩,flow_sparse g hd S⟩
  intro i
  have ht := (abs_sub _ _).trans (add_le_add (flow_prefix g hd S (i+1)) (flow_prefix g hd S i))
  rw [sum_range_succ,add_sub_cancel_left] at ht
  exact ht.trans (by norm_num)

private lemma flow_supported (g : ℕ) {X Y D : ℕ} (hd : 0 < D) :
    Supported (flow g D (Ico X (Y-D))) X Y := by
  intro n hn
  rw [mem_Ico] at hn
  unfold flow
  rw [sum_eq_zero,zero_div]
  intro a ha
  obtain ⟨hl,hu⟩ := mem_Ico.mp ha
  obtain ⟨ha',hb',_⟩ := target_bounds g hd a
  rw [atom,atom,ite_eq_right (by omega),ite_eq_right (by omega),sub_zero]

private lemma flow_drop (g : ℕ) {X Y D : ℕ} (hd : 0 < D) :
    (∑ n ∈ Ico X Y, flow g D (Ico X (Y-D)) n * cellMass g n) =
      (∑ n ∈ Ico X (Y-D), drop g D n) / D := by
  have he (a : ℕ) (ha : a ∈ Ico X Y) : (∑ n ∈ Ico X Y, atom a n*cellMass g n) = cellMass g a := by
    simp [atom,ite_mul,ha]
  simp only [flow,div_eq_mul_inv,mul_right_comm _ ((D:ℚ)⁻¹),← sum_mul]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp ha
  obtain ⟨h₁,h₂,_⟩ := target_bounds g hd a
  simp only [sub_mul,sum_sub_distrib]
  rw [he a (mem_Ico.mpr ⟨hl,by omega⟩),he _ (mem_Ico.mpr ⟨by omega,by omega⟩)]
  rfl

theorem prime_cells {X Y k M g : ℕ} (hg : 0 < g) {w : ℕ → ℚ}
    (hs : Supported w (g*X) (g*Y))
    (hx : 2^k < X^2) (hy : Y^2 ≤ M) :
    (∑ p ∈ Ioc (2^k) M with p.Prime,
      mark w g p/p) = ∑ n ∈ Ico (g*X) (g*Y), w n * cellMass g n := by
  have hx' : 0 < g*X := Nat.mul_pos hg (Nat.pos_of_ne_zero fun h => by simp [h] at hx)
  rw [by_cells hg hx' hs]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have he : {m ∈ cell g n | m ∈ (Ioc (2^k) M).filter Nat.Prime} = cellPrimes g n := by
    ext p
    rw [mem_filter,mem_filter,mem_Ioc,cellPrimes,mem_filter]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · rintro ⟨hc,hp⟩
      obtain ⟨ha,hb⟩ := (mem_cell hg (hx'.trans_le hl)).mp hc
      have ha' := (Nat.pow_le_pow_left hl 2).trans ha
      have hb' := hb.trans_le (Nat.pow_le_pow_left hu 2)
      rw [mul_pow] at ha' hb'
      exact ⟨hc,⟨hx.trans_le (Nat.le_of_mul_le_mul_left ha' (by positivity)),
        (Nat.lt_of_mul_lt_mul_left hb').le.trans hy⟩,hp⟩
  rw [he]; rfl

/-- The sum of worst-cell losses across the whole strip. -/
theorem total_drop {ε : ℚ} {D r A s t g : ℕ}
    (hg : 0 < g) (hg' : g ≤ 2^r)
    (hD : 0 < D) (hD' : D ≤ 2^r) (hA : 2 ≤ A) (hl : 20 ≤ r) (hr : r ≤ 2*A)
    (ht : (10+s)*2^r ≤ t) (ht' : t ≤ A*2^r) (he : 0 < ε)
    (h₁ : 2*(29+6*r) ≤ ε*2^r) (h₂ : 3981312000*(A:ℚ)^7 ≤ ε^2*2^r*D) :
    (∑ n ∈ Ico (g*2^t) (g*2^(2*t)-D), drop g D n)
      ≤ (120*A/2^s + 50*A*ε)*D := by
  let X := (2:ℕ)^t
  let Y := (2:ℕ)^(2*t)
  have hk : 2^r < t := by
    have hh := Nat.mul_le_mul_right (2^r) (show 2 ≤ 10+s by omega)
    omega
  have hx : 2^(2^r) < X^2 :=
    (Nat.pow_lt_pow_right (by decide : 1 < 2) hk).trans_le (Nat.le_self_pow (by decide) _)
  have hw := sparse_mask g hD (Ico (g*X) (g*Y-D))
  have hs : Supported (flow g D (Ico (g*X) (g*Y-D))) (g*X) (g*Y) := flow_supported g hD
  have hb : (2:ℚ) ≤ 2*2^(2^r:ℕ) := le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ (by norm_num))
  have hh := prime_mask hw.sparse (r:=r)
    ⟨⟨by positivity,fun n => (hw.bounded n).trans hb⟩,fun n => (hw.prefix_bound n).trans hb⟩
    hg hg' hD hD' hA hl hr ht ht' he h₁ (by norm_num; exact h₂) hs
  rw [prime_cells hg hs hx (strip_endpoint ht'),flow_drop g hD] at hh
  exact (div_le_iff₀ (by exact_mod_cast hD : (0:ℚ)<D)).mp
    (((le_abs_self _).trans hh).trans_eq (by ring))

/-- The dyadic blocks discard the last D starts in each block. -/
theorem dyadic_total (t D g : ℕ) :
    (∑ j ∈ Ico t (2*t), ∑ n ∈ Ico (g*2^j) (g*2^(j+1)-D), drop g D n) ≤
      ∑ n ∈ Ico (g*2^t) (g*2^(2*t)-D), drop g D n := by
  let V (j : ℕ) := ∑ n ∈ Ico (g*2^t) (g*2^j-D), drop g D n
  have hv : V t = 0 := by
    unfold V
    rw [Ico_eq_empty_of_le (Nat.sub_le _ _),sum_empty]
  have hsub (j : ℕ) (hj : j ∈ Ico t (2*t)) :
      (∑ n ∈ Ico (g*2^j) (g*2^(j+1)-D), drop g D n) ≤ V (j+1)-V j := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (mem_Ico.mp hj).1
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j)
    have hh' := Nat.mul_le_mul_left g hh
    have he' := Nat.mul_le_mul_left g he
    by_cases h : g*2^t ≤ g*2^j-D
    · rw [le_sub_iff_add_le,add_comm]
      unfold V
      refine le_trans (add_le_add le_rfl ?_) (sum_Ico_consecutive (drop g D) h
        (Nat.sub_le_sub_right he' D)).le
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => by obtain ⟨hl,hu⟩ := mem_Ico.mp hi; exact mem_Ico.mpr ⟨by omega,hu⟩)
        fun _ _ _ => drop_nonneg _ _ _
    · unfold V
      rw [Ico_eq_empty_of_le (le_of_not_ge h),sum_empty,sub_zero]
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => by obtain ⟨hl,hu⟩ := mem_Ico.mp hi; exact mem_Ico.mpr ⟨by omega,hu⟩)
        fun _ _ _ => drop_nonneg _ _ _
  refine (sum_le_sum hsub).trans_eq ?_
  rw [sum_Ico_sub V (by omega),hv,sub_zero]

end Legendre.Oscillation
