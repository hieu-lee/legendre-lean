import Legendre.FactorShell
import Legendre.Rough
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Factorization

/-!
# A lower sieve-density bound from a clipped harmonic triangle

For an even cutoff exponent 2k use the taper (5k−⌊log₂ m⌋)₊/m.
Adding a prime to the set of allowable factors costs at most
(⌊log₂ p⌋+1)/(p−1). The triangle upper estimate is sharpened by
reserving disjoint classes p·m with p > 2^(2k) and m ≤ 2^(2k).
A factorial bound controls the first three moments of the binary
length still available after assigning p. A tangent minorant pays
for both the reciprocal and the clipping of the cofactor interval.
-/

namespace Legendre.Mertens
open Finset Rough FactorShell

private def smooth (S : Finset ℕ) (t : ℕ) :=
  (Ioc 0 (2^t)).filter fun m => ∀ p ∈ m.primeFactors, p ∈ S

private def taper (t m : ℕ) : ℚ := ((t-Nat.log 2 m:ℕ):ℚ)/m

private def cost (p : ℕ) : ℚ := ((Nat.log 2 p:ℚ)+1)/((p:ℚ)-1)

private theorem decomposition {S : Finset ℕ} (t : ℕ) {p : ℕ}
    (hp : p.Prime) (hne : p ∉ S) :
    let A := smooth S t
    let B := smooth (insert p S) t
    let C := B.image (p * ·)
    B ⊆ A ∪ C ∧ Disjoint A C ∧ (∀ m ∈ A ∪ C, m ∉ B → taper t m = 0) := by
  let A := smooth S t
  let B := smooth (insert p S) t
  let C := B.image (p * ·)
  refine ⟨?_,?_,?_⟩
  · intro m hm
    obtain ⟨hi,hs⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    by_cases h : p ∣ m
    · obtain ⟨d,rfl⟩ := h
      have hd : 0 < d := Nat.pos_of_mul_pos_left hl
      apply mem_union_right
      refine mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hd,
        (Nat.le_mul_of_pos_left _ hp.pos).trans hu⟩,?_⟩,rfl⟩
      intro q hq
      obtain ⟨hq,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
      exact hs q (Nat.mem_primeFactors.mpr ⟨hq,dvd_mul_of_dvd_right hdiv p,hl.ne'⟩)
    · apply mem_union_left
      refine mem_filter.mpr ⟨hi,?_⟩
      intro q hq
      exact (mem_insert.mp (hs q hq)).resolve_left fun he =>
        h (he ▸ (Nat.mem_primeFactors.mp hq).2.1)
  · apply disjoint_left.mpr
    intro m hm h
    obtain ⟨d,_,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hs⟩ := mem_filter.mp hm
    exact hne (hs _ (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_right _ _,(mem_Ioc.mp hi).1.ne'⟩))
  · intro m h hn
    rcases mem_union.mp h with h|h
    · obtain ⟨hi,hs⟩ := mem_filter.mp h
      exact (hn (mem_filter.mpr ⟨hi,fun q hq => mem_insert_of_mem (hs q hq)⟩)).elim
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hs⟩ := mem_filter.mp hd
    have hl := (mem_Ioc.mp hi).1
    have hu : 2^t < p*d := by
      by_contra! h
      refine hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos hl,h⟩,?_⟩)
      intro q hq
      obtain ⟨hq,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
      rcases hq.dvd_mul.mp hdiv with h|h
      · exact mem_insert.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
      exact hs q (Nat.mem_primeFactors.mpr ⟨hq,h,hl.ne'⟩)
    simp only [taper,Nat.sub_eq_zero_of_le (Nat.le_log_of_pow_le (by decide : 1 < 2) hu.le),
      Nat.cast_zero,zero_div]

private theorem digit_bound {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    Nat.log 2 (p*m) < Nat.log 2 p + 1 + (Nat.log 2 m + 1) := by
    apply Nat.log_lt_of_lt_pow (Nat.mul_pos hp hm).ne'
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p) hm).trans_le
      (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le)

private theorem scale_taper {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (t : ℕ) :
    taper t m ≤ p * taper t (p*m) + ((Nat.log 2 p:ℚ)+1) * (1/(m:ℚ)) := by
  have hh := digit_bound hp hm
  have he : ((t-Nat.log 2 m:ℕ):ℚ) ≤ ((t-Nat.log 2 (p*m):ℕ):ℚ) + ((Nat.log 2 p:ℚ)+1) := by
    exact_mod_cast (show t-Nat.log 2 m ≤ t-Nat.log 2 (p*m)+(Nat.log 2 p+1) by omega)
  unfold taper
  rw [Nat.cast_mul]
  have hp' : 0 < (p:ℚ) := by exact_mod_cast hp
  have hm' : 0 < (m:ℚ) := by exact_mod_cast hm
  field_simp
  linarith only [he]

private theorem scalar_step {v p l a b c d t u : ℚ} (hv : 0 ≤ v) (hp : 1 < p)
    (hl : 0 ≤ l) (ha : v*a ≤ 1) (ht : t ≤ v*c+u)
    (hm : b ≤ a + b/p) (hf : d ≤ p*(d-c) + l*b) :
    (1-1/p)*v*b ≤ 1 ∧ t ≤ (1-1/p)*v*d + (l/(p-1)+u) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p-1 := sub_pos.mpr hp
  have hb : (1-1/p)*v*b ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hm hv
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [ha,hh]
  refine ⟨hb,?_⟩
  have h1 := mul_le_mul_of_nonneg_left hf (div_nonneg hv hp0.le)
  have h2 := mul_le_mul_of_nonneg_left hb (div_nonneg hl hp1.le)
  have h3 : l/(p-1)*((1-1/p)*v*b) = v/p*l*b := by field_simp
  rw [h3] at h2
  have h4 : v/p*(p*(d-c)+l*b) = v*(d-c)+v/p*l*b := by field_simp
  rw [h4] at h1
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2,ht]

private theorem smooth_budget {S : Finset ℕ} (t : ℕ) (hS : primes S) :
    density S * (∑ m ∈ smooth S t, 1/(m:ℚ)) ≤ 1 ∧
    (t:ℚ) ≤ density S * (∑ m ∈ smooth S t, taper t m) + ∑ p ∈ S, cost p := by
  induction S using Finset.induction_on with
  | empty =>
    have he : smooth ∅ t = {1} := by
      ext m
      constructor
      · intro hm
        obtain ⟨hi,hs⟩ := mem_filter.mp hm
        have h0 := (mem_Ioc.mp hi).1
        apply mem_singleton.mpr
        by_contra h
        exact notMem_empty _ (hs _ (Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime h,Nat.minFac_dvd m,h0.ne'⟩))
      · intro hm
        rw [mem_singleton.mp hm]
        simp [smooth,show 1 ≤ (2:ℕ)^t from one_le_pow₀ (by decide)]
    simp [he,density,taper]
  | @insert p S hne ih =>
    have hp := hS _ (mem_insert_self _ _)
    have hP : primes S := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨ha,ht⟩ := ih hP
    obtain ⟨hsub,hdis,hover⟩ := decomposition t hp hne
    let A := smooth S t
    let B := smooth (insert p S) t
    let C := B.image (p * ·)
    have hinj : Set.InjOn (p * ·) (↑B : Set ℕ) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
    have hm : (∑ m ∈ B, 1/(m:ℚ)) ≤
        (∑ m ∈ A, 1/(m:ℚ)) + (∑ m ∈ B, 1/(m:ℚ))/p := by
      refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans_eq ?_
      rw [sum_union hdis,sum_image hinj,div_eq_mul_inv (∑ m ∈ B, 1/(m:ℚ)),sum_mul]
      congr 1
      exact sum_congr rfl fun m _ => by rw [Nat.cast_mul]; ring
    have he : (∑ m ∈ B, taper t m) = (∑ m ∈ A, taper t m) + ∑ m ∈ B, taper t (p*m) := by
      rw [sum_subset hsub hover,sum_union hdis,sum_image hinj]
    have hf : (∑ m ∈ B, taper t m) ≤
        (p:ℚ)*((∑ m ∈ B, taper t m)-(∑ m ∈ A, taper t m)) +
        ((Nat.log 2 p:ℚ)+1)*(∑ m ∈ B,1/(m:ℚ)) := by
      rw [show (∑ m ∈ B, taper t m)-(∑ m ∈ A, taper t m) =
        ∑ m ∈ B, taper t (p*m) by linarith only [he], mul_sum,mul_sum,← sum_add_distrib]
      exact sum_le_sum fun m h => scale_taper hp.pos (mem_Ioc.mp (mem_filter.mp h).1).1 _
    rw [density_insert hne,sum_insert hne,cost]
    exact scalar_step (density_pos hP).le (by exact_mod_cast hp.one_lt)
      (by positivity) ha ht hm hf

private theorem harmonic (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ Ioc 0 n, 1/(m:ℝ)) ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h0 : 0 < (n:ℝ) := by exact_mod_cast hn
    have hh := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((n:ℝ)+1)/n)
    rw [Real.log_div (by positivity) h0.ne',inv_div,
      show 1 - (n:ℝ)/(n+1) = 1/(n+1) by field_simp; ring] at hh
    rw [sum_Ioc_succ_top (Nat.zero_le _),Nat.cast_succ]
    linarith only [ih,hh]

private theorem dyadic (j : ℕ) :
    (∑ m ∈ Ioc (0:ℕ) (2^j), 1/(m:ℚ)) ≤ 1 + (347/500:ℚ)*j := by
  have ht : Real.log 2 ≤ 347/500 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    have h : (2:ℚ) ≤ ∑ i ∈ range 8,(347/500:ℚ)^i/(Nat.factorial i:ℚ) := by decide +kernel
    have hh : ((2:ℚ):ℝ) ≤ ((∑ i ∈ range 8,(347/500:ℚ)^i/(Nat.factorial i:ℚ):ℚ):ℝ) :=
      by exact_mod_cast h
    push_cast at hh
    exact hh
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  have hh := harmonic (2^j) (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) j)]

private theorem triangle {B : Finset ℕ} (hB : ∀ m ∈ B, 0 < m) (t : ℕ) :
    (∑ m ∈ B, taper t m) ≤ t + (347/1000:ℚ)*t*(t+1) := by
  induction t with
  | zero => simp [taper]
  | succ t ih =>
    let A := B.filter (fun m => Nat.log 2 m ≤ t)
    have he : (∑ m ∈ B, taper (t+1) m) =
        (∑ m ∈ B, taper t m) + ∑ m ∈ A, 1/(m:ℚ) := by
      unfold A
      rw [sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      unfold taper
      by_cases h : Nat.log 2 m ≤ t
      · rw [ite_eq_left h,show t+1-Nat.log 2 m = t-Nat.log 2 m+1 by omega,Nat.cast_add,Nat.cast_one]
        ring
      rw [ite_eq_right h,Nat.sub_eq_zero_of_le (by omega : t + 1 ≤ Nat.log 2 m),
        Nat.sub_eq_zero_of_le (by omega : t ≤ Nat.log 2 m),add_zero]
    have hs : A ⊆ Ioc 0 (2^(t+1)) := by
      intro m hm
      obtain ⟨hb,hl⟩ := mem_filter.mp hm
      exact mem_Ioc.mpr ⟨hB _ hb, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le.trans
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hl))⟩
    have hh : (∑ m ∈ A, 1/(m:ℚ)) ≤ 1 + (347/500:ℚ)*(t+1) := by
      rw [← Nat.cast_one (R := ℚ),← Nat.cast_add]
      exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (dyadic (t+1))
    rw [he,Nat.cast_succ]
    linarith only [ih,hh]

/-- Group prime labels by dyadic ranges of their binary length. -/
private theorem reciprocal_floor (a : ℕ) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^(2^a)) :
    (∑ p ∈ P, 1/(p:ℚ)) ≤ 1 + 3*(a:ℚ) := by
  induction a generalizing P with
  | zero =>
    have hs : P ⊆ {2} := by
      intro p h
      obtain ⟨hp,hu⟩ := hp p h
      have := hp.two_le
      rw [pow_zero,pow_one] at hu
      exact mem_singleton.mpr (by omega)
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (by norm_num)
  | succ a ih =>
    let j := 2^a
    have hj : 0 < j := by unfold j; positivity
    have hh := ih (P := P.filter (· ≤ 2^j)) (fun p h =>
      ⟨(hp p (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩)
    have hu := reciprocal hj (show j ≤ j+j by omega)
      (P := P.filter (fun p => ¬p ≤ 2^j)) (by
        intro p h
        obtain ⟨he,hg⟩ := mem_filter.mp h
        obtain ⟨hp,hm⟩ := hp p he
        rw [pow_succ 2, Nat.mul_two] at hm
        exact ⟨hp, lt_of_not_ge hg, hm⟩)
    have hr : (((j+j-j+2:ℕ):ℚ)/j) ≤ 3 := by
      rw [div_le_iff₀ (by exact_mod_cast hj : 0 < (j:ℚ))]
      exact_mod_cast (show j+j-j+2 ≤ 3*j by omega)
    rw [← sum_filter_add_sum_filter_not P (· ≤ 2^j), Nat.cast_succ]
    linarith only [hh,hu.trans hr]

private theorem cost_sum {k : ℕ} (hk : 1000000 ≤ k) :
    (∑ p ∈ through (2^k), cost p) ≤ (5003/5000:ℚ)*k := by
  let S := through (2^k)
  let a := Nat.log 2 k
  have ha : 19 ≤ a := Nat.le_log_of_pow_le (by decide)
    (le_trans (by decide : 2^19 ≤ 1000000) hk)
  have he (j : ℕ) (hj : 19 ≤ j) : 16000*(j+2) ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  have hm : 16000*((a:ℚ)+2) ≤ k := by
    exact_mod_cast (he a ha).trans (Nat.pow_log_le_self 2 (show k ≠ 0 by omega))
  have hs : ∀ p ∈ S, p.Prime ∧ 2^0 < p ∧ p ≤ 2^k := by
    intro p h
    obtain ⟨hi,hp⟩ := mem_filter.mp h
    exact ⟨hp,hp.one_lt,(mem_Ioc.mp hi).2⟩
  have hd := log_mass (Nat.zero_le k) hs
  have hr := reciprocal_floor (a+1) (P:=S) (fun p h =>
    ⟨(hs p h).1, (hs p h).2.2.trans (Nat.pow_le_pow_right (by decide)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le)⟩)
  have hu : (∑ p ∈ S, cost p) ≤ (∑ p ∈ S, (Nat.log 2 p:ℚ)/p) +
      3 * ∑ p ∈ S, 1/(p:ℚ) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p h => ?_
    have hp := (hs p h).1
    have hg : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
    have hl : (Nat.log 2 p:ℚ)+1 ≤ p := by exact_mod_cast Nat.log_lt_self 2 hp.pos.ne'
    unfold cost
    have h₀ : (0:ℚ) < p := by linarith only [hg]
    have h₁ : (0:ℚ) < p-1 := by linarith only [hg]
    field_simp
    linarith only [hg,hl]
  rw [Nat.cast_zero] at hd
  rw [Nat.cast_succ] at hr
  change (∑ p ∈ S, cost p) ≤ _
  linarith only [hu,hd,hr,hm,Nat.cast_nonneg (α:=ℚ) a]

private theorem factorial_floor (j : ℕ) :
    2^((j-2)*2^j) ≤ Nat.factorial (2^j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, Nat.mul_two]
    have he : (j+1-2)*(2^j+2^j) ≤ (j-2)*2^j+j*2^j := by
      rw [← Nat.two_mul,← mul_assoc,← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans ?_
    rw [pow_add,pow_mul 2 j]
    exact (Nat.mul_le_mul ih (Nat.pow_le_pow_left (Nat.le_succ _) _)).trans
      Nat.factorial_mul_pow_le_factorial

/-- Count the binary digits of a factorial using upper bounds for the
multiplicities of its prime divisors. -/
private theorem cost_floor (j : ℕ) : (j:ℚ)-2 ≤ ∑ p ∈ through (2^j), cost p := by
  let N := 2^j
  let V := Nat.factorial N
  have he : V.primeFactors = through N := by
    ext p
    rw [Nat.mem_primeFactors, through, mem_filter, mem_Ioc]
    exact ⟨fun ⟨hp,hd,_⟩ => ⟨⟨hp.pos,hp.dvd_factorial.mp hd⟩,hp⟩,
      fun ⟨⟨_,hu⟩,hp⟩ => ⟨hp,hp.dvd_factorial.mpr hu,Nat.factorial_ne_zero N⟩⟩
  have hprod : ∏ p ∈ through N, p ^ (V.factorization p) = V := by
    rw [← he, ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero N)
  have hc : (j-2)*N ≤ ∑ p ∈ through N, (Nat.log 2 p+1)*V.factorization p := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← prod_pow_eq_pow_sum]
    refine (factorial_floor j).trans (hprod.symm.le.trans ?_)
    refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p _ => ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le _
  have hn : (0:ℚ) < N := by unfold N; positivity
  apply le_of_mul_le_mul_right _ hn
  have hu : (j:ℚ)-2 ≤ ((j-2:ℕ):ℚ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show j ≤ j-2+2 by omega)
  refine (mul_le_mul_of_nonneg_right hu hn.le).trans ?_
  rw [← Nat.cast_mul]
  refine (Nat.cast_le (α:=ℚ) |>.mpr hc).trans ?_
  rw [Nat.cast_sum,sum_mul]
  refine sum_le_sum fun p h => ?_
  have hp := (mem_filter.mp h).2
  have hv : (V.factorization p : ℚ) ≤ N / ((p:ℚ)-1) := by
    rw [← Nat.cast_one (R:=ℚ), ← Nat.cast_sub hp.one_lt.le]
    exact (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred hp N)).trans Nat.cast_div_le
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,cost,div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

private theorem harmonic_floor (n : ℕ) :
    Real.log ((n:ℝ)+1) ≤ ∑ m ∈ Ioc 0 n, 1/(m:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (0:ℝ) < n+1 := by positivity
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < ((n:ℝ)+1+1)/(n+1))
    rw [Real.log_div (by positivity) h.ne',
      show ((n:ℝ)+1+1)/(n+1)-1 = 1/(n+1) by field_simp; ring] at hh
    rw [sum_Ioc_succ_top (Nat.zero_le _),Nat.cast_succ]
    linarith only [ih,hh]

private theorem lower_dyadic (j : ℕ) :
    (69/100:ℚ)*j ≤ ∑ m ∈ Ioc 0 (2^j-1:ℕ), 1/(m:ℚ) := by
  have ht : (69/100:ℝ) ≤ Real.log 2 := by
    have hv : (5000/4973:ℝ)^128 ≤ 2 := by
      have hy := (Rat.cast_le (K:=ℝ)).mpr (show (5000/4973:ℚ)^128 ≤ 2 by decide +kernel)
      push_cast at hy
      exact hy
    have hu := Real.log_le_log (by positivity) hv
    rw [Real.log_pow] at hu
    have he := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 5000/4973)
    norm_num only [Nat.cast_ofNat] at hu
    linarith only [hu, he]
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  have hh := harmonic_floor (2^j-1)
  have he : (((2^j-1:ℕ):ℝ)+1) = 2^j := by
    exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^j from one_le_pow₀ (by decide)))
  rw [he, Real.log_pow] at hh
  exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans (by rwa [mul_comm])

private def area (k d : ℕ) := (d:ℚ)^2 - ((d - 2*k:ℕ):ℚ)^2

private theorem area_step (k d : ℕ) :
    area k (d+1)-area k d ≤ 2*((min (d+1) (2*k) : ℕ):ℚ) := by
  unfold area
  by_cases h : d+1 ≤ 2*k
  · rw [min_eq_left h,Nat.sub_eq_zero_of_le h,
      Nat.sub_eq_zero_of_le (by omega : d ≤ 2*k)]
    push_cast
    linarith
  · rw [min_eq_right (by omega),Nat.cast_sub (by omega : 2*k ≤ d+1),
      Nat.cast_sub (by omega : 2*k ≤ d)]
    push_cast
    linarith

private theorem lower_triangle (k d : ℕ) :
    (69/200:ℚ)*area k d ≤ ∑ m ∈ Ioc 0 (2^(2*k)), taper d m := by
  induction d with
  | zero => simp [taper,area]
  | succ d ih =>
    let a := min (d+1) (2*k)
    have hlo := lower_dyadic a
    have ha : a ≤ 2*k := min_le_right _ _
    have hb : a ≤ d+1 := min_le_left _ _
    have hs : Ioc 0 (2^a-1:ℕ) ⊆ Ioc 0 (2^(2*k)) := Ioc_subset_Ioc_right
      ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) ha))
    have hg : (∑ m ∈ Ioc 0 (2^a-1:ℕ), 1/(m:ℚ)) ≤
        ∑ m ∈ Ioc 0 (2^(2*k)), (taper (d+1) m - taper d m) := by
      have hh (m : ℕ) : 0 ≤ taper (d+1) m - taper d m := by
        unfold taper
        exact sub_nonneg.mpr (div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _))
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => hh m))
      refine sum_le_sum fun m h => ?_
      obtain ⟨hl,hu⟩ := mem_Ioc.mp h
      have hlog := Nat.log_lt_of_lt_pow hl.ne' ((show m < 2^a by omega).trans_le
        (Nat.pow_le_pow_right (by decide) hb))
      rw [taper,taper,show d+1-Nat.log 2 m = d-Nat.log 2 m+1 by omega,Nat.cast_succ]
      exact le_of_eq (by ring)
    rw [sum_sub_distrib] at hg
    have he : area k (d+1)-area k d ≤ 2*(a:ℚ) := area_step k d
    linarith only [hlo,hg,ih,he]

/-- Contribution of one prime larger than the cutoff. The cofactor
does not exceed the cutoff, so two such prime classes cannot overlap. -/
private def span (t p : ℕ) := t - (Nat.log 2 p+2)
private def excess (t p : ℕ) : ℚ := span t p

private theorem excess_nonneg (t p : ℕ) : 0 ≤ excess t p := Nat.cast_nonneg _

private def tailPrimes (k : ℕ) := through (2^(5*k)) \ through (2^(2*k))
private def multiples (k p : ℕ) := (Ioc 0 (2^(2*k))).image (p * ·)

private theorem mem_tail {p k : ℕ} (h : p ∈ tailPrimes k) :
    p.Prime ∧ 2^(2*k) < p := by
  obtain ⟨hp,hl⟩ := mem_sdiff.mp h
  have hh := (mem_filter.mp hp).2
  exact ⟨hh,lt_of_not_ge (fun he => hl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.pos,he⟩,hh⟩))⟩

private theorem multiple_floor {p k : ℕ} (h : p ∈ tailPrimes k) :
    (69/200:ℚ) * (area k (span (5*k) p) / p) ≤
      ∑ m ∈ multiples k p, taper (5*k) m := by
  have hp := (mem_tail h).1
  have he := lower_triangle k (span (5*k) p)
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right he (Nat.cast_nonneg p)).trans ?_
  rw [div_eq_mul_inv, sum_mul, multiples,
    sum_image (fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left hp.pos eq)]
  refine sum_le_sum fun m hm => ?_
  have hpos := (mem_Ioc.mp hm).1
  have hlog := digit_bound hp.pos hpos
  unfold taper
  rw [Nat.cast_mul,← div_eq_mul_inv,← div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by unfold span; omega)) (by positivity)

private theorem missing_triangle (k : ℕ) :
    (∑ m ∈ smooth (through (2^(2*k))) (5*k), taper (5*k) m) +
      (69/200:ℚ) * (∑ p ∈ tailPrimes k, area k (span (5*k) p) / p) ≤
      (5*k:ℕ) + (347/1000:ℚ)*(5*k:ℕ)*((5*k:ℕ)+1) := by
  let S := smooth (through (2^(2*k))) (5*k)
  let A := (tailPrimes k).biUnion (multiples k)
  have hdis : Disjoint S A := by
    refine disjoint_left.mpr fun m hm h => ?_
    obtain ⟨p,hp,hm'⟩ := mem_biUnion.mp h
    obtain ⟨hq,hh⟩ := mem_tail hp
    obtain ⟨e,_,he⟩ := mem_image.mp hm'
    obtain ⟨hi,hg⟩ := mem_filter.mp hm
    have hprime := hg p (Nat.mem_primeFactors.mpr
      ⟨hq, ⟨e,he.symm⟩, (mem_Ioc.mp hi).1.ne'⟩)
    exact hh.not_ge (mem_Ioc.mp (mem_filter.mp hprime).1).2
  have hinj : (↑(tailPrimes k) : Set ℕ).PairwiseDisjoint (multiples k) := by
    intro p hp q hq hpq
    refine disjoint_left.mpr fun m h₁ h₂ => ?_
    obtain ⟨e,_,he⟩ := mem_image.mp h₁
    obtain ⟨d,hd,hd'⟩ := mem_image.mp h₂
    obtain ⟨hpp,hbig⟩ := mem_tail hp
    have dv : p ∣ q*d := ⟨e,hd'.trans he.symm⟩
    rcases hpp.dvd_mul.mp dv with h|h
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hpp (mem_tail hq).1).mp h)
    · exact hbig.not_ge ((Nat.le_of_dvd (mem_Ioc.mp hd).1 h).trans (mem_Ioc.mp hd).2)
  have hpos : ∀ m ∈ S ∪ A, 0 < m := by
    intro m hm
    rcases mem_union.mp hm with h|h
    · exact (mem_Ioc.mp (mem_filter.mp h).1).1
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact Nat.mul_pos (mem_tail hp).1.pos (mem_Ioc.mp he).1
  have ht := triangle hpos (5*k)
  rw [sum_union hdis] at ht
  refine le_trans (add_le_add_right ?_ _) ht
  unfold A
  rw [mul_sum, sum_biUnion hinj]
  exact sum_le_sum fun _ hp => multiple_floor hp

/-- Weighted moments of the distance from the top binary scale. -/
private def moment (k t r : ℕ) := ∑ p ∈ tailPrimes k, excess t p ^ r * cost p

private theorem cost_nonneg {p k : ℕ} (h : p ∈ tailPrimes k) : 0 ≤ cost p := by
  have he : (1:ℚ) < p := by exact_mod_cast (mem_tail h).1.one_lt
  exact div_nonneg (by positivity) (sub_nonneg.mpr he.le)

private theorem next_excess {t p : ℕ} (h : Nat.log 2 p+2 ≤ t) :
    excess (t+1) p = excess t p+1 := by
  unfold excess span
  rw [show t+1-(Nat.log 2 p+2) = t-(Nat.log 2 p+2)+1 by omega,Nat.cast_succ]

private theorem moment_increments {k t : ℕ} (ht : t ≤ 5*k) :
    let M := moment k t
    let U := moment k (t+1)
    (t:ℚ)-4-(∑ p ∈ through (2^(2*k)), cost p) ≤ U 1 - M 1 ∧
    2*M 1 ≤ U 2 - M 2 ∧ 3*M 2 ≤ U 3 - M 3 := by
  intro M U
  have h₂ (p : ℕ) (hp : p ∈ tailPrimes k) :
      2 * excess t p ^ 1 * cost p ≤
        excess (t+1) p ^ 2 * cost p - excess t p ^ 2 * cost p ∧
      3 * excess t p ^ 2 * cost p ≤
        excess (t+1) p ^ 3 * cost p - excess t p ^ 3 * cost p := by
    have hc := cost_nonneg hp
    by_cases h : Nat.log 2 p+2 ≤ t
    · rw [next_excess h]
      constructor <;> linarith only [hc,mul_nonneg (excess_nonneg t p) hc]
    simp only [excess,span,Nat.sub_eq_zero_of_le (by omega : t+1 ≤ Nat.log 2 p+2),
      Nat.sub_eq_zero_of_le (by omega : t ≤ Nat.log 2 p+2),Nat.cast_zero]
    norm_num
  refine ⟨?_,?_,?_⟩
  · have hs : through (2^(t-2)) ⊆ through (2^(2*k)) ∪
        (tailPrimes k).filter (fun p => Nat.log 2 p+2 ≤ t) := by
      intro p hp
      by_cases h : p ∈ through (2^(2*k))
      · exact mem_union_left _ h
      obtain ⟨hi,hp⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      have hh : Nat.log 2 p < t-1 := by
        have h₀ : 2 ≤ t := by
          by_contra! hzero
          rw [show t-2 = 0 by omega,pow_zero] at hu
          exact hp.one_lt.not_ge hu
        exact Nat.log_lt_of_lt_pow hl.ne' (hu.trans_lt (Nat.pow_lt_pow_right
          (by decide : 1 < 2) (by omega)))
      have hp' : p ∈ through (2^(5*k)) := mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hl,hu.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩,hp⟩
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp',h⟩,by omega⟩)
    have hdis : Disjoint (through (2^(2*k)))
        ((tailPrimes k).filter (fun p => Nat.log 2 p+2 ≤ t)) := by
      exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_filter.mp h').1).2 h
    have he := (cost_floor (t-2)).trans
      (sum_le_sum_of_subset_of_nonneg hs (by
        intro p h _
        rcases mem_union.mp h with h|h
        · have hq : (1:ℚ) < p := by exact_mod_cast (mem_filter.mp h).2.one_lt
          exact div_nonneg (by positivity) (sub_nonneg.mpr hq.le)
        exact cost_nonneg (mem_filter.mp h).1))
    have heq : U 1 - M 1 = ∑ p ∈ tailPrimes k with Nat.log 2 p+2 ≤ t, cost p := by
      unfold U M moment
      rw [← sum_sub_distrib,sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : Nat.log 2 p+2 ≤ t
      · rw [ite_eq_left h,next_excess h]; ring
      rw [ite_eq_right h]
      simp [excess, span, Nat.sub_eq_zero_of_le (by omega : t+1 ≤ Nat.log 2 p+2),
        Nat.sub_eq_zero_of_le (by omega : t ≤ Nat.log 2 p+2)]
    rw [sum_union hdis] at he
    rw [heq]
    have hu : (t:ℚ) ≤ ((t-2:ℕ):ℚ)+2 := by exact_mod_cast (show t ≤ t-2+2 by omega)
    linarith only [he,hu]
  · unfold U M moment
    rw [mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun p hp => by rw [← mul_assoc]; exact (h₂ p hp).1
  · unfold U M moment
    rw [mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun p hp => by rw [← mul_assoc]; exact (h₂ p hp).2

private theorem moments {k : ℕ} (hk : 500000 ≤ k) :
    let M := moment k (5*k)
    (896/100:ℚ)*k^3 ≤ M 2 ∧ (2008/100:ℚ)*k^4 ≤ M 3 := by
  let A := (k:ℚ)/500
  have ha : 1 ≤ A := by
    have hh : (500000:ℚ) ≤ k := by exact_mod_cast hk
    unfold A
    linarith
  have hbase : 4 + (∑ p ∈ through (2^(2*k)), cost p) + (1/2:ℚ) ≤ 2*(k:ℚ) + A := by
    have hh : (500000:ℚ) ≤ k := by exact_mod_cast hk
    unfold A
    have hc := cost_sum (k:=2*k) (by omega)
    push_cast at hc
    linarith only [hc,hh]
  have low (r : ℕ) (hr : r ≤ 3*k) :
      let M := moment k (2*k+r)
      (r:ℚ)^2/2-A*r ≤ M 1 ∧
      (r:ℚ)^3/3-2*A*r^2 ≤ M 2 ∧
      (r:ℚ)^4/4-3*A*r^3 ≤ M 3 := by
    induction r with
    | zero =>
      have he (j : ℕ) : 0 ≤ moment k (2*k) j :=
        sum_nonneg fun p h => mul_nonneg (pow_nonneg (excess_nonneg _ _) _) (cost_nonneg h)
      simpa using And.intro (he 1) (And.intro (he 2) (he 3))
    | succ r ih =>
      obtain ⟨h₁,h₂,h₃⟩ := ih (by omega)
      obtain ⟨d₁,d₂,d₃⟩ := moment_increments (k:=k) (t:=2*k+r) (by omega)
      rw [← Nat.add_assoc]
      push_cast at d₁ ⊢
      have hh := Nat.cast_nonneg (α:=ℚ) r
      have hr₁ := mul_le_mul_of_nonneg_right ha hh
      have hr₂ := mul_le_mul_of_nonneg_right ha (sq_nonneg (r:ℚ))
      exact ⟨by linarith only [hbase,h₁,d₁],
        by linarith only [d₂,h₁,h₂,ha,hr₁,hh],
        by linarith only [d₃,h₂,h₃,ha,hr₁,hr₂,hh,sq_nonneg (r:ℚ)]⟩
  obtain ⟨_,h₂,h₃⟩ := low (3*k) le_rfl
  rw [show 2*k+3*k=5*k by omega] at h₂ h₃
  unfold A at h₂ h₃
  push_cast at h₂ h₃
  exact ⟨by linarith only [h₂, pow_nonneg (Nat.cast_nonneg (α:=ℚ) k) 3],
    by linarith only [h₃,pow_nonneg (Nat.cast_nonneg (α:=ℚ) k) 4]⟩

/-- Tangent minorant for the reciprocal, also paying for clipping
the cofactor interval at the original cutoff 2^(2k). -/
private theorem tangent {k g y z : ℚ} (hk : 0 ≤ k) (hz : 0 ≤ z)
    (hg : g+y = 5*k) (h : z = 0 ∨ z = y-2*k) :
    64*(y+5*k/4)*g*y^2 ≤ 625*k^2*(y^2-z^2) := by
  have he : (25*k*z)^2 ≤ (y*(8*y-15*k))^2 := by
    rcases h with h|h
    · rw [h,mul_zero,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · apply pow_le_pow_left₀ (by positivity)
      rw [h]
      linarith only [sq_nonneg (2*y-5*k)]
  rw [show g=5*k-y by linarith only [hg]]
  linarith only [he]

private theorem complement_term {k p : ℕ} (hk : 2 ≤ k) (hp : p ∈ tailPrimes k) :
    let y := excess (5*k) p
    64*(y^3 * cost p + (5*(k:ℚ)/4)*(y^2*cost p)) ≤
      625*(k:ℚ)^2*(area k (span (5*k) p)/p) := by
  intro y
  obtain ⟨hpr,hgt⟩ := mem_tail hp
  have hpq : (1:ℚ) < p := by exact_mod_cast hpr.one_lt
  let g := (Nat.log 2 p:ℚ)+2
  let z := ((span (5*k) p - 2*k:ℕ):ℚ)
  by_cases hv : Nat.log 2 p+2 ≤ 5*k
  · have hh : g+y = 5*(k:ℚ) := by
      unfold g y excess span
      rw [Nat.cast_sub hv]
      push_cast
      ring
    have hz : z = 0 ∨ z = y-2*k := by
      by_cases h : span (5*k) p ≤ 2*k
      · left; unfold z; rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
      right
      unfold y z excess
      rw [Nat.cast_sub (by omega : 2*k ≤ span (5*k) p)]
      push_cast
      rfl
    have ht (a : ℕ) (ha : 2 ≤ a) : 5*a ≤ 2^(2*a) := by
      induction a, ha using Nat.le_induction with
      | base => decide
      | succ a ha ih => rw [Nat.mul_succ 2, pow_add]; omega
    have he : g ≤ p := by
      unfold g
      exact_mod_cast (show Nat.log 2 p+2 ≤ p from hv.trans ((ht k hk).trans hgt.le))
    have hc : cost p * p ≤ g := by
      rw [cost,div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      unfold g at he ⊢
      linarith only [he]
    have hn : 0 ≤ y := excess_nonneg _ _
    have hq := mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ 64*(y+5*(k:ℚ)/4)*y^2)
    have hs := tangent (Nat.cast_nonneg k) (Nat.cast_nonneg _) hh hz
    change _ ≤ 625*(k:ℚ)^2*((y^2-z^2)/p)
    rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [hq,hs]
  · have he : span (5*k) p = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp [y,excess,area,he]

private theorem complement {k : ℕ} (hk : 500000 ≤ k) :
    (1105/1000:ℚ)*k^2 ≤
      (69/200:ℚ) * (∑ p ∈ tailPrimes k, area k (span (5*k) p) / p) := by
  let M := moment k (5*k)
  have he : 64*(M 3 + (5*(k:ℚ)/4)*M 2) ≤
      625*(k:ℚ)^2*(∑ p ∈ tailPrimes k, area k (span (5*k) p) / p) := by
    unfold M moment
    rw [mul_sum (tailPrimes k) _ (5*(k:ℚ)/4),← sum_add_distrib,mul_sum,mul_sum]
    exact sum_le_sum fun p hp => complement_term (by omega) hp
  obtain ⟨h₂,h₃⟩ := moments hk
  have hpos : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have h₂' := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 5*(k:ℚ)/4)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℚ)^2)
  unfold M at he
  linarith only [he,h₃,h₂',pow_nonneg hpos.le 4]

private theorem even_density {k : ℕ} (hk : 500000 ≤ k) :
    1 ≤ (1578/625:ℚ)*k*density (through (2^(2*k))) := by
  let S := through (2^(2*k))
  have hS : primes S := fun _ h => (mem_filter.mp h).2
  have hd := (density_pos hS).le
  have ht := missing_triangle k
  have hu := (smooth_budget (5*k) hS).2
  have hs : (∑ p ∈ S, cost p) ≤ (5003/5000:ℚ)*((2*k:ℕ):ℚ) := cost_sum (by omega)
  have hk' : (500000:ℚ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℚ) < k := by linarith only [hk']
  push_cast at ht hu hs
  have hF : (∑ m ∈ smooth S (5*k), taper (5*k) m) ≤ (7571/1000:ℚ)*k*k := by
    unfold S
    linarith only [ht,complement hk,mul_le_mul_of_nonneg_right hk' hk0.le,hk0]
  change 1 ≤ (1578/625:ℚ)*k*density S
  apply le_of_mul_le_mul_left _ hk0
  linarith only [hu,hs,mul_le_mul_of_nonneg_left hF hd,mul_nonneg (sq_nonneg (k:ℚ)) hd]

/-- Uniform lower bound for the complete sieve density, with binary logs. -/
theorem euler_lower {k : ℕ} (hk : 1000000 ≤ k) :
    1 ≤ (101/80:ℚ)*k*density (through (2^k)) := by
  let j := (k+1)/2
  have hj : 500000 ≤ j := by unfold j; omega
  have hsub : through (2^k) ⊆ through (2^(2*j)) := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans
      (Nat.pow_le_pow_right (by decide) (by unfold j; omega))⟩,hp⟩
  have hS : primes (through (2^(2*j))) := fun _ h => (mem_filter.mp h).2
  have hc : (1578/625:ℚ)*j ≤ (101/80:ℚ)*k := by
    have hh : (25248:ℚ)*j ≤ 12625*k := by
      exact_mod_cast (show 25248*j ≤ 12625*k by unfold j; omega)
    linarith only [hh]
  exact (even_density hj).trans (mul_le_mul hc (density_subset hS hsub)
    (density_pos hS).le (by positivity))

/-- Turn a lower count relative to the sieve density into an absolute count. -/
theorem count_of_cost {s k x d c z : ℕ} {B : Finset ℕ}
    (hk : 1000000 ≤ z*k) (hlog : s*k ≤ Nat.log 2 x)
    (hd : 101*z*d ≤ 80*c*s)
    (hcost : (x:ℚ)*density (through (2^(z*k))) ≤ d * (B.card : ℚ)) :
    x ≤ c * Nat.log 2 x * B.card := by
  have he : 1 ≤ (101/80:ℚ) * ((z:ℚ)*(k:ℚ)) * density (through (2^(z*k))) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      euler_lower hk
  have hq : (80:ℚ)*x ≤ 101*z*d*k*B.card := by
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg x),
      mul_le_mul_of_nonneg_left hcost (mul_nonneg (Nat.cast_nonneg z) (Nat.cast_nonneg k))]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 80)
  calc
    _ ≤ 101*z*d*k*B.card := by exact_mod_cast hq
    _ ≤ 80*c*s*k*B.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
    _ = 80 * (c * (s*k) * B.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog))

/-- Uniform complementary bound on the same integral log weights as
`FactorShell.log_mass`. Only the binary length of the upper exponent is lost. -/
theorem log_mass_lower {a b : ℕ} (hab : a ≤ b) :
    (b : ℚ) - a - 9 * Nat.log 2 b - 16 ≤
      ∑ p ∈ Ioc (2^a) (2^b) with p.Prime, (Nat.log 2 p : ℚ) / p := by
  let S := through (2^b)
  have hs : ∀ p ∈ S, p.Prime ∧ p ≤ 2^b :=
    fun p h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have hr := reciprocal_floor (Nat.log 2 b+1) (P:=S) (fun p h =>
    ⟨(hs p h).1,(hs p h).2.trans (Nat.pow_le_pow_right (by decide)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le)⟩)
  have hu : (∑ p ∈ S, cost p) ≤ (∑ p ∈ S, (Nat.log 2 p:ℚ)/p) +
      3 * ∑ p ∈ S, 1/(p:ℚ) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p h => ?_
    have hp := (hs p h).1
    have hg : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
    have hl : (Nat.log 2 p:ℚ)+1 ≤ p := by exact_mod_cast Nat.log_lt_self 2 hp.pos.ne'
    unfold cost
    have h₀ : (0:ℚ) < p := by linarith only [hg]
    have h₁ : (0:ℚ) < p-1 := by linarith only [hg]
    field_simp
    linarith only [hg,hl]
  have hi : ∀ p ∈ through (2^a), p.Prime ∧ 2^0 < p ∧ p ≤ 2^a :=
    fun p h => ⟨(mem_filter.mp h).2,(mem_filter.mp h).2.one_lt,
      (mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have hsub : through (2^a) ⊆ S := by
    intro p h
    obtain ⟨hp,_,hh⟩ := hi p h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,
      hh.trans (Nat.pow_le_pow_right (by decide) hab)⟩,hp⟩
  have he : (Ioc (2^a) (2^b)).filter Nat.Prime = S \ through (2^a) := by
    ext p
    simp only [S, through, mem_sdiff, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hl,hu⟩,hp⟩
      exact ⟨⟨⟨hp.pos,hu⟩,hp⟩,fun h => hl.not_ge h.1.2⟩
    · rintro ⟨⟨⟨hh,hu⟩,hp⟩,hf⟩
      exact ⟨⟨lt_of_not_ge (fun hm => hf ⟨⟨hh,hm⟩,hp⟩),hu⟩,hp⟩
  have hd := log_mass (Nat.zero_le a) hi
  rw [Nat.cast_zero] at hd
  rw [Nat.cast_succ] at hr
  rw [he]
  have hh : (b:ℚ)-2 ≤ ∑ p ∈ S, cost p := cost_floor b
  linarith only [hd,hu,hr,hh,sum_sdiff hsub (f:=fun p => (Nat.log 2 p:ℚ)/p)]

end Legendre.Mertens

namespace Legendre.Mertens
open Finset Rough

/-- Finite smooth reciprocal budget, independent of the truncation depth. -/
theorem finite_smooth_reciprocal {S : Finset ℕ} (T : ℕ) (hS : primes S) :
    density S * (∑ m ∈ Ioc 0 (2^T:ℕ) with (∀p ∈ m.primeFactors, p ∈ S), 1/(m:ℚ)) ≤ 1 :=
  (smooth_budget T hS).1

theorem harmonic_dyadic_upper (j : ℕ) :
    (∑ m ∈ Ioc 0 (2^j:ℕ), 1/(m:ℚ)) ≤ 1+(347/500:ℚ)*j := dyadic j

theorem harmonic_dyadic_lower (j : ℕ) :
    (69/100:ℚ)*j ≤ ∑ m ∈ Ioc 0 (2^j:ℕ), 1/(m:ℚ) :=
  (lower_dyadic j).trans (sum_le_sum_of_subset_of_nonneg
    (Ioc_subset_Ioc_right (Nat.sub_le _ _)) (fun _ _ _ => by positivity))

end Legendre.Mertens
