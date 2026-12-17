import Legendre.FactorShell
import Legendre.Rough
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# An elementary lower bound for the Euler product of the sieve

Take the finite set of S-smooth numbers up to 2^t, with reciprocal mass
and the taper (t−⌊log₂ m⌋)₊/m. On adjoining a prime p, multiplication by p
keeps the same labels; the overflow has zero taper. Thus the product
density times the tapered mass loses at most (⌊log₂ p⌋+1)/(p−1). Choosing
t=2k and comparing to the harmonic triangle gives the asserted bound.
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

private theorem scale_taper {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (t : ℕ) :
    taper t m ≤ p * taper t (p*m) + ((Nat.log 2 p:ℚ)+1) * (1/(m:ℚ)) := by
  have hh : Nat.log 2 (p*m) < Nat.log 2 p + 1 + (Nat.log 2 m + 1) := by
    apply Nat.log_lt_of_lt_pow (Nat.mul_pos hp hm).ne'
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p) hm).trans_le
      (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le)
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
      · rw [if_pos h,show t+1-Nat.log 2 m = t-Nat.log 2 m+1 by omega,Nat.cast_add,Nat.cast_one]
        ring
      rw [if_neg h,Nat.sub_eq_zero_of_le (by omega : t + 1 ≤ Nat.log 2 m),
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

private theorem cost_le {p : ℕ} (hp : p.Prime) {c f : ℚ} (hc : 0 ≤ c)
    (h₁ : (Nat.log 2 p:ℚ)+1 ≤ c * Nat.log 2 p)
    (h₂ : (p:ℚ) ≤ c * (p-1)) (h₃ : c^2 ≤ f) :
    cost p ≤ f * ((Nat.log 2 p:ℚ) / p) := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have hpos : (0:ℚ) < p := zero_lt_one.trans hp'
  have hp1 : (0:ℚ) < p-1 := sub_pos.mpr hp'
  rw [cost,← mul_div_assoc,div_le_div_iff₀ hp1 hpos]
  calc
    _ ≤ c * Nat.log 2 p * (c * (p-1)) :=
      mul_le_mul h₁ h₂ hpos.le (by positivity)
    _ = c^2 * Nat.log 2 p * (p-1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₃ (by positivity)) hp1.le

set_option exponentiation.threshold 4096 in
private theorem cost_sum {k : ℕ} (hk : 1000000000 ≤ k) :
    (∑ p ∈ through (2^k), cost p) ≤ (5003/5000:ℚ)*k := by
  let S := through (2^k)
  let A := S.filter (· ≤ 2^4096)
  let B := S.filter (fun p => ¬p ≤ 2^4096)
  have ha : ∀ p ∈ A, p.Prime ∧ 2^0 < p ∧ p ≤ 2^4096 := by
    intro p h
    obtain ⟨hs,hu⟩ := mem_filter.mp h
    have hp := (mem_filter.mp hs).2
    exact ⟨hp,hp.one_lt,hu⟩
  have hb : ∀ p ∈ B, p.Prime ∧ 2^4096 < p ∧ p ≤ 2^k := by
    intro p h
    obtain ⟨hs,hl⟩ := mem_filter.mp h
    obtain ⟨hi,hp⟩ := mem_filter.mp hs
    exact ⟨hp,lt_of_not_ge hl,(mem_Ioc.mp hi).2⟩
  have hA : (∑ p ∈ A, cost p) ≤ 4*((4096:ℚ)-0+7/5) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_mass (by decide) ha) (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun p h => ?_
    have hp := (ha p h).1
    have he : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
    have hl : (1:ℚ) ≤ Nat.log 2 p := by
      exact_mod_cast (Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ p from hp.two_le))
    exact cost_le hp (by norm_num : (0:ℚ) ≤ 2) (by linarith) (by linarith) (by norm_num)
  have hB : (∑ p ∈ B, cost p) ≤ (2001/2000:ℚ)*(k-4096+7/5) := by
    have hu := log_mass (by omega : 4096 ≤ k) hb
    norm_num only [Nat.cast_ofNat] at hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun p h => ?_
    obtain ⟨hp,hp',_⟩ := hb p h
    have he : (4097:ℚ) ≤ p := by
      exact_mod_cast (show 4096+1 ≤ p from Nat.succ_le_of_lt (lt_of_le_of_lt
        (show 2^12 ≤ 2^4096 from Nat.pow_le_pow_right (by decide) (by decide)) hp'))
    have hl : (4096:ℚ) ≤ Nat.log 2 p := by
      exact_mod_cast (Nat.le_log_of_pow_le (by decide : 1 < 2) hp'.le)
    exact cost_le hp (by norm_num : (0:ℚ) ≤ 4097/4096)
      (by linarith only [hl]) (by linarith only [he]) (by norm_num)
  rw [← sum_filter_add_sum_filter_not S (· ≤ 2^4096)]
  change (∑ p ∈ A, cost p) + (∑ p ∈ B, cost p) ≤ _
  have hk' : (1000000000:ℚ) ≤ k := by exact_mod_cast hk
  linarith only [hA,hB,hk']

/-- Uniform lower bound for the complete sieve density, with binary logs. -/
theorem euler_lower {k : ℕ} (hk : 1000000000 ≤ k) :
    1 ≤ (139/100:ℚ)*k*density (through (2^k)) := by
  let S := through (2^k)
  have hS : primes S := fun _ h => (mem_filter.mp h).2
  have hd := (density_pos hS).le
  have ht := triangle (B := smooth S (2*k)) (fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).1) (2*k)
  have hu := (smooth_budget (2*k) hS).2
  have hs : (∑ p ∈ S, cost p) ≤ (5003/5000:ℚ)*k := cost_sum hk
  have hk' : (1000000000:ℚ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℚ) < k := by linarith only [hk']
  push_cast at ht hu
  have hF : (∑ m ∈ smooth S (2*k), taper (2*k) m) ≤ (1389/1000:ℚ)*k*k := by
    linarith only [ht,mul_le_mul_of_nonneg_right hk' hk0.le,hk0]
  change 1 ≤ (139/100:ℚ)*k*density S
  apply le_of_mul_le_mul_left _ hk0
  linarith only [hu,hs,mul_le_mul_of_nonneg_left hF hd,mul_nonneg (sq_nonneg (k:ℚ)) hd]

/-- Turn a lower count relative to the sieve density into an absolute count. -/
theorem count_of_cost {s k x d c z : ℕ} {B : Finset ℕ}
    (hk : 1000000000 ≤ z*k) (hlog : s*k ≤ Nat.log 2 x)
    (hd : 139*z*d ≤ 100*c*s)
    (hcost : (x:ℚ)*density (through (2^(z*k))) ≤ d * (B.card : ℚ)) :
    x ≤ c * Nat.log 2 x * B.card := by
  have he : 1 ≤ (139/100:ℚ) * ((z:ℚ)*(k:ℚ)) * density (through (2^(z*k))) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      euler_lower hk
  have hq : (100:ℚ)*x ≤ 139*z*d*k*B.card := by
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg x),
      mul_le_mul_of_nonneg_left hcost (mul_nonneg (Nat.cast_nonneg z) (Nat.cast_nonneg k))]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 100)
  calc
    _ ≤ 139*z*d*k*B.card := by exact_mod_cast hq
    _ ≤ 100*c*s*k*B.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
    _ = 100 * (c * (s*k) * B.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog))

end Legendre.Mertens
