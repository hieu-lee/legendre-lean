import Legendre.PrimeVariation
import Legendre.BandDensity

/-!
# Consecutive runs of prime-rich square windows

A large drop in the number of primes between the start of a run and
any later row costs a definite amount of reciprocal-mass variation.
Summing those costs over candidate starts loses at most the length of
the run. On the quiet scales this leaves a positive fraction of starts.
-/

open Finset
namespace Legendre.Oscillation
open Density

/-- Starts in [x,2x) of K consecutive rows entirely in the band, every
one containing at least x / (3 (⌊log₂ x⌋ + 2)) primes. -/
def runStarts (x K : ℕ) :=
  {n ∈ Ico x (2*x) | n+K ≤ 2*x ∧ ∀ i ∈ range K,
    x ≤ 3*(Nat.log 2 x+2)*(windowPrimes (n+i)).card}

private def cost (K n : ℕ) := ∑ i ∈ range K, movement (n+i)

private lemma cost_nonneg (K n : ℕ) : 0 ≤ cost K n :=
  sum_nonneg fun _ _ => abs_nonneg _

private lemma cost_drop {i K : ℕ} (hi : i < K) (n : ℕ) :
    primeMass n - primeMass (n+i) ≤ cost K n := by
  calc
    _ = ∑ j ∈ range i, (primeMass (n+j)-primeMass (n+j+1)) := by
      simpa only [Nat.add_zero,Nat.add_assoc] using
        (sum_range_sub' (fun j => primeMass (n+j)) i).symm
    _ ≤ ∑ j ∈ range i, movement (n+j) := sum_le_sum fun _ _ => le_abs_self _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hi.le) fun _ _ _ => abs_nonneg _

private lemma mass_lower (n : ℕ) :
    ((windowPrimes n).card:ℚ) ≤ ((n:ℚ)+1)^2 * primeMass n := by
  unfold primeMass size
  rw [mul_sum]
  calc
    _ = ∑ _ ∈ windowPrimes n, (1:ℚ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hl,hu⟩ := mem_filter.mp hp
      have hh := (mem_Ioo.mp hl).2
      rw [mul_one_div,le_div_iff₀ (by exact_mod_cast hu.pos : (0:ℚ)<p),one_mul]
      exact_mod_cast hh.le

private lemma mass_upper (n : ℕ) :
    (n:ℚ)^2 * primeMass n ≤ (windowPrimes n).card := by
  unfold primeMass size
  rw [mul_sum]
  calc
    _ ≤ ∑ _ ∈ windowPrimes n, (1:ℚ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hl,hu⟩ := mem_filter.mp hp
      have hh := (mem_Ioo.mp hl).1
      rw [mul_one_div,div_le_iff₀ (by exact_mod_cast hu.pos : (0:ℚ)<p),one_mul]
      exact_mod_cast hh.le
    _ = _ := by simp

private lemma card_drop {n x i K : ℕ} (hn : n < 2*x) (hi : i < K) :
    ((windowPrimes n).card:ℚ) ≤ (windowPrimes (n+i)).card + 4*(x:ℚ)^2*cost K n := by
  by_cases hz : i = 0
  · rw [hz,Nat.add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (cost_nonneg _ _))
  have hl : (n:ℚ)+1 ≤ ↑(n+i) := by exact_mod_cast (show n+1 ≤ n+i by omega)
  have hu : (n:ℚ)+1 ≤ 2*x := by exact_mod_cast hn
  have hp : 0 ≤ primeMass (n+i) := by
    unfold primeMass size
    exact sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ((n:ℚ)+1)^2*primeMass n := mass_lower n
    _ ≤ ((n:ℚ)+1)^2*(primeMass (n+i)+cost K n) :=
      mul_le_mul_of_nonneg_left (by linarith only [cost_drop hi n]) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_add]
      refine add_le_add (le_trans ?_ (mass_upper (n+i))) ?_
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl _) hp
      · exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hu 2).trans_eq
          (by ring)) (cost_nonneg _ _)

private def anchors (x : ℕ) :=
  {n ∈ Ico x (2*x) | 12*x ≤ 35*(Nat.log 2 x+2)*(windowPrimes n).card}

private lemma anchor_run {n x K : ℕ} (hn : n ∈ anchors x) (hK : n+K ≤ 2*x)
    (hc : 500*(x:ℚ)*(Nat.log 2 x+2)*cost K n ≤ 1) :
    n ∈ runStarts x K := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨ha,hK,fun i hi => ?_⟩
  have h₁ : 12*(x:ℚ) ≤ 35*((Nat.log 2 x:ℚ)+2)*(windowPrimes n).card := by exact_mod_cast hb
  have h₂ := mul_le_mul_of_nonneg_left (card_drop (mem_Ico.mp ha).2 (mem_range.mp hi))
    (show (0:ℚ) ≤ (Nat.log 2 x:ℚ)+2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg x)
  have h : (x:ℚ) ≤ 3*((Nat.log 2 x:ℚ)+2)*(windowPrimes (n+i)).card := by
    linarith only [h₁,h₂,h₃]
  exact_mod_cast h

private lemma total_cost {x K : ℕ} (S : Finset ℕ)
    (hS : ∀ n ∈ S, x ≤ n ∧ n+K < 2*x) :
    (∑ n ∈ S, cost K n) ≤ K * (∑ n ∈ Ico x (2*x-1), movement n) := by
  unfold cost
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ range K, ∑ n ∈ Ico x (2*x-1), movement n := by
      refine sum_le_sum fun i hi => ?_
      let f (n : ℕ) := n+i
      have hinj : Set.InjOn f (↑S) := by
        intro a ha b hb he
        exact Nat.add_right_cancel he
      have hsub : S.image f ⊆ Ico x (2*x-1) := by
        intro j hj
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
        obtain ⟨hl,hu⟩ := hS n hn
        have hh := mem_range.mp hi
        unfold f
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      rw [← sum_image (f := movement) hinj]
      exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]

private lemma loss_count {x K : ℕ}
    (h : 100000000*(K:ℚ)*((Nat.log 2 x:ℚ)+2)*
      (∑ n ∈ Ico x (2*x-1), movement n) ≤ 3) :
    10000 * ((anchors x).filter (fun n => n+K < 2*x) \ runStarts x K).card ≤ x := by
  let S := (anchors x).filter (fun n => n+K < 2*x) \ runStarts x K
  have hs (n : ℕ) (hn : n ∈ S) : x ≤ n ∧ n+K < 2*x := by
    obtain ⟨ha,hb⟩ := mem_filter.mp (mem_sdiff.mp hn).1
    exact ⟨(mem_Ico.mp (mem_filter.mp ha).1).1,hb⟩
  let a := 500*(x:ℚ)*((Nat.log 2 x:ℚ)+2)
  have he (n : ℕ) (hn : n ∈ S) : 1 ≤ a*cost K n := by
    obtain ⟨hh,hno⟩ := mem_sdiff.mp hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hh
    exact le_of_not_gt fun h' => hno (anchor_run ha hb.le h'.le)
  have ht : (S.card:ℚ) ≤ a*((K:ℚ)*(∑ n ∈ Ico x (2*x-1), movement n)) := by
    have hh := sum_le_sum he
    rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (total_cost S hs) (by unfold a; positivity))
  have hd : 10000*(S.card:ℚ) ≤ x := by
    unfold a at ht
    linarith only [ht,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg x),Nat.cast_nonneg (α:=ℚ) x]
  exact_mod_cast hd

private lemma many_starts {x K : ℕ} (hx : 4096 ≤ Nat.log 2 x+2) (hk : 10000*K ≤ x)
    (h : 100000000*(K:ℚ)*((Nat.log 2 x:ℚ)+2)*
      (∑ n ∈ Ico x (2*x-1), movement n) ≤ 3) :
    x < 4*(runStarts x K).card := by
  let S := anchors x
  let C := S.filter (fun n => n+K < 2*x)
  have h₁ : 2509*x < 10000*S.card := anchor_density hx
  have h₂ : (S \ C).card ≤ K := by
    have hsub : S \ C ⊆ Ico (2*x-K) (2*x) := by
      intro n hn
      obtain ⟨hm,hc⟩ := mem_sdiff.mp hn
      have hu := (mem_Ico.mp (mem_filter.mp hm).1).2
      have hl : ¬n+K < 2*x := fun hh => hc (mem_filter.mpr ⟨hm,hh⟩)
      exact mem_Ico.mpr ⟨by omega,hu⟩
    exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  have h₃ : 10000*(C \ runStarts x K).card ≤ x := loss_count h
  have h₄ : S.card ≤ (S \ C).card + C.card :=
    (card_le_card (show S ⊆ (S \ C) ∪ C by
      intro n hn; simp only [mem_union,mem_sdiff]; tauto)).trans (card_union_le _ _)
  have h₅ : C.card ≤ (C \ runStarts x K).card + (runStarts x K).card :=
    (card_le_card (show C ⊆ (C \ runStarts x K) ∪ runStarts x K by
      intro n hn; simp only [mem_union,mem_sdiff]; tauto)).trans (card_union_le _ _)
  omega

/-- For every positive integer d and arbitrarily high dyadic bands,
more than one quarter of starts give K consecutive prime-rich windows,
where K grows at least as (log₂ x + 2)^(d/(4d+1)). Every run stays
within its own band. Starts need not be disjoint. -/
theorem power_runs (d N : ℕ) :
    ∃ j K : ℕ, N < j ∧ N < K ∧ (j+2)^d ≤ K^(4*d+1) ∧
      2^j < 4*(runStarts (2^j) K).card := by
  let R := 128+9*d+N
  have hr : 128 ≤ R := by unfold R; omega
  have hd : 9*d ≤ R := by unfold R; omega
  have hn : N < R := by unfold R; omega
  obtain ⟨j,hj,hj',hk,hpow,h⟩ := quiet_band d R hr hd
  refine ⟨j,2^(R^2),hn.trans_le hj,?_,hpow,?_⟩
  · exact (hn.trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans Nat.lt_two_pow_self
  refine many_starts ?_ hk ?_
  · rw [Nat.log_pow (by decide : 1 < 2)]
    omega
  · rw [Nat.log_pow (by decide : 1 < 2),Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_succ' 2 j] at h
    exact h

/-- Arbitrarily long runs of *consecutive* square windows with arbitrarily
many primes in every window, arbitrarily far out. -/
theorem consecutive_many_primes (M N k : ℕ) :
    ∃ n : ℕ, N < n ∧ ∀ i < M, k < (windowPrimes (n+i)).card := by
  obtain ⟨j,K,hj,hK,_,hc⟩ := power_runs 1 (M+N+10*k+4)
  have hcard : 0 < (runStarts (2^j) K).card :=
    Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hc.le)
  obtain ⟨n,hn⟩ := card_pos.mp hcard
  obtain ⟨hx,_,hp⟩ := mem_filter.mp hn
  refine ⟨n,((show N < j by omega).trans Nat.lt_two_pow_self).trans_le (mem_Ico.mp hx).1,?_⟩
  intro i hi
  have hh := hp i (mem_range.mpr (by omega))
  rw [Nat.log_pow (by decide : 1 < 2)] at hh
  have hs : j^2 ≤ 2^j := by
    have hl : 4 ≤ j := by omega
    clear * - hl
    induction j,hl using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ 2 j]
      nlinarith
  have hb : 3*(j+2)*k < 2^j := by
    refine lt_of_lt_of_le ?_ hs
    nlinarith only [Nat.mul_le_mul_right (j+2) hj, Nat.zero_le (M*(j+2)), Nat.zero_le (N*(j+2)),
      Nat.zero_le (j*j), Nat.zero_le (k*j), Nat.zero_le k, Nat.zero_le j]
  exact Nat.lt_of_mul_lt_mul_left (hb.trans_le hh)

end Legendre.Oscillation
