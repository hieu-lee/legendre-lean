import Legendre.PrimeScales
import Legendre.BandDensity

/-!
# Consecutive runs of prime-rich square windows

A drop in the number of primes between the start of a run and any later
row costs a definite amount of reciprocal prime mass. Sparse transport
bounds the total cost of all starts without paying for each shift.
-/

open Finset
namespace Legendre.Oscillation
open Density

/-- Starts in [x,2x) of K consecutive rows entirely in the band, every
one containing at least x / (3 (⌊log₂ x⌋ + 2)) primes. -/
def runStarts (x K : ℕ) :=
  {n ∈ Ico x (2*x) | n+K ≤ 2*x ∧ ∀ i ∈ range K,
    x ≤ 3*(Nat.log 2 x+2)*(windowPrimes (n+i)).card}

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
    ((windowPrimes n).card:ℚ) ≤ (windowPrimes (n+i)).card + 4*(x:ℚ)^2*drop K n := by
  by_cases hz : i = 0
  · rw [hz,Nat.add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (drop_nonneg _ _))
  have hl : (n:ℚ)+1 ≤ ↑(n+i) := by exact_mod_cast (show n+1 ≤ n+i by omega)
  have hu : (n:ℚ)+1 ≤ 2*x := by exact_mod_cast hn
  have hp : 0 ≤ primeMass (n+i) := by
    unfold primeMass size
    exact sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ((n:ℚ)+1)^2*primeMass n := mass_lower n
    _ ≤ ((n:ℚ)+1)^2*(primeMass (n+i)+drop K n) :=
      mul_le_mul_of_nonneg_left (by linarith only [le_drop hi n]) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_add]
      refine add_le_add (le_trans ?_ (mass_upper (n+i))) ?_
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl _) hp
      · exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hu 2).trans_eq
          (by ring)) (drop_nonneg _ _)

private def anchors (x : ℕ) :=
  {n ∈ Ico x (2*x) | 12*x ≤ 35*(Nat.log 2 x+2)*(windowPrimes n).card}

private lemma anchor_run {n x K : ℕ} (hn : n ∈ anchors x) (hK : n+K ≤ 2*x)
    (hc : 500*(x:ℚ)*(Nat.log 2 x+2)*drop K n ≤ 1) :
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

private lemma loss_count {x K : ℕ}
    (h : 100000000*((Nat.log 2 x:ℚ)+2)*
      (∑ n ∈ Ico x (2*x-K), drop K n) ≤ 3) :
    10000 * ((anchors x).filter (fun n => n+K < 2*x) \ runStarts x K).card ≤ x := by
  let S := (anchors x).filter (fun n => n+K < 2*x) \ runStarts x K
  have hs (n : ℕ) (hn : n ∈ S) : x ≤ n ∧ n+K < 2*x := by
    obtain ⟨ha,hb⟩ := mem_filter.mp (mem_sdiff.mp hn).1
    exact ⟨(mem_Ico.mp (mem_filter.mp ha).1).1,hb⟩
  let a := 500*(x:ℚ)*((Nat.log 2 x:ℚ)+2)
  have he (n : ℕ) (hn : n ∈ S) : 1 ≤ a*drop K n := by
    obtain ⟨hh,hno⟩ := mem_sdiff.mp hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hh
    exact le_of_not_gt fun h' => hno (anchor_run ha hb.le h'.le)
  have ht : (S.card:ℚ) ≤ a*(∑ n ∈ Ico x (2*x-K), drop K n) := by
    have hh := sum_le_sum he
    rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hh
    have hsub : S ⊆ Ico x (2*x-K) := fun n hn => by
      obtain ⟨hl,hu⟩ := hs n hn
      exact mem_Ico.mpr ⟨hl,by omega⟩
    exact hh.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => drop_nonneg _ _)) (by unfold a; positivity))
  have hd : 10000*(S.card:ℚ) ≤ x := by
    unfold a at ht
    linarith only [ht,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg x),Nat.cast_nonneg (α:=ℚ) x]
  exact_mod_cast hd

private lemma many_starts {x K : ℕ} (hx : 4096 ≤ Nat.log 2 x+2) (hk : 10000*K ≤ x)
    (h : 100000000*((Nat.log 2 x:ℚ)+2)*
      (∑ n ∈ Ico x (2*x-K), drop K n) ≤ 3) :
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

/-- Dyadic scales with at most a quarter of starts giving a full rich run. -/
def thinBands (t K : ℕ) :=
  {j ∈ Ico t (2*t) | 4*(runStarts (2^j) K).card ≤ 2^j}

/-- For each sufficiently large t, the same near-linear run length K
works at every dyadic exponent j in [t,2t) except at most t/⌊log₂ t⌋
of them. At each good exponent, more than one quarter of starts work. -/
theorem almost_all_bands {t : ℕ} (ht : 4096 ≤ Nat.log 2 t) :
    ∃ K : ℕ, Nat.log 2 t ≤ K ∧ t ≤ 2^201*K*(Nat.log 2 t)^12 ∧
      Nat.log 2 t * (thinBands t K).card ≤ t := by
  obtain ⟨K,hK,hs,hl,h⟩ := calibrated_drop ht
  refine ⟨K,hK,hl,?_⟩
  let V (j : ℕ) := ∑ n ∈ Ico (2^j) (2^(j+1)-K), drop K n
  have ht' := ht.trans (Nat.log_le_self _ _)
  have hp (j : ℕ) : 0 ≤ V j := sum_nonneg fun _ _ => drop_nonneg _ _
  have he (j : ℕ) (hj : j ∈ thinBands t K) : 1 ≤ 300000000*(t:ℚ)*V j := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hj
    obtain ⟨hc,hd⟩ := mem_Ico.mp ha
    refine le_of_not_gt fun h' => hb.not_gt (many_starts ?_
      (hs.trans (Nat.pow_le_pow_right (by decide) hc)) ?_)
    · rw [Nat.log_pow (by decide : 1 < 2)]
      omega
    · have h₁ : (j:ℚ)+2 ≤ 3*t := by exact_mod_cast (show j+2 ≤ 3*t by omega)
      rw [Nat.log_pow (by decide : 1 < 2)]
      unfold V at h' hp
      rw [pow_succ' 2 j] at h'
      have h₂ := mul_le_mul_of_nonneg_right h₁ (hp j)
      rw [pow_succ' 2 j] at h₂
      linarith only [h',h₂]
  have hcard : ((thinBands t K).card:ℚ) ≤ 300000000*t*(∑ j ∈ Ico t (2*t), V j) := by
    have hh := sum_le_sum he
    rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hp j)) (by positivity))
  have he' : (Nat.log 2 t:ℚ)*(thinBands t K).card ≤ t := by
    unfold V at hcard
    linarith only [mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg (Nat.log 2 t)),
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg t)]
  exact_mod_cast he'

private lemma some_band {t : ℕ} (ht : 4096 ≤ Nat.log 2 t) :
    ∃ j K : ℕ, j ∈ Ico t (2*t) ∧ Nat.log 2 t ≤ K ∧
      t ≤ 2^201*K*(Nat.log 2 t)^12 ∧ 2^j < 4*(runStarts (2^j) K).card := by
  obtain ⟨K,hk,hl,he⟩ := almost_all_bands ht
  have h : (thinBands t K).card < (Ico t (2*t)).card := by
    have hh := Nat.mul_le_mul_right (thinBands t K).card ht
    have ht' := ht.trans (Nat.log_le_self _ _)
    rw [Nat.card_Ico]
    omega
  obtain ⟨j,hj,hno⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨j,K,hj,hk,hl,lt_of_not_ge (fun hu => hno (mem_filter.mpr ⟨hj,hu⟩))⟩

private lemma exp_square {n : ℕ} (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

/-- On arbitrarily high bands the same length K works for more than a
quarter of starts and grows at least as (log₂ x + 2)^(d/(d+1)). -/
theorem power_runs (d N : ℕ) :
    ∃ j K : ℕ, N < j ∧ N < K ∧ (j+2)^d ≤ K^(d+1) ∧
      2^j < 4*(runStarts (2^j) K).card := by
  let b := 4096+300*d+N
  let L := (2:ℕ)^b
  let t := (2:ℕ)^L
  have hb : 4096 ≤ b := by unfold b; omega
  have hn : N < b := by unfold b; omega
  have hlog : Nat.log 2 t = L := Nat.log_pow (by decide : 1 < 2) L
  have hL : b < L := Nat.lt_two_pow_self
  obtain ⟨j,K,hj,hk,ht,hc⟩ := some_band (t:=t) (by rw [hlog]; omega)
  rw [hlog] at hk ht
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have hT : L < t := Nat.lt_two_pow_self
  refine ⟨j,K,by omega,by omega,?_,hc⟩
  have hk' : (2:ℕ)^L ≤ 2^(201+12*b)*K := by
    rw [pow_add,Nat.mul_comm 12 b,pow_mul 2 b]
    exact ht.trans_eq (Nat.mul_right_comm _ _ _)
  have hd : (203+12*b)*d + (201+12*b) ≤ L := by
    have h₁ : 203+12*b ≤ 13*b := by omega
    have h₂ : 13*(d+1) ≤ b := by unfold b; omega
    refine le_trans ?_ (exp_square (show 4 ≤ b by omega))
    nlinarith only [Nat.mul_le_mul_right d h₁,Nat.mul_le_mul_left b h₂,h₁]
  have hk'' : (2:ℕ)^((203+12*b)*d) ≤ K := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(201+12*b) by positivity)
    rw [← pow_add,Nat.mul_comm K]
    exact (Nat.pow_le_pow_right (by decide) hd).trans hk'
  have hj' : j+2 ≤ (2:ℕ)^(203+12*b)*K := by
    rw [show 203+12*b = 2+(201+12*b) by omega,pow_add, Nat.mul_assoc]
    exact (show j+2 ≤ 2^2*t by omega).trans (Nat.mul_le_mul_left _ hk')
  refine (Nat.pow_le_pow_left hj' d).trans ?_
  rw [mul_pow,← pow_mul,pow_succ' K d]
  exact Nat.mul_le_mul_right _ hk''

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
  have hs : j^2 ≤ 2^j := exp_square (by omega)
  have hb : 3*(j+2)*k < 2^j := by
    refine lt_of_lt_of_le ?_ hs
    nlinarith only [Nat.mul_le_mul_right (j+2) hj, Nat.zero_le (M*(j+2)), Nat.zero_le (N*(j+2)),
      Nat.zero_le (j*j), Nat.zero_le (k*j), Nat.zero_le k, Nat.zero_le j]
  exact Nat.lt_of_mul_lt_mul_left (hb.trans_le hh)

end Legendre.Oscillation
