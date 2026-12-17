import Legendre.WeightedLabels
import Legendre.Buchstab
import Legendre.ShellSplit
import Legendre.Distribution

/-!
# Weighted cofactor schedule for two-almost-primes

All 48 shell prices and cutoffs are checked over the rationals. A row
records the largest first-coordinate exponent and the precision purchased
for its cofactor mask. Each row pays for exactly one aggregate divisor
error, independently of how many primes lie in that slice.
-/

open Finset
namespace Legendre.Two
open WeightedShell WeightedLabels Reciprocal Rough

private def edge (j : ℕ) :=
  ([9560,9426,9284,9176,9069,8962,8855,8712,8569,8426,8298,8119,
    7941,7763,7584,7405,7226,7048,6869,6690,6511,6333,6155,5976,
    5798,5619,5481,5367,5252,5138,5024,4909,4796,4681,4567,4452,
    4338,4224,4109,3995,3880,3766,3652,3538,3424,3276,3132,2990] : List ℕ).getD (min j 48) 2858

private def steps (j : ℕ) :=
  ([12,16,20,23,26,29,32,36,40,44,47,49,51,53,55,57,
    59,61,63,65,67,69,71,73,75,77,79,81,83,85,87,89,
    91,93,95,97,99,101,103,105,107,109,111,113,115,117,118,119] : List ℕ).getD j 0

private def exponent (j : ℕ) := (2858*steps j + 79)/40

private def quote (j : ℕ) : ℚ :=
  (([1412,2930,4100,5273,6460,7661,9289,10944,12627,14158,
    16339,18555,20822,23155,25544,27991,30485,33057,35698,38410,
    41182,44033,46984,50008,53144,55631,57732,59898,62093,64337,
    66652,68981,71408,73874,76424,79018,81681,84441,87255,90176,
    93158,96232,99403,102678,107097,111592,116232,120747] : List ℕ).getD j 0 : ℚ) / 100000

private def rate (j : ℕ) := 1 + LinearSieve.fee false (steps j)

private def toll (j : ℕ) :=
  quote j - 1 + (edge (j+1):ℚ)/9560 + 1/100000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem quote_test :
    ∀ j : Fin 48, 0 ≤ quote j ∧
      9560 / (edge (j.val+1):ℚ) ≤ ∑ t ∈ range 12, quote j ^ t / (Nat.factorial t : ℚ) := by
  decide +kernel

private theorem certificate :
    ∀ j : Fin 48, edge (j.val+1) ≤ edge j ∧ 2858 ≤ edge (j.val+1) ∧ edge j ≤ 9560 ∧
      2 ≤ steps j ∧ 2858*steps j + 40 ≤ 40*exponent j ∧
      ((4*edge j+5*exponent j+8 ≤ 50000 ∧ 2*edge j+exponent j+2 ≤ 20000) ∨
       (4*exponent j+5*edge j+8 ≤ 50000 ∧ 2*exponent j+edge j+2 ≤ 20000)) := by
  decide +kernel

private theorem price_test :
    0 ≤ rate 47 ∧ (∀ j : Fin 47, 0 ≤ rate j - rate (j.val+1)) ∧
    rate 47*toll 47 + ∑ j ∈ range 47, (rate j - rate (j+1))*toll j ≤ (84202/100000:ℚ) := by
  decide +kernel

private theorem antitone_edge : Antitone edge := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases hj : j < 48
  · exact (certificate ⟨j,hj⟩).1
  · unfold edge
    rw [min_eq_right (by omega : 48 ≤ j+1),min_eq_right (by omega : 48 ≤ j)]

private theorem component {k j : ℕ} (hk : 100000 ≤ k) (hj : j ≤ 47)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2^(edge (j+1)*k) < p) :
    budget P (9560*k) ≤ (9560:ℚ)*k*toll j := by
  obtain ⟨hl,hu⟩ := quote_test ⟨j,by omega⟩
  have hh : edge (j+1) ≤ edge j ∧ 2858 ≤ edge (j+1) ∧ edge j ≤ 9560 := by
    obtain ⟨h₁,h₂,h₃,_⟩ := certificate ⟨j,by omega⟩
    exact ⟨h₁,h₂,h₃⟩
  exact budget_quote hk (l:=edge (j+1)) (b:=9560) (by omega) (by omega) hl hu hp

private theorem schedule {k t j : ℕ} (hk : 2 ≤ k) (ht : 10000*k ≤ t) (hj : j ≤ 47) :
    2 ≤ steps j ∧ 2858*steps j + 40 ≤ 40*exponent j ∧
      admissible t k (edge j*k) (exponent j*k) := by
  have hstep (u v : ℕ) (h : 4*u+5*v+8 ≤ 50000 ∧ 2*u+v+2 ≤ 20000) :
      4*(u*k)+5*(v*k)+7*k+2 ≤ 5*t ∧ 2*(u*k)+v*k+2*k ≤ 2*t := by
    have h₁ := Nat.mul_le_mul_right k h.1
    have h₂ := Nat.mul_le_mul_right k h.2
    simp only [add_mul,mul_assoc] at h₁ h₂
    omega
  obtain ⟨_,_,_,hs,hv,h⟩ := certificate ⟨j,by omega⟩
  exact ⟨hs,hv,Or.imp (hstep _ _) (hstep _ _) h⟩

private def weight (k p : ℕ) : ℚ := fee (9560*k) p / (9560*(k:ℚ))

private theorem weight_bounds {k : ℕ} (hk : 0 < k) (p : ℕ) :
    0 ≤ weight k p ∧ |weight k p| ≤ 1 := by
  have hh : 0 ≤ weight k p := by unfold weight; positivity
  refine ⟨hh,?_⟩
  rw [abs_of_nonneg hh,weight,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.sub_le (9560*k) (Nat.log 2 p)

private theorem component_weight {k j : ℕ} (hk : 100000 ≤ k) (hj : j ≤ 47)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2^(edge (j+1)*k) < p)
    {M : ℚ} (hm : 0 ≤ M) :
    (∑ p ∈ P, M * (weight k p / p)) ≤ M * toll j := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hm
  have hk0 : 0 < k := by omega
  have h : (∑ p ∈ P, weight k p / p) = budget P (9560*k) / (9560*(k:ℚ)) := by
    unfold weight budget
    rw [div_eq_mul_inv (∑ p ∈ P, (fee (9560*k) p:ℚ) / p),sum_mul]
    exact sum_congr rfl fun _ _ => by rw [← div_eq_mul_inv,div_right_comm]
  rw [h, div_le_iff₀ (by positivity),mul_comm (toll j)]
  exact component hk hj hp

private theorem weighted_total {k : ℕ} (hk : 100000 ≤ k)
    {M : ℚ} (hm : 0 ≤ M) {a : ℕ → ℚ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2^(2858*k) < p ∧ p ≤ 2^(9560*k))
    (h : ∀ j ≤ 47, ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, p ≤ 2^(edge j*k)) →
      (∑ p ∈ Q, a p) ≤ rate j * M * (∑ p ∈ Q, weight k p / p) + M/100000) :
    (∑ p ∈ P, a p) ≤ (337/400:ℚ)*M := by
  let u := fun j => 2^(edge j*k)
  let b := fun p => M*(weight k p / p)
  have hu : Antitone u := fun _ _ hj =>
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k (antitone_edge hj))
  have hp₀ : ∀ p ∈ P, p ≤ u 0 := by
    intro p h
    change p ≤ 2^(edge 0*k)
    rw [show edge 0 = 9560 by decide]
    exact (hp p h).2.2
  have hs : ∀ j ≤ 47, ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, p ≤ u j) →
      (∑ p ∈ Q, a p) ≤ rate j * (∑ p ∈ Q, b p) + M/100000 := by
    intro j hj Q hq hb
    unfold b
    rw [← mul_sum,← mul_assoc]
    exact h j hj Q hq hb
  refine (LinearSieve.split_shell u rate a b P hu hp₀ hs).trans ?_
  have h₁ : ∑ p ∈ P, b p ≤ M*toll 47 := by
    apply component_weight hk le_rfl _ hm
    intro p h
    rw [show edge (47+1) = 2858 by decide]
    exact ⟨(hp p h).1,(hp p h).2.1⟩
  have h₂ : (∑ j ∈ range 47, (rate j - rate (j+1)) * ∑ p ∈ P with u (j+1) < p, b p)
      ≤ ∑ j ∈ range 47, (rate j - rate (j+1)) * (M*toll j) := by
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    apply mul_le_mul_of_nonneg_left _ (price_test.2.1 ⟨j,hj'⟩)
    apply component_weight hk hj'.le _ hm
    intro p h
    obtain ⟨hP,hcut⟩ := mem_filter.mp h
    exact ⟨(hp p hP).1,hcut⟩
  refine (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left h₁ price_test.1) h₂) _).trans ?_
  have he : (∑ j ∈ range 47, (rate j-rate (j+1)) * (M*toll j)) =
      M * ∑ j ∈ range 47, (rate j-rate (j+1)) * toll j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  norm_num only [Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left price_test.2.2 hm,hm]

/-- The same squarefree rough labels simultaneously carry almost all
of the sifted mass and a total Richert loss of at most 337/400 of the
normalizing mass times the binary cutoff. -/
theorem weighted_labels : ∃ K : ℕ, ∀ k n : ℕ, K ≤ k →
    2^(10000*k) ≤ n → n < 2^(10001*k) →
    let S := through (2^(2858*k))
    let A := (sift S (n^2) (n^2+2*n)).filter Squarefree
    let M := (2:ℚ)*n*density S
    (963/1000:ℚ)*M ≤ A.card ∧
    ((∑ m ∈ A, loss (2858*k) (9560*k) m : ℕ):ℚ) ≤ (9560:ℚ)*k*(337/400)*M := by
  obtain ⟨K,h⟩ := LinearSieve.lifted_base
  refine ⟨K+100000,?_⟩
  intro k n hk hn hu S A M
  obtain ⟨ha,hc⟩ := h k n (by omega) hn hu
  refine ⟨ha,?_⟩
  let P := shell (2858*k) (9560*k)
  let a := fun p => weight k p * (A.filter (p ∣ ·)).card
  have hm : 0 ≤ M := mul_nonneg (by positivity) (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have hp : ∀ p ∈ P, p.Prime ∧ 2^(2858*k) < p ∧ p ≤ 2^(9560*k) := by
    intro p h
    obtain ⟨hl,hu⟩ := mem_filter.mp h
    exact ⟨hu,mem_Ioc.mp hl⟩
  have ht : 10000*k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have htu : Nat.log 2 n ≤ 10001*k := by
    have := Nat.pow_log_le_self 2 (show n ≠ 0 from (lt_of_lt_of_le (by positivity) hn).ne')
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (this.trans_lt hu))
  have hs : (∑ p ∈ P, a p) ≤ (337/400:ℚ)*M := by
    apply weighted_total (by omega : 100000 ≤ k) hm hp
    intro j hj Q hq htop
    obtain ⟨hs,hv,hadm⟩ := schedule (by omega) ht hj
    have hpos : ∀ p ∈ Q, 0 < p ∧ 0 ≤ weight k p := fun p h =>
      ⟨(hp p (hq h)).1.pos,(weight_bounds (by omega) _).1⟩
    refine hc _ _ hs hv Q (weight k) hpos ?_
    exact LinearSieve.divisor_remainder (by omega) (lt_of_lt_of_le (by positivity) hn)
      htu hadm (fun p h => ⟨(hp p (hq h)).1.one_lt,htop p h⟩)
        (fun p _ => (weight_bounds (by omega) p).2)
  have he : ((∑ m ∈ A, loss (2858*k) (9560*k) m : ℕ):ℚ) =
      9560*(k:ℚ)*(∑ p ∈ P, a p) := by
    have hk0 : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
    rw [incidence,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    dsimp [a,weight]
    rw [Nat.cast_mul]
    field_simp
  rw [he,mul_assoc (9560*(k:ℚ)) (337/400:ℚ) M]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end Legendre.Two
