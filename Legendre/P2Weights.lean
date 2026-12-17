import Legendre.WeightedLabels
import Legendre.Buchstab
import Legendre.ShellSplit
import Legendre.Distribution

/-!
# Weighted cofactor schedule for two-almost-primes

All 80 shell prices and cutoffs are checked over the rationals. A row
records the largest first-coordinate exponent and the precision purchased
for its cofactor mask. Each row pays for exactly one aggregate divisor
error, independently of how many primes lie in that slice.
-/

open Finset
namespace Legendre.Two
open WeightedShell WeightedLabels Reciprocal Rough

private def edge (j : ℕ) :=
  ([9370,9269,9206,9144,9081,9019,8956,8894,8831,8769,8706,8644,
    8581,8519,8456,8394,8331,8268,8206,8123,8060,7995,7883,7772,
    7661,7549,7439,7328,7216,7105,6995,6883,6772,6661,6549,6439,
    6327,6216,6105,6049,5993,5939,5883,5827,5772,5683,5621,5559,
    5496,5433,5371,5308,5246,5184,5121,5058,4996,4933,4871,4808,
    4746,4683,4620,4558,4496,4433,4371,4308,4245,4183,4121,4058,
    3992,3908,3826,3742,3658,3576,3492,3408] : List ℕ).getD (min j 80) 3334

private def steps (j : ℕ) :=
  ([30,35,38,41,44,47,50,53,56,59,62,65,68,71,74,77,
    80,83,86,90,93,96,98,100,102,104,106,108,110,112,114,116,
    118,120,122,124,126,128,130,131,132,133,134,135,136,138,140,142,
    144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,
    176,178,180,182,184,186,188,190,192,193,194,195,196,197,198,199] : List ℕ).getD j 0

private def exponent (j : ℕ) := (3334*steps j + 159)/80

private def quote (j : ℕ) : ℚ :=
  (([1084,1766,2442,3133,3818,4519,5214,5925,6630,7351,8065,
     8797,9522,10264,11000,11753,12513,13265,14282,15060,15870,17281,
     18699,20138,21610,23078,24582,26122,27672,29232,30846,32472,34125,
     35821,37515,39269,41039,42841,43763,44693,45598,46545,47502,48450,
     50004,51101,52210,53350,54503,55650,56830,58005,59194,60417,61655,
     62888,64157,65422,66724,68022,69358,70712,72063,73433,74844,76253,
     77704,79178,80649,82142,83683,85323,87449,89570,91790,94060,96327,
     98704,101139,103335] : List ℕ).getD j 0 : ℚ) / 100000

private def rate (j : ℕ) := 1 + LinearSieve.fee false (steps j)

private def toll (j : ℕ) :=
  quote j - 1 + (edge (j+1):ℚ)/9370 + 1/100000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem quote_test :
    ∀ j : Fin 80, 0 ≤ quote j ∧
      9370 / (edge (j.val+1):ℚ) ≤ ∑ t ∈ range 12, quote j ^ t / (Nat.factorial t : ℚ) := by
  decide +kernel

private theorem certificate :
    ∀ j : Fin 80, edge (j.val+1) ≤ edge j ∧ 3334 ≤ edge (j.val+1) ∧ edge j ≤ 9370 ∧
      2 ≤ steps j ∧ 3334*steps j + 80 ≤ 80*exponent j ∧
      ((3*edge j+4*exponent j+7 ≤ 40000 ∧ 2*edge j+exponent j+2 ≤ 20000) ∨
       (3*exponent j+4*edge j+7 ≤ 40000 ∧ 2*exponent j+edge j+2 ≤ 20000)) := by
  decide +kernel

private theorem price_test :
    0 ≤ rate 79 ∧ (∀ j : Fin 79, 0 ≤ rate j - rate (j.val+1)) ∧
    rate 79*toll 79 + ∑ j ∈ range 79, (rate j - rate (j+1))*toll j ≤ (73766/100000:ℚ) := by
  decide +kernel

private theorem antitone_edge : Antitone edge := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases hj : j < 80
  · exact (certificate ⟨j,hj⟩).1
  · unfold edge
    rw [min_eq_right (by omega : 80 ≤ j+1),min_eq_right (by omega : 80 ≤ j)]

private theorem component {k j : ℕ} (hk : 100000 ≤ k) (hj : j ≤ 79)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2^(edge (j+1)*k) < p) :
    budget P (9370*k) ≤ (9370:ℚ)*k*toll j := by
  obtain ⟨hl,hu⟩ := quote_test ⟨j,by omega⟩
  have hh : edge (j+1) ≤ edge j ∧ 3334 ≤ edge (j+1) ∧ edge j ≤ 9370 := by
    obtain ⟨h₁,h₂,h₃,_⟩ := certificate ⟨j,by omega⟩
    exact ⟨h₁,h₂,h₃⟩
  exact budget_quote hk (l:=edge (j+1)) (b:=9370) (by omega) (by omega) hl hu hp

private theorem schedule {k t j : ℕ} (hk : 2 ≤ k) (ht : 10000*k ≤ t) (hj : j ≤ 79) :
    2 ≤ steps j ∧ 3334*steps j + 80 ≤ 80*exponent j ∧
      admissible t k (edge j*k) (exponent j*k) := by
  have hstep (u v : ℕ) (h : 3*u+4*v+7 ≤ 40000 ∧ 2*u+v+2 ≤ 20000) :
      3*(u*k)+4*(v*k)+6*k+2 ≤ 4*t ∧ 2*(u*k)+v*k+2*k ≤ 2*t := by
    have h₁ := Nat.mul_le_mul_right k h.1
    have h₂ := Nat.mul_le_mul_right k h.2
    simp only [add_mul,mul_assoc] at h₁ h₂
    omega
  obtain ⟨_,_,_,hs,hv,h⟩ := certificate ⟨j,by omega⟩
  exact ⟨hs,hv,Or.imp (hstep _ _) (hstep _ _) h⟩

private def weight (k p : ℕ) : ℚ := fee (9370*k) p / (9370*(k:ℚ))

private theorem weight_bounds {k : ℕ} (hk : 0 < k) (p : ℕ) :
    0 ≤ weight k p ∧ |weight k p| ≤ 1 := by
  have hh : 0 ≤ weight k p := by unfold weight; positivity
  refine ⟨hh,?_⟩
  rw [abs_of_nonneg hh,weight,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.sub_le (9370*k) (Nat.log 2 p)

private theorem component_weight {k j : ℕ} (hk : 100000 ≤ k) (hj : j ≤ 79)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2^(edge (j+1)*k) < p)
    {M : ℚ} (hm : 0 ≤ M) :
    (∑ p ∈ P, M * (weight k p / p)) ≤ M * toll j := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hm
  have hk0 : 0 < k := by omega
  have h : (∑ p ∈ P, weight k p / p) = budget P (9370*k) / (9370*(k:ℚ)) := by
    unfold weight budget
    rw [div_eq_mul_inv (∑ p ∈ P, (fee (9370*k) p:ℚ) / p),sum_mul]
    exact sum_congr rfl fun _ _ => by rw [← div_eq_mul_inv,div_right_comm]
  rw [h, div_le_iff₀ (by positivity),mul_comm (toll j)]
  exact component hk hj hp

private theorem weighted_total {k : ℕ} (hk : 100000 ≤ k)
    {M : ℚ} (hm : 0 ≤ M) {a : ℕ → ℚ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2^(3334*k) < p ∧ p ≤ 2^(9370*k))
    (h : ∀ j ≤ 79, ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, p ≤ 2^(edge j*k)) →
      (∑ p ∈ Q, a p) ≤ rate j * M * (∑ p ∈ Q, weight k p / p) + M/10000000) :
    (∑ p ∈ P, a p) ≤ (73767/100000:ℚ)*M := by
  let u := fun j => 2^(edge j*k)
  let b := fun p => M*(weight k p / p)
  have hu : Antitone u := fun _ _ hj =>
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k (antitone_edge hj))
  have hp₀ : ∀ p ∈ P, p ≤ u 0 := by
    intro p h
    change p ≤ 2^(edge 0*k)
    rw [show edge 0 = 9370 by decide]
    exact (hp p h).2.2
  have hs : ∀ j ≤ 79, ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, p ≤ u j) →
      (∑ p ∈ Q, a p) ≤ rate j * (∑ p ∈ Q, b p) + M/10000000 := by
    intro j hj Q hq hb
    unfold b
    rw [← mul_sum,← mul_assoc]
    exact h j hj Q hq hb
  refine (LinearSieve.split_shell u rate a b P hu hp₀ hs).trans ?_
  have h₁ : ∑ p ∈ P, b p ≤ M*toll 79 := by
    apply component_weight hk le_rfl _ hm
    intro p h
    rw [show edge (79+1) = 3334 by decide]
    exact ⟨(hp p h).1,(hp p h).2.1⟩
  have h₂ : (∑ j ∈ range 79, (rate j - rate (j+1)) * ∑ p ∈ P with u (j+1) < p, b p)
      ≤ ∑ j ∈ range 79, (rate j - rate (j+1)) * (M*toll j) := by
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    apply mul_le_mul_of_nonneg_left _ (price_test.2.1 ⟨j,hj'⟩)
    apply component_weight hk hj'.le _ hm
    intro p h
    obtain ⟨hP,hcut⟩ := mem_filter.mp h
    exact ⟨(hp p hP).1,hcut⟩
  refine (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left h₁ price_test.1) h₂) _).trans ?_
  have he : (∑ j ∈ range 79, (rate j-rate (j+1)) * (M*toll j)) =
      M * ∑ j ∈ range 79, (rate j-rate (j+1)) * toll j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  norm_num only [Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left price_test.2.2 hm,hm]

/-- The same squarefree rough labels simultaneously carry almost all
of the sifted mass and a total Richert loss of at most 73767/100000 of the
normalizing mass times the binary cutoff. -/
theorem weighted_labels : ∀ k n : ℕ, 1000000 ≤ k →
    2^(10000*k) ≤ n → n < 2^(10001*k) →
    let S := through (2^(3334*k))
    let A := (sift S (n^2) (n^2+2*n)).filter Squarefree
    let M := (2:ℚ)*n*density S
    (91398/100000:ℚ)*M ≤ A.card ∧
    ((∑ m ∈ A, loss (3334*k) (9370*k) m : ℕ):ℚ) ≤ (9370:ℚ)*k*(73767/100000)*M := by
  have h := LinearSieve.lifted_base
  intro k n hk hn hu S A M
  obtain ⟨ha,hc⟩ := h k n (by omega) hn hu
  refine ⟨ha,?_⟩
  let P := shell (3334*k) (9370*k)
  let a := fun p => weight k p * (A.filter (p ∣ ·)).card
  have hm : 0 ≤ M := mul_nonneg (by positivity) (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have hp : ∀ p ∈ P, p.Prime ∧ 2^(3334*k) < p ∧ p ≤ 2^(9370*k) := by
    intro p h
    obtain ⟨hl,hu⟩ := mem_filter.mp h
    exact ⟨hu,mem_Ioc.mp hl⟩
  have ht : 10000*k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have htu : Nat.log 2 n ≤ 10001*k := by
    have := Nat.pow_log_le_self 2 (show n ≠ 0 from (lt_of_lt_of_le (by positivity) hn).ne')
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (this.trans_lt hu))
  have hs : (∑ p ∈ P, a p) ≤ (73767/100000:ℚ)*M := by
    apply weighted_total (by omega : 100000 ≤ k) hm hp
    intro j hj Q hq htop
    obtain ⟨hs,hv,hadm⟩ := schedule (by omega) ht hj
    have hpos : ∀ p ∈ Q, 0 < p ∧ 0 ≤ weight k p := fun p h =>
      ⟨(hp p (hq h)).1.pos,(weight_bounds (by omega) _).1⟩
    refine hc _ _ hs hv Q (weight k) hpos ?_
    exact LinearSieve.divisor_remainder (by omega) (lt_of_lt_of_le (by positivity) hn)
      htu hadm (fun p h => ⟨(hp p (hq h)).1.one_lt,htop p h⟩)
        (fun p _ => (weight_bounds (by omega) p).2)
  have he : ((∑ m ∈ A, loss (3334*k) (9370*k) m : ℕ):ℚ) =
      9370*(k:ℚ)*(∑ p ∈ P, a p) := by
    have hk0 : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
    rw [incidence,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    dsimp [a,weight]
    rw [Nat.cast_mul]
    field_simp
  rw [he,mul_assoc (9370*(k:ℚ)) (73767/100000:ℚ) M]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end Legendre.Two
