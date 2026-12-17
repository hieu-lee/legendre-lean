import Legendre.Bridge.Graded

/-!
A verified upper allowance for linear least-factor penalties reaching
past the square root, together with a separate guard strip at the center.
-/
open Finset
namespace Legendre.PrimeTransfer.Graded
open Rough LinearSieve WeightedLabels

variable {n a x k : ℕ}

private def mark (i : ℕ) := min (9997+16*i) 11000
private def width (u : ℕ) := min 799 ((79873-7*u)/12)
private def price (i : ℕ) : ℚ :=
  (11000-(mark i:ℚ))/10000 * bill 1801 (mark i) (mark (i+1)) (width (mark (i+1)))

set_option maxHeartbeats 1100000 in
private theorem prices :
    (∑ i ∈ range 63, price i) ≤ 2719/100000 ∧
    (11/10)*bill 1801 9997 10001 799 ≤ 179/100000 := by
  decide +kernel

private theorem mark_mono : Monotone mark := fun _ _ h => by unfold mark; omega

private theorem split_prefix (f : ℕ → ℚ) (k j : ℕ) :
    (∑ p ∈ shell (9997*k) (mark j*k), f p) =
      ∑ i ∈ range j, ∑ p ∈ shell (mark i*k) (mark (i+1)*k), f p := by
  induction j with
  | zero =>
    rw [show mark 0 = 9997 by decide]
    simp [shell]
  | succ j ih =>
    have h₀ : (2:ℕ)^(9997*k) ≤ 2^(mark j*k) := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by unfold mark; omega))
    have h₁ : (2:ℕ)^(mark j*k) ≤ 2^(mark (j+1)*k) := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (mark_mono (Nat.le_succ j)))
    have he : shell (9997*k) (mark (j+1)*k) =
        shell (9997*k) (mark j*k) ∪ shell (mark j*k) (mark (j+1)*k) := by
      ext p
      simp only [shell,mem_union,mem_filter,mem_Ioc]
      by_cases hp : p.Prime <;> simp [hp]
      omega
    rw [sum_range_succ,←ih,he,sum_union]
    apply disjoint_left.mpr
    intro p h₁ h₂
    exact (mem_Ioc.mp (mem_filter.mp h₂).1).1.not_ge (mem_Ioc.mp (mem_filter.mp h₁).1).2

def premium (k p : ℕ) : ℚ := ((11000*k-Nat.log 2 p:ℕ):ℚ)/(10000*k)

private theorem component (ht : 11000000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x*2^(Nat.log 2 n/1000/10))
    (hk : k = Nat.log 2 n/10000) (i : ℕ) :
    let A := clipped a x (2^(1801*k))
    let M := (x:ℚ)*density (through (2^(1801*k)))
    (∑ p ∈ shell (mark i*k) (mark (i+1)*k), premium k p*(A.filter (p ∣ ·)).card) ≤
      price i * M := by
  intro A M
  have hk' : 0 < k := by omega
  have hm : mark i ≤ 11000 := by unfold mark; omega
  have h₁ : mark (i+1) ≤ 11000 := by unfold mark; omega
  have hn : (0:ℚ) ≤ (11000-(mark i:ℚ))/10000 := by
    have hh : (mark i:ℚ) ≤ 11000 := by exact_mod_cast hm
    exact div_nonneg (sub_nonneg.mpr hh) (by norm_num)
  have he := incidence ht ha hb hx hk (by unfold mark; omega : 1 ≤ mark i)
    (mark_mono (Nat.le_succ i) : mark i ≤ mark (i+1)) (by omega)
    (by unfold width; omega : 1 ≤ width (mark (i+1))) (by unfold width; omega : width (mark (i+1)) ≤ 1801)
    (by decide) (by unfold width; omega) (by unfold width; omega)
  rw [price,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hn)
  rw [mul_sum]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  unfold premium
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.sub_le_sub_left hh (11000*k))) (by positivity)).trans_eq ?_
  push_cast [Nat.cast_sub (Nat.mul_le_mul_right k hm)]
  field_simp

/-- Linear charge through the 1.10 prime exponent, plus a separate
guard charge covering the rounding band [0.9997,1.0001]. -/
theorem allowances (ht : 11000000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x*2^(Nat.log 2 n/1000/10))
    (hk : k = Nat.log 2 n/10000) :
    let A := clipped a x (2^(1801*k))
    let M := (x:ℚ)*density (through (2^(1801*k)))
    (∑ p ∈ shell (9997*k) (11000*k), premium k p*(A.filter (p ∣ ·)).card) ≤
      (2719/100000)*M ∧
    (11/10)*(∑ p ∈ shell (9997*k) (10001*k), ((A.filter (p ∣ ·)).card:ℚ)) ≤
      (179/100000)*M := by
  intro A M
  have hm : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  constructor
  · have hs := split_prefix (fun p => premium k p*(A.filter (p ∣ ·)).card) k 63
    rw [show mark 63=11000 by decide] at hs
    rw [hs]
    refine (sum_le_sum fun i _ => component ht ha hb hx hk i).trans ?_
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right prices.1 hm
  · have hg := incidence ht ha hb hx hk (by decide : 1 ≤ 9997)
      (by decide : 9997 ≤ 10001) (by decide) (by decide : 1 ≤ 799)
      (by decide : 799 ≤ 1801) (by decide) (by decide) (by decide)
    refine (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℚ) ≤ 11/10)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right prices.2 hm

end Legendre.PrimeTransfer.Graded
