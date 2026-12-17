import Legendre.CofactorEnergy
import Legendre.Research

/-!
# A uniform mesh in the square-root coordinate

Mesh index n comprises exactly the positive integers m for which
n ≤ g√m < n+1. A square window is partitioned into g such cells.
-/

open Finset
namespace Legendre.Oscillation

/-- Last integer below the rational square (n/g)^2. -/
def cut (g n : ℕ) := (n^2-1)/g^2

/-- Number of integers in mesh cell n. -/
def width (g n : ℕ) := cut g (n+1) - cut g n

/-- Labels in one mesh cell. -/
def cell (g n : ℕ) := Ioc (cut g n) (cut g (n+1))

/-- Primes in a single mesh cell. -/
def cellPrimes (g n : ℕ) := (cell g n).filter Nat.Prime

/-- Reciprocal mass of primes in a mesh cell. -/
def cellMass (g n : ℕ) := size (cellPrimes g n)

theorem mem_cell {g n m : ℕ} (hg : 0 < g) (hn : 0 < n) :
    m ∈ cell g n ↔ n^2 ≤ g^2*m ∧ g^2*m < (n+1)^2 := by
  have hp : 0 < g^2 := by positivity
  have hm : 0 < n^2 := by positivity
  have hu : 0 < (n+1)^2 := by positivity
  rw [cell,mem_Ioc,cut,cut,Nat.div_lt_iff_lt_mul hp,Nat.le_div_iff_mul_le hp,Nat.mul_comm m]
  omega

theorem mem_cell_sqrt {g n m : ℕ} (hg : 0 < g) (hn : 0 < n) :
    m ∈ cell g n ↔ (g^2*m).sqrt = n := by
  rw [mem_cell hg hn,eq_comm,Nat.eq_sqrt']

theorem cut_bounds {g n : ℕ} (hg : 0 < g) (hn : 0 < n) :
    g^2 * cut g n < n^2 ∧ n^2 ≤ g^2 * (cut g n + 1) := by
  have hp : 0 < g^2 := by positivity
  have hm : 0 < n^2 := by positivity
  unfold cut
  have h₁ := Nat.div_mul_le_self (n^2-1) (g^2)
  have h₂ := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self ((n^2-1)/g^2))
  rw [Nat.succ_eq_add_one] at h₂
  rw [Nat.mul_comm (g^2),Nat.mul_comm (g^2)]
  omega

theorem cut_width (g n : ℕ) : cut g n + width g n = cut g (n+1) := by
  unfold width
  rw [Nat.add_sub_of_le]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_left (Nat.le_succ n) _) _)

theorem width_bounds {g n : ℕ} (hg : 0 < g) (hn : g^2 ≤ n) :
    n ≤ g^2*width g n ∧ g^2*width g n ≤ 4*n ∧
      |(g:ℚ)^2*width g n - 2*n| ≤ 2*(g:ℚ)^2 := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨hl,hu⟩ := cut_bounds hg hn'
  obtain ⟨hl',hu'⟩ := cut_bounds hg (Nat.succ_pos n)
  rw [← cut_width g n,Nat.mul_add,show (n+1)^2 = n^2+2*n+1 by ring] at hl'
  rw [← cut_width g n,Nat.mul_add,Nat.mul_add,Nat.mul_one,
    show (n+1)^2 = n^2+2*n+1 by ring] at hu'
  rw [Nat.mul_add,Nat.mul_one] at hu
  refine ⟨by omega,by omega,abs_sub_le_iff.mpr ⟨?_,?_⟩⟩
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show g^2*width g n ≤ 2*g^2+2*n by omega)
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show 2*n ≤ 2*g^2+g^2*width g n by omega)

/-- Geometric relation between a coarse row and a mesh index. -/
theorem mesh_row {g n m : ℕ} (hg : 0 < g) :
    (g^2*m).sqrt ∈ Ico (g*n) (g*(n+1)) ↔ n = m.sqrt := by
  rw [mem_Ico,Nat.le_sqrt',Nat.sqrt_lt',mul_pow,mul_pow,Nat.eq_sqrt']
  exact and_congr (Nat.mul_le_mul_left_iff (by positivity : 0 < g^2))
    ⟨Nat.lt_of_mul_lt_mul_left,fun h => Nat.mul_lt_mul_of_pos_left h (by positivity)⟩

/-- A coarse prime sum is the exact sum of its g mesh-cell sums. -/
theorem sum_partition {M : Type*} [AddCommMonoid M] (w : ℕ → M)
    {g n : ℕ} (hg : 0 < g) (hn : 0 < n) :
    (∑ i ∈ Ico (g*n) (g*(n+1)), ∑ p ∈ cellPrimes g i, w p) =
      ∑ p ∈ windowPrimes n, w p := by
  let f (p : ℕ) := (g^2*p).sqrt
  have hm (p : ℕ) (hp : p ∈ windowPrimes n) : f p ∈ Ico (g*n) (g*(n+1)) :=
    (mesh_row hg).mpr (mem_windowPrimes.mp hp).2
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun i hi => ?_
  have hi' := lt_of_lt_of_le (Nat.mul_pos hg hn) (mem_Ico.mp hi).1
  have he : cellPrimes g i = (windowPrimes n).filter (fun p => f p = i) := by
    ext p
    rw [cellPrimes,mem_filter,mem_cell_sqrt hg hi',mem_filter,mem_windowPrimes]
    unfold f
    constructor
    · rintro ⟨rfl,hp⟩
      exact ⟨⟨hp,(mesh_row hg).mp hi⟩,rfl⟩
    · exact fun h => ⟨h.2,h.1.1⟩
  rw [he]

/-- The primes of a square window are partitioned by its g cells. -/
theorem card_partition {g n : ℕ} (hg : 0 < g) (hn : 0 < n) :
    (∑ i ∈ Ico (g*n) (g*(n+1)), (cellPrimes g i).card) = (windowPrimes n).card := by
  simpa only [sum_const,smul_eq_mul,mul_one] using sum_partition (fun _ => (1:ℕ)) hg hn

/-- Sum over a union of consecutive equal-length blocks. -/
theorem partition_cost {M : Type*} [AddCommMonoid M] (f : ℕ → M) (g a b : ℕ) :
    (∑ n ∈ Ico a b, ∑ i ∈ Ico (g*n) (g*(n+1)), f i) =
      ∑ i ∈ Ico (g*a) (g*b), f i := by
  rcases le_total b a with h|h
  · rw [Ico_eq_empty_of_le h,Ico_eq_empty_of_le (Nat.mul_le_mul_left _ h),
      sum_empty,sum_empty]
  induction b,h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb,ih]
    exact sum_Ico_consecutive f (Nat.mul_le_mul_left g hb)
      (Nat.mul_le_mul_left g (Nat.le_succ b))

end Legendre.Oscillation
