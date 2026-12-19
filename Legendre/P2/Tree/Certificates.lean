import Legendre.P2.Tree.ProfileData
import Mathlib.Data.Fin.Basic

namespace Legendre.P2.Tree

def entry (row : Array (ℕ × ℕ)) (i : ℕ) : ℕ := (row[i]?.getD (0, 0)).1

def area (row : Array (ℕ × ℕ)) (i : ℕ) : ℕ := (row[i]?.getD (0, 0)).2

def scale : ℕ := 10^24

private def checkRow (n : ℕ) (pass : ℕ → Bool) : Bool := (List.range n).all pass

private theorem checkRow_sound {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : checkRow n (fun i => decide (P i)) = true) (i : Fin n) : P i :=
  of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr i.isLt))

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Each interior cell stores its endpoint heights plus the remaining
doubled trapezoidal area. Both rows decrease. -/
theorem lower_cells : ∀ i : Fin 384,
    entry lowerGrid ((i : ℕ) + 1) ≤ entry lowerGrid i ∧
    area lowerGrid i = entry lowerGrid i + entry lowerGrid ((i : ℕ) + 1) +
      area lowerGrid ((i : ℕ) + 1) :=
  checkRow_sound (P := fun i =>
    entry lowerGrid (i + 1) ≤ entry lowerGrid i ∧
    area lowerGrid i = entry lowerGrid i + entry lowerGrid (i + 1) + area lowerGrid (i + 1))
    (by decide +kernel)

theorem upper_cells : ∀ i : Fin 448,
    entry upperGrid ((i : ℕ) + 1) ≤ entry upperGrid i ∧
    area upperGrid i = entry upperGrid i + entry upperGrid ((i : ℕ) + 1) +
      area upperGrid ((i : ℕ) + 1) :=
  checkRow_sound (P := fun i =>
    entry upperGrid (i + 1) ≤ entry upperGrid i ∧
    area upperGrid i = entry upperGrid i + entry upperGrid (i + 1) + area upperGrid (i + 1))
    (by decide +kernel)

theorem ends :
    scale ≤ entry lowerGrid 0 ∧
    area lowerGrid 384 = 256 * entry lowerGrid 384 ∧
    area upperGrid 448 = 256 * entry upperGrid 448 ∧
    4 * entry lowerGrid 384 ≤ 9 * entry upperGrid 448 ∧
    4 * entry upperGrid 448 ≤ 9 * entry lowerGrid 384 := by decide +kernel

theorem lower_nodes : ∀ i : Fin 385,
    area upperGrid i ≤ 2 * (128 + (i : ℕ)) * entry lowerGrid i :=
  checkRow_sound (P := fun i => area upperGrid i ≤ 2 * (128 + i) * entry lowerGrid i)
    (by decide +kernel)

theorem upper_nodes : ∀ i : Fin 321,
    area lowerGrid i ≤ 2 * (192 + (i : ℕ)) * entry upperGrid ((i : ℕ) + 128) :=
  checkRow_sound (P := fun i => area lowerGrid i ≤ 2 * (192 + i) * entry upperGrid (i + 128))
    (by decide +kernel)

theorem short_upper_nodes : ∀ i : Fin 129,
    192 * (entry upperGrid 128 + scale) ≤
      (64 + (i : ℕ)) * (entry upperGrid i + scale) :=
  checkRow_sound (P := fun i =>
    192 * (entry upperGrid 128 + scale) ≤ (64 + i) * (entry upperGrid i + scale))
    (by decide +kernel)

end Legendre.P2.Tree
