import Legendre.P2.Correction.Basis
import Legendre.P2.Selberg.Outer

/-!
# Nested Selberg supports

The larger optimum pairs against a nested normalized polynomial as its own squared
norm. This gives the main term of a mixture over any finite chain of supports.
-/

open Finset

namespace Legendre.P2.Correction
noncomputable section

open Selberg

theorem pairing_comm (S T : Finset ℕ) (f g : ℕ → ℝ) :
    pairing S T f g = pairing T S g f := by
  unfold pairing
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [Nat.lcm_comm, mul_comm (f a)]

/-- Extending the summation support preserves the pairing of the zero-extended coefficients. -/
theorem pairing_extend {S T U V : Finset ℕ} (hSU : S ⊆ U) (hTV : T ⊆ V)
    (f g : ℕ → ℝ) (hf : ∀ d ∈ U, d ∉ S → f d = 0) (hg : ∀ d ∈ V, d ∉ T → g d = 0) :
    pairing S T f g = pairing U V f g := by
  unfold pairing
  calc
    _ = ∑ d ∈ S, ∑ e ∈ V, f d * g e / (d.lcm e : ℝ) := by
      refine sum_congr rfl fun d _ => sum_subset hTV ?_
      intro e he hne
      simp [hg e he hne]
    _ = _ := by
      apply sum_subset hSU
      intro d hd hne
      simp [hf d hd hne]

/-- Pairing on a nested support gives the coefficient at one divided by the larger Gram sum. -/
theorem pairing_weight_subset {S T : Finset ℕ} (hTS : T ⊆ S)
    (h1 : 1 ∈ S) (hclosed : ∀ k ∈ S, ∀ d, d ∣ k → d ∈ S)
    (hsq : ∀ k ∈ S, Squarefree k) (f : ℕ → ℝ) :
    pairing S T (weight S) f = (if 1 ∈ T then f 1 else 0) / gram S := by
  let g (d : ℕ) := if d ∈ T then f d else 0
  have he : pairing S T (weight S) f = pairing S T (weight S) g := by
    unfold pairing
    refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
    simp [g, hb]
  rw [he, pairing_extend Subset.rfl hTS (weight S) g (fun _ h hn => (hn h).elim)
    (fun d _ hn => by simp [g, hn]), pairing_weight S h1 hclosed hsq g]

/-- Nested normalized weights have mixed main term equal to the larger support's main term. -/
theorem pairing_nested {S T U : Finset ℕ} (hTS : T ⊆ S) (hSU : S ⊆ U)
    (h1 : 1 ∈ T) (hS : ∀ k ∈ S, ∀ d, d ∣ k → d ∈ S)
    (hT : ∀ k ∈ T, ∀ d, d ∣ k → d ∈ T) (hsq : ∀ k ∈ S, Squarefree k) :
    pairing U U (weight S) (weight T) = 1 / gram S := by
  rw [← pairing_extend hSU (hTS.trans hSU) (weight S) (weight T)
    (fun _ _ h => weight_eq_zero S hS h) (fun _ _ h => weight_eq_zero T hT h),
    pairing_weight_subset hTS (hTS h1) hS hsq,
    ite_eq_left h1, weight_one T h1 (fun k hk => hsq k (hTS hk))]

private theorem pairing_sum_left (U V I : Finset ℕ) (w : ℕ → ℝ)
    (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    pairing U V (fun d => ∑ i ∈ I, w i * f i d) g =
      ∑ i ∈ I, w i * pairing U V (f i) g := by
  unfold pairing
  calc
    _ = ∑ a ∈ U, ∑ b ∈ V, ∑ i ∈ I, w i * (f i a * g b / (a.lcm b : ℝ)) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [sum_mul, sum_div]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp_rw [mul_sum]
      rw [eq_comm, sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

/-- The squared norm of a finite mixture on a descending chain. This includes both
the two-support tilt and the four-radius mixture. -/
theorem pairing_mixture (U I : Finset ℕ) (S : ℕ → Finset ℕ) (w : ℕ → ℝ)
    (hsub : ∀ i ∈ I, S i ⊆ U) (hone : ∀ i ∈ I, 1 ∈ S i)
    (hclosed : ∀ i ∈ I, ∀ k ∈ S i, ∀ d, d ∣ k → d ∈ S i)
    (hsq : ∀ i ∈ I, ∀ k ∈ S i, Squarefree k)
    (hnest : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → S j ⊆ S i) :
    (let f (d : ℕ) := ∑ i ∈ I, w i * weight (S i) d
     pairing U U f f) =
      ∑ i ∈ I, ∑ j ∈ I, w i * w j / gram (S (min i j)) := by
  dsimp
  rw [pairing_sum_left]
  refine sum_congr rfl fun i hi => ?_
  rw [pairing_comm, pairing_sum_left, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij, pairing_comm U U (weight (S j)),
      pairing_nested (hnest i hi j hj hij) (hsub i hi) (hone j hj) (hclosed i hi)
        (hclosed j hj) (hsq i hi)]
    ring
  · rw [min_eq_right hji,
      pairing_nested (hnest j hj i hi hji) (hsub j hj) (hone i hi) (hclosed j hj)
        (hclosed i hi) (hsq j hj)]
    ring

/-- The nested two-support tilt has the squared weight of the inner support as its price. -/
theorem pairing_tilt {S T : Finset ℕ} (hTS : T ⊆ S) (h1 : 1 ∈ T)
    (hS : ∀ k ∈ S, ∀ d, d ∣ k → d ∈ S)
    (hT : ∀ k ∈ T, ∀ d, d ∣ k → d ∈ T)
    (hsq : ∀ k ∈ S, Squarefree k) (α : ℝ) :
    (let f (d : ℕ) := (1 - α) * weight S d + α * weight T d
     pairing S S f f) = (1 - α ^ 2) / gram S + α ^ 2 / gram T := by
  let I : Finset ℕ := {0, 1}
  let A (i : ℕ) := if i = 0 then S else T
  let w (i : ℕ) := if i = 0 then 1 - α else α
  have hi (i : ℕ) (h : i ∈ I) : i = 0 ∨ i = 1 := by simpa [I] using h
  have hsub (i : ℕ) (h : i ∈ I) : A i ⊆ S := by
    rcases hi i h with rfl | rfl
    · exact Subset.rfl
    · exact hTS
  have hone (i : ℕ) (h : i ∈ I) : 1 ∈ A i := by
    rcases hi i h with rfl | rfl
    · exact hTS h1
    · exact h1
  have hc (i : ℕ) (h : i ∈ I) : ∀ k ∈ A i, ∀ d, d ∣ k → d ∈ A i := by
    rcases hi i h with rfl | rfl
    · exact hS
    · exact hT
  have hn (i : ℕ) (h : i ∈ I) (j : ℕ) (h' : j ∈ I) (hij : i ≤ j) : A j ⊆ A i := by
    rcases hi i h with rfl | rfl <;> rcases hi j h' with rfl | rfl
    · exact Subset.rfl
    · exact hTS
    · omega
    · exact Subset.rfl
  have h := pairing_mixture S I A w hsub hone hc (fun i hi k hk => hsq k (hsub i hi hk)) hn
  norm_num [I, A, w, sum_insert, sum_singleton] at h
  dsimp
  rw [h]
  ring

end
end Legendre.P2.Correction
