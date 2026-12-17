import Legendre.ShellSplit
import Legendre.WeightedLabels

open Finset
namespace Legendre.Two
open WeightedShell

/-- Summation-by-parts certificate with an additive error per slice. -/
def Affordable (toll R : ℕ → ℚ) (ε D : ℚ) (last : ℕ := 69) : Prop :=
  0 ≤ R last ∧
    (∀ j : Fin last, 0 ≤ R j - R (j.val+1)) ∧
    R last*toll last +
      ∑ j ∈ range last, (R j - R (j+1))*toll j ≤ D-((last:ℚ)+1)*ε

instance (last : ℕ) (toll R : ℕ → ℚ) (ε D : ℚ) : Decidable (Affordable toll R ε D last) := by
  unfold Affordable
  infer_instance

/-- Summation-by-parts certificate with its own additive error on each slice. -/
def AffordableAt (toll R ε : ℕ → ℚ) (D : ℚ) (last : ℕ) : Prop :=
  0 ≤ R last ∧
    (∀ j : Fin last, 0 ≤ R j - R (j.val+1)) ∧
    R last*toll last +
      ∑ j ∈ range last, (R j - R (j+1))*toll j ≤ D - ∑ j ∈ range (last+1), ε j

instance (last : ℕ) (toll R ε : ℕ → ℚ) (D : ℚ) : Decidable (AffordableAt toll R ε D last) := by
  unfold AffordableAt
  infer_instance

def weight (b : ℕ) (k p : ℕ) : ℚ := WeightedShell.fee (b*k) p / (b*(k:ℚ))

theorem weight_bounds {b : ℕ} (hb : 0 < (b:ℚ)) {k : ℕ} (hk : 0 < k) (p : ℕ) :
    0 ≤ weight b k p ∧ |weight b k p| ≤ 1 := by
  have hh : 0 ≤ weight b k p := by unfold weight; positivity
  refine ⟨hh,?_⟩
  rw [abs_of_nonneg hh,weight,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.sub_le (b*k) (Nat.log 2 p)

private theorem component_weight {b k : ℕ} (hb : 0 < (b:ℚ)) (hk : 0 < k)
    {P : Finset ℕ} {t : ℚ} (hp : budget P (b*k) ≤ (b:ℚ)*k*t)
    {M : ℚ} (hm : 0 ≤ M) :
    (∑ p ∈ P, M * (weight b k p / p)) ≤ M * t := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hm
  have h : (∑ p ∈ P, weight b k p / p) = budget P (b*k) / (b*(k:ℚ)) := by
    unfold weight budget
    rw [div_eq_mul_inv (∑ p ∈ P, (WeightedShell.fee (b*k) p:ℚ) / p),sum_mul]
    exact sum_congr rfl fun _ _ => by rw [← div_eq_mul_inv,div_right_comm]
  rw [h,div_le_iff₀ (by positivity),mul_comm t]
  exact hp

/-- Price all prime incidences under one schedule, paying its own
remainder on each slice. -/
theorem weighted_total_at {b l k last : ℕ} {edge : ℕ → ℕ} {toll R ε : ℕ → ℚ} {D : ℚ}
    (hb : 0 < (b:ℚ)) (hk : 0 < k) (hprice : AffordableAt toll R ε D last)
    (hanti : Antitone edge) (hfirst : edge 0 = b) (hlast : edge (last+1) = l)
    (component : ∀ j ≤ last, ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ 2^(edge (j+1)*k) < p) → budget Q (b*k) ≤ (b:ℚ)*k*toll j)
    {M : ℚ} (hm : 0 ≤ M) {a : ℕ → ℚ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2^(l*k) < p ∧ p ≤ 2^(b*k))
    (h : ∀ j ≤ last, ∀ Q : Finset ℕ, Q ⊆ P →
      (∀ p ∈ Q, p ≤ 2^(edge j*k) ∧ 2^(edge (j+1)*k) < p) →
      (∑ p ∈ Q, a p) ≤ R j * M * (∑ p ∈ Q, weight b k p / p) + ε j*M) :
    (∑ p ∈ P, a p) ≤ D*M := by
  let u := fun j => 2^(edge j*k)
  let cost := fun p => M*(weight b k p / p)
  have hu : Antitone u := fun _ _ hj =>
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k (hanti hj))
  have hp₀ : ∀ p ∈ P, p ≤ u 0 := by
    intro p h
    change p ≤ 2^(edge 0*k)
    rw [hfirst]
    exact (hp p h).2.2
  have hs : ∀ j ≤ last, ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, p ≤ u j ∧ (j < last → u (j+1) < p)) →
      (∑ p ∈ Q, a p) ≤ R j * (∑ p ∈ Q, cost p) + ε j*M := by
    intro j hj Q hq hb
    unfold cost
    rw [← mul_sum,← mul_assoc]
    refine h j hj Q hq fun p hpQ => ⟨(hb p hpQ).1,?_⟩
    rcases lt_or_eq_of_le hj with hlt|rfl
    · exact (hb p hpQ).2 hlt
    · rw [hlast]
      exact (hp p (hq hpQ)).2.1
  refine (LinearSieve.split_shell_at u (R) a cost (fun j => ε j*M) P hu hp₀ hs).trans ?_
  have h₁ : ∑ p ∈ P, cost p ≤ M*toll last := by
    refine component_weight hb hk (component last le_rfl _ ?_) hm
    intro p h
    rw [show edge (last+1) = l from hlast]
    exact ⟨(hp p h).1,(hp p h).2.1⟩
  have h₂ : (∑ j ∈ range last, (R j - R (j+1)) * ∑ p ∈ P with u (j+1) < p, cost p)
      ≤ ∑ j ∈ range last, (R j - R (j+1)) * (M*toll j) := by
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    apply mul_le_mul_of_nonneg_left _ (hprice.2.1 ⟨j,hj'⟩)
    refine component_weight hb hk (component j hj'.le _ ?_) hm
    intro p h
    obtain ⟨hP,hcut⟩ := mem_filter.mp h
    exact ⟨(hp p hP).1,hcut⟩
  refine (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hprice.1) h₂) _).trans ?_
  have he : (∑ j ∈ range last, (R j-R (j+1)) * (M*toll j)) =
      M * ∑ j ∈ range last, (R j-R (j+1)) * toll j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_left hprice.2.2 hm]

/-- Price all prime incidences under one schedule, paying one remainder
per slice. -/
theorem weighted_total {b l k last : ℕ} {edge : ℕ → ℕ} {toll R : ℕ → ℚ} {ε D : ℚ}
    (hb : 0 < (b:ℚ)) (hk : 0 < k) (hprice : Affordable toll R ε D last)
    (hanti : Antitone edge) (hfirst : edge 0 = b) (hlast : edge (last+1) = l)
    (component : ∀ j ≤ last, ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ 2^(edge (j+1)*k) < p) → budget Q (b*k) ≤ (b:ℚ)*k*toll j)
    {M : ℚ} (hm : 0 ≤ M) {a : ℕ → ℚ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2^(l*k) < p ∧ p ≤ 2^(b*k))
    (h : ∀ j ≤ last, ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, p ≤ 2^(edge j*k)) →
      (∑ p ∈ Q, a p) ≤ R j * M * (∑ p ∈ Q, weight b k p / p) + ε*M) :
    (∑ p ∈ P, a p) ≤ D*M := by
  refine weighted_total_at (ε := fun _ => ε) hb hk ⟨hprice.1,hprice.2.1,?_⟩ hanti hfirst hlast
    component hm hp (fun j hj Q hq hb => h j hj Q hq (fun p hp => (hb p hp).1))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  exact hprice.2.2

end Legendre.Two
