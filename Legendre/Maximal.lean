import Legendre.CofactorEnergy

/-!
# Maximal cofactor estimates

A finite maximal inequality controls the loss from truncating the prime
multipliers at a threshold depending on the cofactor. Recursing on the
*binary exponent* of a prime, not the prime itself, costs only the square
of a logarithm of the number of exponents.
-/

open Finset
namespace Legendre.Oscillation

/-- Prefix ending strictly before the first binary prime shell that can
contain the least factor of the cofactor. -/
def front (w : ℕ → ℚ) (g : ℕ) (P : Finset ℕ) (q : ℕ) : ℚ :=
  profile w g (P.filter (fun p => Nat.log 2 p < Nat.log 2 q.minFac)) q

private lemma split_front (w : ℕ → ℚ) (g : ℕ) (P : Finset ℕ) (m q : ℕ) :
    front w g P q = front w g {p ∈ P | Nat.log 2 p < m} q +
      front w g {p ∈ P | ¬Nat.log 2 p < m} q := by
  unfold front profile
  simp only [sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

private lemma split_energy (w : ℕ → ℚ) (g : ℕ) (P : Finset ℕ) (m q : ℕ) (a : ℚ) (ha : 0 ≤ a) :
    let L := P.filter (fun p => Nat.log 2 p < m)
    let R := P.filter (fun p => ¬ Nat.log 2 p < m)
    a * front w g P q ^ 2 ≤
      (a+1) * (front w g L q ^ 2 + front w g R q ^ 2 + a * profile w g L q ^ 2) := by
  intro L R
  rw [split_front w g P m q]
  change a * (front w g L q + front w g R q)^2 ≤ _
  by_cases hh : Nat.log 2 q.minFac ≤ m
  · have hh' : front w g R q = 0 := by
      unfold front profile
      refine sum_eq_zero fun p hp => ?_
      obtain ⟨hl,hu⟩ := mem_filter.mp hp
      exact False.elim ((mem_filter.mp hl).2 (hu.trans_le hh))
    rw [hh']
    have hpos : 0 ≤ (a+1)*a*profile w g L q^2 := by positivity
    linarith only [hpos,sq_nonneg (front w g L q)]
  · have hh' : front w g L q = profile w g L q := by
      unfold front
      rw [filter_true_of_mem (fun p hp => (mem_filter.mp hp).2.trans (lt_of_not_ge hh))]
    rw [hh']
    have hpos : 0 ≤ (a+1)*profile w g L q^2 := by positivity
    linarith only [hpos,sq_nonneg (front w g R q - a*profile w g L q)]

private lemma prefix_bound (w : ℕ → ℚ) (g : ℕ) (Q : Finset ℕ) {A B : ℚ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (H v : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, v ≤ Nat.log 2 p ∧ Nat.log 2 p < v + 2^H)
    (h : ∀ F ⊆ P, A * (∑ q ∈ Q, profile w g F q ^ 2) ≤ B * size F) :
    A * (∑ q ∈ Q, front w g P q ^ 2) ≤ ((H:ℚ)+1)^2 * B * size P := by
  induction H generalizing P v with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_pow,one_mul]
    refine le_trans (b := A * (∑ q ∈ Q, profile w g P q ^ 2)) ?_ (h P Subset.rfl)
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) hA
    by_cases hq : v < Nat.log 2 q.minFac
    · have he : front w g P q = profile w g P q := by
        unfold front
        rw [filter_true_of_mem]
        intro p hp
        obtain ⟨hl,hu⟩ := hP p hp
        simp only [pow_zero] at hu
        omega
      exact (congrArg (· ^ 2) he).le
    · have he : front w g P q = 0 := by
        unfold front profile
        refine sum_eq_zero fun p hp => ?_
        obtain ⟨hl,hu⟩ := mem_filter.mp hp
        exact False.elim (hq ((hP p hl).1.trans_lt hu))
      rw [he,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  | succ H ih =>
    let m := v + 2^H
    let L := P.filter (fun p => Nat.log 2 p < m)
    let R := P.filter (fun p => ¬Nat.log 2 p < m)
    let a : ℚ := H+1
    have ha : 0 < a := by unfold a; positivity
    have hL : L ⊆ P := filter_subset _ _
    have hR : R ⊆ P := filter_subset _ _
    have hl := ih v L (fun p hp => ⟨(hP p (hL hp)).1,(mem_filter.mp hp).2⟩)
      (fun F hF => h F (hF.trans hL))
    have hr := ih m R (fun p hp => by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      have hh := (hP p h₁).2
      rw [pow_succ 2 H] at hh
      unfold m at *
      omega) (fun F hF => h F (hF.trans hR))
    have hs : size P = size L + size R := (sum_filter_add_sum_filter_not _ _ _).symm
    have hle : B * size L ≤ B * size P := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hL (fun _ _ _ => by positivity)) hB
    have hsum : A * ((∑ q ∈ Q, front w g L q ^ 2) + ∑ q ∈ Q, front w g R q ^ 2) ≤
        a^2 * B * size P := by
      rw [mul_add,hs,mul_add]
      exact add_le_add hl hr
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ ha
    have hsplit := sum_le_sum (s := Q) fun q _ => split_energy w g P m q a ha.le
    change (∑ q ∈ Q, a * front w g P q ^ 2) ≤ ∑ q ∈ Q,
      (a+1)*(front w g L q^2 + front w g R q^2 + a*profile w g L q^2) at hsplit
    rw [← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum] at hsplit
    rw [mul_left_comm a A]
    refine (mul_le_mul_of_nonneg_left hsplit hA).trans ?_
    have hp := mul_le_mul_of_nonneg_left ((h L hL).trans hle) ha.le
    change _ ≤ a * ((a+1)^2 * B * size P)
    linarith only [mul_le_mul_of_nonneg_left hsum (show 0 ≤ a+1 by positivity),
      mul_le_mul_of_nonneg_left hp (show 0 ≤ a+1 by positivity)]

/-- Every variable least-factor prefix at once. The support P lives in
fewer than 2^H binary shells; every subset inherits the kernel estimate. -/
theorem front_energy {w : ℕ → ℚ} {K : ℚ} {D : ℕ} (hw : Sparse w K D) {g : ℕ} (hg : 0 < g) {u k T H : ℕ}
    (hu : 4 ≤ u) (huk : u ≤ k) (hT : 0 < T) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2^k < p ∧ 4^u*p.sqrt*u*k*g*D ≤ T)
    (hH : ∀ p ∈ P, Nat.log 2 p < 2^H)
    {C : ℚ} (hC : 1 ≤ C) (hm : size P ≤ C) :
    (u:ℚ)*k*D *
      (∑ q ∈ Rough.sift (Rough.through (2^k)) 0 (4*T^2), front w g P q ^ 2) ≤
      ((H:ℚ)+1)^2 * (24000*K^2*T^2*C) * size P := by
  have hc : 0 ≤ C := by linarith
  refine prefix_bound w g _ (by positivity) (by positivity) H 0 P
    (fun p hp => ⟨Nat.zero_le _, by simpa only [zero_add] using hH p hp⟩) ?_
  intro F hF
  exact cofactor_energy hw hg hu huk hT F (fun p hp => hP p (hF hp)) hC
    ((sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => by positivity)).trans hm)

end Legendre.Oscillation
