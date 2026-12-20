-- Adapted from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G14/GcdSeparate.lean
-- at commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- https://github.com/bernkastel299792458/legendre-almost-primes
import Legendre.P2.Selberg.Quadratic

/-! G4b. GCD decomposition and Möbius separation of the Selberg square,
following S5 LEDGER_S5 §1. -/

noncomputable section
open Finset
namespace Legendre.P2.Fourier

/-- Multiplication by a positive integer parametrizes the multiples in the support. -/
private theorem sum_scaled {S : Finset ℕ} {M d : ℕ} (hb : S ⊆ Icc 1 M)
    (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ a ∈ (Icc 1 M).filter (fun a => d * a ∈ S), f (d * a)) =
      ∑ i ∈ S.filter (d ∣ ·), f i := by
  apply sum_nbij (d * ·)
  · intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).2, dvd_mul_right _ _⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro i hi
    obtain ⟨hiS, a, rfl⟩ := mem_filter.mp hi
    have hai := mem_Icc.mp (hb hiS)
    refine ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hiS⟩, rfl⟩
    · by_contra! hz
      have : a = 0 := by omega
      simp [this] at hai
    · exact (Nat.le_mul_of_pos_left a hd).trans hai.2
  · intro _ _
    rfl

/-- The Möbius sum over e selects exactly g = n. -/
private theorem select_gcd {n M g : ℕ} (hn : n ∈ Icc 1 M) (hg : 0 < g) :
    (∑ e ∈ Icc 1 M, if g * e ∣ n then (ArithmeticFunction.moebius e : ℝ) else 0) =
      if g = n then 1 else 0 := by
  obtain ⟨hnpos, hnle⟩ := mem_Icc.mp hn
  by_cases hgn : g ∣ n
  · obtain ⟨k, rfl⟩ := hgn
    have hk : k ≠ 0 := by rintro rfl; simp at hnpos
    have hkle := (Nat.le_mul_of_pos_left k hg).trans hnle
    have heq : (Icc 1 M).filter (· ∣ k) = k.divisors := by
      ext e
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, hk⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hk),
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h.1).trans hkle⟩, h.1⟩⟩
    have htest : g = g * k ↔ k = 1 := by
      constructor
      · intro h
        apply Nat.eq_of_mul_eq_mul_left hg
        simpa using h.symm
      · rintro rfl
        simp
    simp only [Nat.mul_dvd_mul_iff_left hg, ← sum_filter, heq,
      Legendre.P2.Selberg.sum_moebius_divisors_real, htest]
  · have hne : g ≠ n := by rintro rfl; exact hgn dvd_rfl
    rw [ite_eq_right hne]
    apply sum_eq_zero
    intro e _
    exact ite_eq_right (fun h => hgn ((dvd_mul_right g e).trans h))

/-- Reindex the two axes for fixed g,e, retaining their common multiple condition. -/
private theorem fixed_scales {S : Finset ℕ} {M g e : ℕ}
    (hb : S ⊆ Icc 1 M) (hg : 0 < g) (he : 0 < e) (w F : ℕ → ℝ) :
    (∑ a ∈ (Icc 1 M).filter (fun a => g*e*a ∈ S),
     ∑ b ∈ (Icc 1 M).filter (fun b => g*e*b ∈ S),
       (ArithmeticFunction.moebius e : ℝ) * w (g*e*a) * w (g*e*b) * F (g*e^2*a*b)) =
    ∑ i ∈ S, ∑ j ∈ S, if g*e ∣ Nat.gcd i j then
      (ArithmeticFunction.moebius e : ℝ) * (w i * w j * F ((i/g)*j)) else 0 := by
  let K (i j : ℕ) := (ArithmeticFunction.moebius e : ℝ) * (w i * w j * F ((i/g)*j))
  have hd : 0 < g*e := Nat.mul_pos hg he
  calc
    _ = ∑ a ∈ (Icc 1 M).filter (fun a => g*e*a ∈ S),
        ∑ b ∈ (Icc 1 M).filter (fun b => g*e*b ∈ S), K (g*e*a) (g*e*b) := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      have hdiv : g*e*a/g = e*a := by rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hg]
      have hphase : (e*a)*(g*e*b) = g*e^2*a*b := by ring
      simp only [K, hdiv, hphase]
      ring
    _ = ∑ i ∈ S.filter (g*e ∣ ·), ∑ j ∈ S.filter (g*e ∣ ·), K i j := by
      simp_rw [sum_scaled hb hd]
      exact sum_scaled hb hd (fun i => ∑ j ∈ S.filter (g*e ∣ ·), K i j)
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : g*e ∣ i
      · simp [hi, sum_filter, Nat.dvd_gcd_iff, K]
      · simp [hi, Nat.dvd_gcd_iff]

/-- For each pair in the support the inner Möbius sums recover its lcm phase. -/
private theorem recover_pair {M i j : ℕ} (hi : i ∈ Icc 1 M) (w F : ℕ → ℝ) :
    (∑ g ∈ Icc 1 M, ∑ e ∈ Icc 1 M, if g*e ∣ Nat.gcd i j then
      (ArithmeticFunction.moebius e : ℝ) * (w i * w j * F ((i/g)*j)) else 0) =
      w i * w j * F (Nat.lcm i j) := by
  have hip := (mem_Icc.mp hi).1
  have hp : 0 < Nat.gcd i j := Nat.gcd_pos_of_pos_left j hip
  have hn : Nat.gcd i j ∈ Icc 1 M := mem_Icc.mpr
    ⟨hp, (Nat.le_of_dvd hip (Nat.gcd_dvd_left i j)).trans (mem_Icc.mp hi).2⟩
  have hphase : (i / Nat.gcd i j) * j = Nat.lcm i j := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left i j), Nat.gcd_mul_lcm]
  calc
    _ = ∑ g ∈ Icc 1 M, (if g = Nat.gcd i j then 1 else 0) *
          (w i * w j * F ((i/g)*j)) := by
      apply sum_congr rfl
      intro g hg
      rw [← select_gcd hn (mem_Icc.mp hg).1, sum_mul]
      apply sum_congr rfl
      intro e _
      split <;> simp_all
    _ = _ := by simp [ite_mul, hn, hphase]

theorem gcd_separate (S : Finset ℕ) (M : ℕ) (hb : S ⊆ Finset.Icc 1 M) (w F : ℕ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, w i * w j * F (Nat.lcm i j)) =
    ∑ g ∈ Finset.Icc 1 M, ∑ e ∈ Finset.Icc 1 M,
    ∑ a ∈ (Finset.Icc 1 M).filter (fun a => g*e*a ∈ S),
    ∑ b ∈ (Finset.Icc 1 M).filter (fun b => g*e*b ∈ S),
      (ArithmeticFunction.moebius e : ℝ) * w (g*e*a) * w (g*e*b) * F (g*e^2*a*b) := by
  let B := Icc 1 M
  let K (g e i j : ℕ) := if g*e ∣ Nat.gcd i j then
    (ArithmeticFunction.moebius e : ℝ) * (w i * w j * F ((i/g)*j)) else 0
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ g ∈ B, ∑ e ∈ B, K g e i j := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j _
      exact (recover_pair (j := j) (hb hi) w F).symm
    _ = ∑ ij ∈ S ×ˢ S, ∑ ge ∈ B ×ˢ B, K ge.1 ge.2 ij.1 ij.2 := by
      simp only [sum_product]
    _ = ∑ g ∈ B, ∑ e ∈ B, ∑ i ∈ S, ∑ j ∈ S, K g e i j := by
      rw [sum_comm]
      simp only [sum_product]
    _ = _ := by
      apply sum_congr rfl
      intro g hg
      apply sum_congr rfl
      intro e he
      exact (fixed_scales hb (mem_Icc.mp hg).1 (mem_Icc.mp he).1 w F).symm

end Legendre.P2.Fourier
