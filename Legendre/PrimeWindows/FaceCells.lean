import Legendre.PrimeWindows.AtlasRates

/-! Face incidence and bid transfer in the actual clipped square interval. -/
namespace Legendre.Atlas
open Finset LinearSieve Rough WeightedLabels PrimeTransfer.Graded
open scoped Classical
namespace Cells

def product (F : Finset ℕ) := ∏ p ∈ F, p

theorem decode {F : Finset ℕ} (h : ∀ p ∈ F, Nat.Prime p) :
    (product F).primeFactors = F := Nat.primeFactors_prod h

theorem clear {z : ℕ} {F : Finset ℕ} (h : ∀ p ∈ F, Nat.Prime p ∧ z < p) :
    Factor.Clear z (product F) := by
  constructor
  · apply squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hne
      apply Nat.coprime_iff_isRelPrime.mp
      apply (h p hp).1.coprime_iff_not_dvd.mpr
      intro hd
      exact hne (((h q hq).1.dvd_iff_eq (h p hp).1.ne_one).mp hd).symm
    · intro p hp
      exact (h p hp).1.prime.irreducible.squarefree
  · rw [decode (fun p hp => (h p hp).1)]
    exact fun p hp => (h p hp).2

theorem filter_face {J : Finset ℕ} (h : ∀ p ∈ J, Nat.Prime p) (m r : ℕ) :
    ((J.filter (· ∣ m)).powersetCard r) =
    (J.powersetCard r).filter (fun F => product F ∣ m) := by
  ext F
  simp only [mem_powersetCard,mem_filter]
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨⟨fun p hp => (mem_filter.mp (hl hp)).1, hr⟩,
      prod_primes_dvd _ (fun p hp => (h p (mem_filter.mp (hl hp)).1).prime)
        (fun _ hp => (mem_filter.mp (hl hp)).2)⟩
  · rintro ⟨⟨hs,hr⟩,hd⟩
    exact ⟨fun p hp => mem_filter.mpr ⟨hs hp,
      (dvd_prod_of_mem (fun i : ℕ => i) hp).trans hd⟩,hr⟩

theorem turnover (S J : Finset ℕ) (h : ∀ p ∈ J, Nat.Prime p)
    (r : ℕ) (w : Finset ℕ → ℚ) :
    (∑ m ∈ S, ∑ F ∈ (J.filter (· ∣ m)).powersetCard r, w F) =
      ∑ F ∈ J.powersetCard r, w F*(S.filter (product F ∣ ·)).card := by
  simp_rw [filter_face h, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro F _
  rw [←sum_filter]
  simp [mul_comm]

end Cells
end Legendre.Atlas
