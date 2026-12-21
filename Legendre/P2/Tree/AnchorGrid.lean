import Legendre.P2.Greaves.Ledger
import Legendre.P2.Primes.Finite
import Legendre.P2.Primes.FiniteLog
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Legendre.P2.Tree

open Finset Real

/-- The strict odd-prime sieve product, with the factor at 2 omitted. -/
noncomputable def oddDensity (z : ℝ) : ℝ :=
  ∏ p ∈ (Greaves.primesBelow z).filter (fun p => 3 ≤ p), (1 - 1 / (p : ℝ))

namespace Anchor

private theorem factor_pos {p : ℕ} (hp : 3 ≤ p) : 0 < 1 - 1 / (p : ℝ) := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

private theorem factor_le_one (p : ℕ) : 1 - 1 / (p : ℝ) ≤ 1 := by
  have h : 0 ≤ 1 / (p : ℝ) := by positivity
  linarith

/-- The closed integer prefix of the same Euler product. -/
noncomputable def prefixProduct (n : ℕ) : ℝ :=
  ∏ p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ 3 ≤ p), (1 - 1 / (p : ℝ))

theorem prefix_pos (n : ℕ) : 0 < prefixProduct n :=
  prod_pos fun _ h => factor_pos (mem_filter.mp h).2.2

theorem oddDensity_eq_prefix {n : ℕ} {z : ℝ} (hn : (n : ℝ) < z) (hz : z ≤ (n : ℝ) + 1) :
    oddDensity z = prefixProduct n := by
  unfold oddDensity prefixProduct
  congr 1
  ext p
  simp only [mem_filter, Greaves.primesBelow, Greaves.mem_primesIn, mem_range]
  have hp : (p : ℝ) < z ↔ p < n + 1 := by
    constructor
    · intro h
      exact_mod_cast (h.trans_le hz : (p : ℝ) < (n : ℝ) + 1)
    · intro h
      have h' : (p : ℝ) ≤ n := by exact_mod_cast (show p ≤ n by omega)
      exact h'.trans_lt hn
  have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  tauto

theorem oddDensity_le_prefix {n : ℕ} {z : ℝ} (hz : (n : ℝ) < z) :
    oddDensity z ≤ prefixProduct n := by
  unfold oddDensity prefixProduct
  refine prod_le_prod_of_subset_of_le_one₀ ?_ (fun p hp => (factor_pos (mem_filter.mp hp).2).le)
    (fun p _ _ => factor_le_one p)
  intro p hp
  obtain ⟨hp', hpr, h3⟩ := mem_filter.mp hp
  have hpn : (p : ℝ) ≤ n := by exact_mod_cast (show p ≤ n by
    have := mem_range.mp hp'; omega)
  exact mem_filter.mpr ⟨Greaves.mem_primesIn.mpr ⟨hpr, Nat.cast_nonneg _, hpn.trans_lt hz⟩, h3⟩

theorem prefix_succ (n : ℕ) :
    prefixProduct (n + 1) =
      if (n + 1).Prime ∧ 3 ≤ n + 1 then (1 - 1 / ((n + 1 : ℕ) : ℝ)) * prefixProduct n
      else prefixProduct n := by
  rw [prefixProduct, range_add_one, filter_insert]
  split_ifs with hp
  · have hn : n + 1 ∉ (range (n + 1)).filter (fun p => p.Prime ∧ 3 ≤ p) :=
      fun h => Nat.lt_irrefl _ (mem_range.mp (mem_filter.mp h).1)
    simp only [prod_insert hn, prefixProduct]
  · rfl

def scale : ℕ := 10^15

/-- The running product is enclosed at a fixed integer scale. -/
def Encloses (n : ℕ) (v : ℕ × ℕ) : Prop :=
  (v.1 : ℝ) ≤ (scale : ℝ) * prefixProduct n ∧ (scale : ℝ) * prefixProduct n ≤ (v.2 : ℝ)

theorem initial : Encloses 2 (scale, scale) := by
  have h : (range (2 + 1)).filter (fun p => p.Prime ∧ 3 ≤ p) = ∅ := by
    ext p
    simp only [mem_filter, mem_range, notMem_empty, iff_false]
    omega
  simp [Encloses, prefixProduct, h]

theorem round_down (a p : ℕ) (hp : 0 < p) :
    ((a / p : ℕ) : ℝ) ≤ a / (p : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hp)).mpr
  exact_mod_cast Nat.div_mul_le_self a p

theorem round_up (a p : ℕ) (hp : 0 < p) :
    (a : ℝ) / p ≤ (((a + (p - 1)) / p : ℕ) : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hp)).mpr
  have h := Nat.lt_div_mul_add (a := a + (p - 1)) hp
  exact_mod_cast (show a ≤ (a + (p - 1)) / p * p by omega)

end Anchor
end Legendre.P2.Tree
