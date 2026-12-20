import Legendre.P2.Correction.Shift
import Legendre.P2.Selberg.Gram

/-!
# Corrections on smooth supports

For a prime below the cap, the shifted auxiliary support fits under any
base radius at least the marking prime times the auxiliary radius.
-/

open Finset

namespace Legendre.P2.Correction
noncomputable section

open Selberg

theorem auxiliary_shift_subset {R z ρ : ℝ} {p : ℕ} (hp : p.Prime)
    (hpz : (p : ℝ) < z) (hρ : (p : ℝ) * ρ ≤ R) :
    (auxiliary (support R z) ρ p).image (p * ·) ⊆ support R z := by
  intro d hd
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
  obtain ⟨hkS, hkρ, hkp⟩ := mem_filter.mp hk
  obtain ⟨_, hsq, hz⟩ := mem_support.mp hkS
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine mem_support.mpr ⟨?_, (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hkp)).2
    ⟨hp.squarefree, hsq⟩, ?_⟩
  · push_cast
    exact (mul_lt_mul_of_pos_left hkρ hp0).trans_le hρ
  · intro q hq
    rw [Nat.primeFactors_mul hp.ne_zero hsq.ne_zero, hp.primeFactors, mem_union, mem_singleton] at hq
    rcases hq with rfl | hq
    · exact hpz
    · exact hz q hq

end
end Legendre.P2.Correction
