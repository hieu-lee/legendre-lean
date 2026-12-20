-- Adapted from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G28/OddDyadic.lean
-- at commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- https://github.com/bernkastel299792458/legendre-almost-primes
import Legendre.P2.Fourier.Dyadic

/-! Right-closed dyadic boxes and their finite prime-axis truncation. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

def dyadicIndex (U : ℝ) (q : ℕ) : ℕ := ⌊Real.log (U/q) / Real.log 2⌋₊
def dyadicTop (U : ℝ) (j : ℕ) := U/2^j
def dyadicFiber (S : Finset ℕ) (U : ℝ) (j : ℕ) := S.filter (fun d => dyadicIndex U d = j)

theorem dyadicIndex_mem (U : ℝ) (q : ℕ) (hp : 0 < q) (hu : (q:ℝ) ≤ U) :
    dyadicTop U (dyadicIndex U q)/2 < q ∧ (q:ℝ) ≤ dyadicTop U (dyadicIndex U q) := by
  let j := dyadicIndex U q
  have hq : 0 < (q:ℝ) := by exact_mod_cast hp
  have Upos := hq.trans_le hu
  have lt2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ll : 0 ≤ Real.log (U/q)/Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hq).mpr hu)) lt2.le
  have lo : (j:ℝ)*Real.log 2 ≤ Real.log (U/q) := (le_div_iff₀ lt2).mp (Nat.floor_le ll)
  have hi : Real.log (U/q) < ((j:ℝ)+1)*Real.log 2 :=
    (div_lt_iff₀ lt2).mp (Nat.lt_floor_add_one _)
  have el := Real.exp_le_exp.mpr lo
  have eh := Real.exp_lt_exp.mpr hi
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_log (div_pos Upos hq)] at el
  rw [add_mul, one_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2),
    Real.exp_log (div_pos Upos hq)] at eh
  change U/2^j/2 < q ∧ (q:ℝ) ≤ U/2^j
  rw [div_div, div_lt_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  exact ⟨(div_lt_iff₀ hq).mp eh |>.trans_eq (mul_comm ..), (mul_comm ..).trans_le ((le_div_iff₀ hq).mp el)⟩

private theorem splitSum (S : Finset ℕ) (U : ℝ) (f : ℕ → ℝ) :
    (∑ j ∈ S.image (dyadicIndex U), ∑ q ∈ dyadicFiber S U j, f q) = ∑ q ∈ S, f q :=
  sum_fiberwise_of_maps_to (fun _ hq => mem_image_of_mem _ hq) _

theorem dyadicFiber_mem (S : Finset ℕ) (U : ℝ) (j : ℕ)
    (hS : ∀ d ∈ S, 0 < d ∧ (d : ℝ) ≤ U) {d : ℕ} (hd : d ∈ dyadicFiber S U j) :
    dyadicTop U j/2 < (d : ℝ) ∧ (d : ℝ) ≤ dyadicTop U j := by
  obtain ⟨h, hj⟩ := mem_filter.mp hd
  simpa only [hj] using dyadicIndex_mem U d (hS d h).1 (hS d h).2

theorem dyadic_partition (S T : Finset ℕ) (U V : ℝ) (F : ℕ → ℕ → ℝ) :
    ∑ q ∈ S, ∑ d ∈ T, F q d =
      ∑ j ∈ S.image (dyadicIndex U), ∑ k ∈ T.image (dyadicIndex V),
        ∑ q ∈ dyadicFiber S U j, ∑ d ∈ dyadicFiber T V k, F q d := by
  rw [← splitSum S U (fun q => ∑ d ∈ T, F q d)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s := T.image (dyadicIndex V)) (t := dyadicFiber S U j)]
  exact sum_congr rfl fun q _ => (splitSum T V (F q)).symm

/-- A lower bound on the label gives an upper bound on the box index, including
the case where it coincides with a dyadic endpoint. -/
theorem dyadicIndex_exp_le {a b : ℝ} (_hab : a ≤ b) {d : ℕ} (hd : Real.exp a ≤ (d : ℝ)) :
    dyadicIndex (Real.exp b) d ≤ ⌊(b-a)/Real.log 2⌋₊ := by
  have hd' : 0 < (d : ℝ) := (Real.exp_pos _).trans_le hd
  have hlog : a ≤ Real.log d := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos a) hd
  unfold dyadicIndex
  apply Nat.floor_mono
  rw [Real.log_div (Real.exp_ne_zero _) hd'.ne', Real.log_exp]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))

theorem sum_prime_dyadic_le {p a b : ℝ} (hp : 0 < p) (hab : a ≤ b) (S : Finset ℕ)
    (hS : ∀ d ∈ S, Real.exp a ≤ (d : ℝ)) :
    ∑ j ∈ S.image (dyadicIndex (Real.exp b)), ((2 : ℝ)^(-p))^j ≤
      (1-Real.exp (-p*(Real.log 2+b-a)))/(1-(2 : ℝ)^(-p)) := by
  let N := ⌊(b-a)/Real.log 2⌋₊+1
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : S.image (dyadicIndex (Real.exp b)) ⊆ range N := by
    intro j hj
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (dyadicIndex_exp_le hab (hS d hd)))
  have hN : (N : ℝ) ≤ 1+(b-a)/Real.log 2 := by
    dsimp [N]
    push_cast
    linarith [Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hl.le)]
  calc
    _ ≤ ∑ j ∈ range N, ((2 : ℝ)^(-p))^j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [show Real.log 2+b-a = Real.log 2+(b-a) by ring]
      exact sum_dyadic_le hp hN

end
end Legendre.P2.Fourier
