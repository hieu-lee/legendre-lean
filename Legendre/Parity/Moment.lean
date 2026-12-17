import Legendre.Dyadic
import Legendre.LcmMoment
import Mathlib.Data.Nat.Factorization.Basic

/-!
Square-mean control for multiplying a rough cofactor by a freely
weighted divisor. No pointwise estimate for τ, or admissibility
condition on the prime factors of the extra divisor, is needed.
-/

open Finset
namespace Legendre.PrimeTransfer

private theorem divisor_pairs (N : ℕ) :
    (∑ u ∈ Ioc 0 N, u.divisors.card^2) =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, N / (a.lcm b) := by
  let S := Ioc 0 N
  have he (u : ℕ) (hu : u ∈ S) :
      ((S ×ˢ S).filter fun z => z.1.lcm z.2 ∣ u) = u.divisors ×ˢ u.divisors := by
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hu
    ext z
    rw [mem_filter,mem_product,mem_product,Nat.lcm_dvd_iff,Nat.mem_divisors,Nat.mem_divisors]
    have hsub {d : ℕ} (h : d ∣ u) := mem_Ioc.mpr
      ⟨Nat.pos_of_dvd_of_pos h hl,(Nat.le_of_dvd hl h).trans hh⟩
    exact ⟨fun h => ⟨⟨h.2.1,hl.ne'⟩,h.2.2,hl.ne'⟩,
      fun h => ⟨⟨hsub h.1.1,hsub h.2.1⟩,h.1.1,h.2.1⟩⟩
  calc
    _ = ∑ u ∈ S, ∑ z ∈ S ×ˢ S, if z.1.lcm z.2 ∣ u then 1 else 0 := by
      refine sum_congr rfl fun u hu => ?_
      rw [← sum_filter,he u hu,sum_const,card_product,Nat.nsmul_eq_mul,mul_one,sq]
    _ = _ := by
      rw [sum_comm,sum_product]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [←sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]
      exact Nat.Ioc_filter_dvd_card_eq_div _ _

private theorem divisor_mean (i : ℕ) :
    (∑ u ∈ Ioc 0 (2^i), (u.divisors.card:ℝ)^2) ≤ (2:ℝ)^i*((i:ℝ)+1)^3 := by
  let N := (2:ℕ)^i
  let S := Ioc 0 N
  have hdiv (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) :
      (↑(N/a.lcm b):ℚ) ≤ N*(1/((a.lcm b):ℚ)) := by
    have hl := Nat.lcm_pos (mem_Ioc.mp ha).1 (mem_Ioc.mp hb).1
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast hl : (0:ℚ) < a.lcm b)]
    exact_mod_cast Nat.div_mul_le_self _ _
  have hh : (↑(∑ u ∈ S, u.divisors.card^2):ℚ) ≤ (N:ℚ)*((i:ℚ)+1)^3 := by
    rw [divisor_pairs]
    simp only [Nat.cast_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Legendre.Spectral.lcm_two i)
      (Nat.cast_nonneg N))
    simp only [mul_sum]
    exact sum_le_sum fun a ha => sum_le_sum fun b hb => hdiv a ha b hb
  have he : (↑(∑ u ∈ S, u.divisors.card^2):ℝ) ≤ (N:ℝ)*((i:ℝ)+1)^3 := by
    exact_mod_cast hh
  simpa only [S,N,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] using he

/-- A dyadic average can absorb divisor-bounded weights at a cost of
two powers of the bit length, independent of prime factorizations. -/
theorem divisor_norm {i t : ℕ} (hi : i < t)
    {α : ℕ → ℝ} (ha : ∀ u ∈ Ioc (2^i) (2*2^i), |α u| ≤ (u.divisors.card:ℝ)) :
    (∑ u ∈ Ioc (2^i) (2*2^i), |α u / (2*((t:ℝ)+1)^2)|^2) ≤ ((2^i:ℕ):ℝ) := by
  have hsub : Ioc (2^i) (2*2^i) ⊆ Ioc (0:ℕ) (2^(i+1)) := by
    rw [pow_succ']
    exact Ioc_subset_Ioc_left (Nat.zero_le _)
  simp only [abs_div,abs_of_pos (by positivity : 0 < 2*((t:ℝ)+1)^2),div_pow,←Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun u hu => pow_le_pow_left₀ (abs_nonneg _) (ha u hu) 2).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  refine (divisor_mean (i+1)).trans ?_
  have h1 : (1:ℝ) ≤ t+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have he : ((i+1:ℕ):ℝ)+1 ≤ t+1 := by exact_mod_cast (show i+1+1 ≤ t+1 by omega)
  rw [pow_succ]
  push_cast
  calc
    _ ≤ (2:ℝ)^i*2*((t:ℝ)+1)^3 := by
      push_cast at he
      gcongr
    _ ≤ (2:ℝ)^i*2*((t:ℝ)+1)^3*(2*((t:ℝ)+1)) :=
      le_mul_of_one_le_right (by positivity) (by linarith only [h1])
    _ = _ := by ring

end Legendre.PrimeTransfer
