import Legendre.FactorShell
import Legendre.Rough

/-!
# Comparing sieve densities over long dyadic ranges

The endpoint loss in a short shell is paid once per 10,000 levels.
After multiplying the density by its dyadic level, each step costs at
most three times the initial density. No Mertens theorem is assumed.
-/

open Finset
namespace Legendre.PrecisionSieve
open Legendre.Rough

/-- Density of the complete prime sieve through the dyadic level k. -/
def euler (k : ℕ) := density (through (2^k))

theorem euler_pos (k : ℕ) : 0 < euler k :=
  density_pos (fun _ hp => (mem_filter.mp hp).2)

private theorem through_mono {l b : ℕ} (h : l ≤ b) : through (2^l) ⊆ through (2^b) := by
  intro p hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)⟩,(mem_filter.mp hp).2⟩

private theorem pieces {l b : ℕ} (h : l ≤ b) :
    density (through (2^b) \ through (2^l)) * euler l = euler b :=
  prod_sdiff (through_mono h)

theorem euler_antitone {l b : ℕ} (h : l ≤ b) : euler b ≤ euler l := by
  rw [← pieces h]
  refine mul_le_of_le_one_left (euler_pos _).le ?_
  apply prod_le_one
  · intro p hp
    have hpp := (mem_filter.mp (mem_sdiff.mp hp).1).2
    have hpos : (1:ℚ) < p := by exact_mod_cast hpp.one_lt
    exact sub_nonneg.mpr (by rw [div_le_iff₀ (by linarith : 0 < (p:ℚ)),one_mul]; exact hpos.le)
  · intro p _
    exact sub_le_self _ (div_nonneg zero_le_one (Nat.cast_nonneg p))

private theorem euler_step {l b : ℕ} (hl : 500000000 ≤ l) (hb : l ≤ b)
    (ht : b ≤ l + 10000) :
    ((l:ℚ)-3) * euler l ≤ b * euler b := by
  let T := through (2^b) \ through (2^l)
  have hp : ∀ p ∈ T, p.Prime ∧ 2^l < p ∧ p ≤ 2^b := by
    intro p h
    obtain ⟨hb',hl'⟩ := mem_sdiff.mp h
    obtain ⟨hi,hp⟩ := mem_filter.mp hb'
    obtain ⟨hpos,hu⟩ := mem_Ioc.mp hi
    exact ⟨hp, Nat.lt_of_not_ge (fun h => hl' (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hpos,h⟩,hp⟩)),hu⟩
  have hc := FactorShell.reciprocal (by omega : 0 < l) hb hp
  have hh : 1 - ((b-l+2 : ℕ):ℚ)/l ≤ density T :=
    (sub_le_sub_left hc _).trans (union_bound (fun p h => (hp p h).1))
  have hl' : (0:ℚ) < l := by exact_mod_cast (show 0 < l by omega)
  have he : b * (b-l+2) ≤ l * (b-l+3) := by
    have hsmall : (b-l)*(b-l+2) ≤ l :=
      (Nat.mul_le_mul (by omega : b-l ≤ 10000) (by omega : b-l+2 ≤ 10002)).trans
        (by omega)
    have hdiff : b = (b-l) + l := by omega
    rw [hdiff] at *
    simp only [Nat.add_sub_cancel] at *
    nlinarith
  have he' : (b:ℚ) * (((b-l+2 : ℕ):ℚ)/l) ≤ b-l+3 := by
    rw [← mul_div_assoc, div_le_iff₀ hl', mul_comm _ (l:ℚ)]
    have hc' : (b:ℚ) * ((b-l+2:ℕ):ℚ) ≤ l * ((b-l+3:ℕ):ℚ) := by exact_mod_cast he
    simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hb] using hc'
  have hu : (l:ℚ)-3 ≤ b * density T := by
    linarith only [he',mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℚ) b)]
  rw [← pieces hb, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (euler_pos _).le

private theorem euler_telescope {l b : ℕ} (hl : 500000000 ≤ l) (hb : l ≤ b) :
    (10000*(l:ℚ) - 3*(b-l+10000)) * euler l ≤ 10000*b*euler b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases h : b ≤ l + 10000
    · have hstep := euler_step hl hb h
      have hl' : (l:ℚ) ≤ b := by exact_mod_cast hb
      linarith only [hstep, mul_le_mul_of_nonneg_right hl' (euler_pos l).le]
    let t := b - 10000
    have ht : l ≤ t := by unfold t; omega
    have hstep := euler_step (hl.trans ht) (show t ≤ b by unfold t; omega)
      (by unfold t; omega)
    have hrec := ih t (by unfold t; omega) ht
    have hdiff : (b:ℚ) = t + 10000 := by exact_mod_cast (show b = t + 10000 by unfold t; omega)
    linarith only [hrec,hstep,euler_antitone ht,congrArg (fun u : ℚ => u * euler l) hdiff]

/-- At most a half-percent loss relative to the inverse-level scale over
a ratio of at most twelve. -/
theorem euler_ratio {l b : ℕ} (hl : 500000000 ≤ l) (hb : l ≤ b) (hu : b ≤ 12*l) :
    199 * (l:ℚ) * euler l ≤ 200 * b * euler b := by
  have hh : (3:ℚ)*b + 3*10000 ≤ 50*l :=
    by exact_mod_cast (show 3*b+3*10000 ≤ 50*l by omega)
  linarith only [euler_telescope hl hb, mul_le_mul_of_nonneg_right hh (euler_pos l).le,
    mul_nonneg (Nat.cast_nonneg (α := ℚ) l) (euler_pos l).le]

end Legendre.PrecisionSieve
