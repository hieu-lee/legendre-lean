import Legendre.Selberg
import Legendre.LcmMoment

/-!
# Tensoring two Selberg majorants

A finite family carries two integer coordinates. The two divisibility
tests need not be independent: their joint counts are compared with
X/(de), charging one fixed error and one reciprocal error. Squared
Selberg weights majorize simultaneous roughness, and a fourfold lcm
moment pays the reciprocal errors at a polylogarithmic cost.
-/

open Finset
namespace Legendre.PairSieve
open Density Rough

private def rows (D : ℕ) := (Ioc 0 D) ×ˢ (Ioc 0 D)
private def md (r : ℕ × ℕ) := r.1.lcm r.2
private def wt (D : ℕ) (r : ℕ × ℕ) := weight D r.1 * weight D r.2

private theorem row_bounds {D : ℕ} {r : ℕ × ℕ} (h : r ∈ rows D) :
    0 < md r ∧ md r ≤ D^2 := by
  obtain ⟨ha,hb⟩ := mem_product.mp h
  obtain ⟨ha,ha'⟩ := mem_Ioc.mp ha
  obtain ⟨hb,hb'⟩ := mem_Ioc.mp hb
  exact ⟨Nat.lcm_pos ha hb, (Nat.lcm_le_mul ha hb).trans ((Nat.mul_le_mul ha' hb').trans_eq
    (pow_two D).symm)⟩

private theorem diagonal (D X : ℕ) :
    ∑ r ∈ rows D, wt D r * (X / (md r:ℚ)) = X * mass D := by
  rw [rows,sum_product]
  exact weight_mean D X

private theorem expansion (D n : ℕ) :
    score D n ^ 2 = ∑ r ∈ rows D, if md r ∣ n then wt D r else 0 := by
  rw [score,pow_two,sum_mul_sum,rows,sum_product]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [md,wt,Nat.lcm_dvd_iff,ha,hb]

private theorem pair_main (D : ℕ) (X : ℚ) :
    (∑ r ∈ rows D, ∑ s ∈ rows D,
      wt D r * wt D s * (X / (md r * md s:ℚ))) = X * mass D ^ 2 := by
  have he : (∑ r ∈ rows D, wt D r * (1 / (md r:ℚ))) = mass D := by
    simpa only [Nat.cast_one,one_mul] using diagonal D 1
  rw [← he,pow_two,sum_mul_sum,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by ring

variable {ι : Type*}

/-- Joint divisibility test before sieving. -/
def joint (S : Finset ι) (f g : ι → ℕ) (d e : ℕ) :=
  S.filter (fun z => d ∣ f z ∧ e ∣ g z)

private theorem pair_energy (D : ℕ) (S : Finset ι) (f g : ι → ℕ) :
    (∑ z ∈ S, score D (f z)^2 * score D (g z)^2) =
      ∑ r ∈ rows D, ∑ s ∈ rows D,
        wt D r * wt D s * (joint S f g (md r) (md s)).card := by
  simp only [expansion,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_comm _ ((joint _ _ _ _ _).card:ℚ), ← nsmul_eq_mul, ← sum_const,joint,sum_filter]
  exact sum_congr rfl fun z _ => by
    by_cases h : md r ∣ f z <;> by_cases k : md s ∣ g z <;> simp [h,k]

private theorem pair_error (k : ℕ) (A B : ℚ) (ha : 0 ≤ A) :
    (∑ r ∈ rows (2^k), ∑ s ∈ rows (2^k), (A / ((md r:ℚ)*md s) + B)) ≤
      A*((k:ℚ)+1)^15 + B*(2:ℚ)^(4*k) := by
  let D := 2^k
  have hl : (∑ r ∈ rows D, ∑ s ∈ rows D, 1/((md r:ℚ)*md s)) ≤ ((k:ℚ)+1)^15 := by
    refine le_trans ?_ (Spectral.lcm_four k)
    rw [rows,sum_product]
    refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
    rw [sum_product]
    refine sum_le_sum fun c hc => sum_le_sum fun d hd => ?_
    have h₁ := Nat.lcm_pos (mem_Ioc.mp ha).1 (mem_Ioc.mp hb).1
    have h₂ := Nat.lcm_pos (mem_Ioc.mp hc).1 (mem_Ioc.mp hd).1
    simp only [md]
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos h₁ h₂) (by exact_mod_cast Nat.lcm_pos h₁ h₂),
      one_mul,one_mul]
    exact_mod_cast Nat.lcm_le_mul h₁ h₂
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hl ha) (le_refl _))
  simp only [sum_add_distrib, mul_sum, mul_one_div, sum_const,nsmul_eq_mul]
  rw [rows,card_product,Nat.card_Ioc,Nat.sub_zero,Nat.mul_comm 4 k,pow_mul]
  push_cast
  exact le_of_eq (by ring)

/-- Simultaneous roughness in two integer labels, controlled by all
joint divisor discrepancies up to the square of the sieve cutoff. -/
theorem tensor_bound {k : ℕ} (hk : 4 ≤ k)
    (S R : Finset ι) (f g : ι → ℕ) {X A B : ℚ} (ha : 0 ≤ A)
    (hsub : R ⊆ S)
    (hr : ∀ z ∈ R, ∀ p ∈ through (2^k), ¬p ∣ f z ∧ ¬p ∣ g z)
    (h : ∀ d e : ℕ, 0 < d → 0 < e → d ≤ (2^k)^2 → e ≤ (2^k)^2 →
      |((joint S f g d e).card:ℚ) - X/((d:ℚ)*e)| ≤ A/((d:ℚ)*e)+B) :
    (R.card:ℚ) ≤ X/(mass (2^k))^2 + A*((k:ℚ)+1)^15 + B*(2:ℚ)^(4*k) := by
  let D := 2^k
  let M := mass D
  have hm : 0 < M := by
    have hl := mass_lower hk
    change 0 < mass (2^k)
    linarith only [hl,Nat.cast_nonneg (α:=ℚ) k]
  have hlo : (R.card:ℚ)*M^4 ≤ ∑ z ∈ S, score D (f z)^2 * score D (g z)^2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      (fun z _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun z hz => ?_
    have hD : 1 ≤ D := Nat.one_le_pow _ _ (by decide)
    rw [score_rough hD (fun p hp => (hr z hz p hp).1),score_rough hD
      (fun p hp => (hr z hz p hp).2)]
    exact le_of_eq (by unfold M; ring)
  have hw (r : ℕ × ℕ) : |wt D r| ≤ M^2 := by
    rw [wt,abs_mul,pow_two]
    exact mul_le_mul (abs_weight_le _ _) (abs_weight_le _ _) (abs_nonneg _) hm.le
  have herr :
      (∑ z ∈ S, score D (f z)^2 * score D (g z)^2) - X*M^2 ≤
        (A*((k:ℚ)+1)^15 + B*(2:ℚ)^(4*k))*M^4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pair_error k A B ha) (by positivity))
    rw [pair_energy,show X*M^2 = _ from (pair_main D X).symm, ← sum_sub_distrib,sum_mul]
    refine sum_le_sum fun r hr => ?_
    rw [← sum_sub_distrib,sum_mul]
    refine sum_le_sum fun s hs => ?_
    obtain ⟨hd,hD⟩ := row_bounds hr
    obtain ⟨he,hE⟩ := row_bounds hs
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_comm]
    refine mul_le_mul (h _ _ hd he hD hE) ?_ (abs_nonneg _) ((abs_nonneg _).trans (h _ _ hd he hD hE))
    rw [abs_mul,show M^4 = M^2*M^2 by ring]
    exact mul_le_mul (hw r) (hw s) (abs_nonneg _) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ (show 0 < M^4 by positivity)
  have he : X/M^2*M^4 = X*M^2 := by field_simp
  change _ ≤ (X/M^2 + _ + _)*M^4
  linarith only [hlo,herr,he]

end Legendre.PairSieve
