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

private def rows (D E : ℕ) := (Ioc 0 D) ×ˢ (Ioc 0 E)
private def md (r : ℕ × ℕ) := r.1.lcm r.2
private def wt (D E : ℕ) (r : ℕ × ℕ) := weight D r.1 * weight E r.2

private theorem row_bounds {D E : ℕ} {r : ℕ × ℕ} (h : r ∈ rows D E) :
    0 < md r ∧ md r ≤ D*E := by
  obtain ⟨ha,hb⟩ := mem_product.mp h
  obtain ⟨ha,ha'⟩ := mem_Ioc.mp ha
  obtain ⟨hb,hb'⟩ := mem_Ioc.mp hb
  exact ⟨Nat.lcm_pos ha hb, (Nat.lcm_le_mul ha hb).trans (Nat.mul_le_mul ha' hb')⟩

private theorem diagonal (D E X : ℕ) :
    ∑ r ∈ rows D E, wt D E r * (X / (md r:ℚ)) = X * mass (min D E) := by
  rw [rows,sum_product]
  exact weight_mean D E X

private theorem expansion (D E n : ℕ) :
    score D n * score E n = ∑ r ∈ rows D E, if md r ∣ n then wt D E r else 0 := by
  rw [score,score,sum_mul_sum,rows,sum_product]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [md,wt,Nat.lcm_dvd_iff,ha,hb]

private theorem pair_main (D E F G : ℕ) (X : ℚ) :
    (∑ r ∈ rows D E, ∑ s ∈ rows F G,
      wt D E r * wt F G s * (X / (md r * md s:ℚ))) = X * (mass (min D E) * mass (min F G)) := by
  have he (d e : ℕ) : (∑ r ∈ rows d e, wt d e r * (1 / (md r:ℚ))) = mass (min d e) := by
    simpa only [Nat.cast_one,one_mul] using diagonal d e 1
  rw [← he D E,← he F G,sum_mul_sum,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by ring

variable {ι : Type*}

/-- Joint divisibility test before sieving. -/
def joint (S : Finset ι) (f g : ι → ℕ) (d e : ℕ) :=
  S.filter (fun z => d ∣ f z ∧ e ∣ g z)

private theorem pair_energy (D E F G : ℕ) (S : Finset ι) (f g : ι → ℕ) :
    (∑ z ∈ S, (score D (f z) * score E (f z)) * (score F (g z) * score G (g z))) =
      ∑ r ∈ rows D E, ∑ s ∈ rows F G,
        wt D E r * wt F G s * (joint S f g (md r) (md s)).card := by
  simp only [expansion,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_comm _ ((joint _ _ _ _ _).card:ℚ), ← nsmul_eq_mul, ← sum_const,joint,sum_filter]
  exact sum_congr rfl fun z _ => by
    by_cases h : md r ∣ f z <;> by_cases k : md s ∣ g z <;> simp [h,k]

private theorem row_sub {D E U : ℕ} (hD : D ≤ U) (hE : E ≤ U) :
    rows D E ⊆ rows U U :=
  product_subset_product (Ioc_subset_Ioc_right hD) (Ioc_subset_Ioc_right hE)

private theorem pair_error {k D E F G : ℕ}
    (hD : D ≤ 2^k) (hE : E ≤ 2^k) (hF : F ≤ 2^k) (hG : G ≤ 2^k)
    (A B : ℚ) (ha : 0 ≤ A) :
    (∑ r ∈ rows D E, ∑ s ∈ rows F G, (A / ((md r:ℚ)*md s) + B)) ≤
      A*((k:ℚ)+1)^15 + B*(D*E*(F*(G:ℚ))) := by
  let U := 2^k
  have hl : (∑ r ∈ rows D E, ∑ s ∈ rows F G, 1/((md r:ℚ)*md s)) ≤ ((k:ℚ)+1)^15 := by
    refine le_trans ?_ (Spectral.lcm_four k)
    refine le_trans ?_ (show (∑ r ∈ rows U U, ∑ s ∈ rows U U, 1/((md r:ℚ)*md s)) ≤ _ from ?_)
    · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (row_sub hD hE)
        (fun _ _ _ => sum_nonneg fun _ _ => div_nonneg zero_le_one
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
      exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (row_sub hF hG)
        (fun _ _ _ => div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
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
  simp only [sum_add_distrib, mul_sum, mul_one_div, sum_const,nsmul_eq_mul,
    rows,card_product,Nat.card_Ioc,Nat.sub_zero,Nat.cast_mul]
  exact le_of_eq (by ring)

private theorem wt_bound (D E : ℕ) (r : ℕ × ℕ) : |wt D E r| ≤ mass D * mass E := by
  rw [wt,abs_mul]
  exact mul_le_mul (abs_weight_le _ _) (abs_weight_le _ _) (abs_nonneg _) (mass_nonneg _)

/-- Cross energy of two possibly different rectangular Selberg scores.
The exact main term is the mass of their intersection. -/
theorem cross_bound {k D E F G : ℕ} (hD : D ≤ 2^k) (hE : E ≤ 2^k)
    (hF : F ≤ 2^k) (hG : G ≤ 2^k) (S : Finset ι) (f g : ι → ℕ)
    {X A B : ℚ} (ha : 0 ≤ A)
    (h : ∀ d e : ℕ, 0 < d → 0 < e → d ≤ D*E → e ≤ F*G →
      |((joint S f g d e).card:ℚ) - X/((d:ℚ)*e)| ≤ A/((d:ℚ)*e)+B) :
    |(∑ z ∈ S, (score D (f z)*score E (f z))*(score F (g z)*score G (g z))) -
      X*(mass (min D E)*mass (min F G))| ≤
      (A*((k:ℚ)+1)^15 + B*(D*E*(F*(G:ℚ)))) * ((mass D*mass E)*(mass F*mass G)) := by
  have hn := mul_nonneg (mul_nonneg (mass_nonneg D) (mass_nonneg E))
    (mul_nonneg (mass_nonneg F) (mass_nonneg G))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pair_error hD hE hF hG A B ha) hn)
  rw [pair_energy,← pair_main,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  obtain ⟨hd,hD⟩ := row_bounds hr
  obtain ⟨he,hE⟩ := row_bounds hs
  rw [← mul_sub,abs_mul,mul_comm]
  refine mul_le_mul (h _ _ hd he hD hE) ?_ (abs_nonneg _) ((abs_nonneg _).trans (h _ _ hd he hD hE))
  rw [abs_mul]
  exact mul_le_mul (wt_bound _ _ _) (wt_bound _ _ _) (abs_nonneg _)
    (mul_nonneg (mass_nonneg _) (mass_nonneg _))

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
  have hx := cross_bound (k:=k) (D:=D) (E:=D) (F:=D) (G:=D)
    le_rfl le_rfl le_rfl le_rfl S f g ha (X:=X) (A:=A) (B:=B) (by simpa only [D,pow_two] using h)
  have he : (D:ℚ)*D*(D*D) = (2:ℚ)^(4*k) := by
    rw [Nat.mul_comm 4 k,pow_mul]
    unfold D
    push_cast
    ring
  simp only [min_self,←pow_two] at hx
  have he' : ((D:ℚ)^2)^2 = (2:ℚ)^(4*k) := by rw [pow_two,pow_two]; exact he
  rw [he',←pow_mul,show 2*2=4 by decide] at hx
  apply le_of_mul_le_mul_right _ (show 0 < M^4 by positivity)
  have hmain : X/M^2*M^4 = X*M^2 := by field_simp
  change _ ≤ (X/M^2 + _ + _)*M^4
  change |_ - X*M^2| ≤ _*M^4 at hx
  linarith only [hlo,(abs_le.mp hx).2,hmain]

/-- A one-coordinate upper sieve. Only the second-coordinate
congruences are required, so the total number of rows is D². -/
theorem single_bound {k : ℕ} (hk : 4 ≤ k)
    (S R : Finset ι) (f g : ι → ℕ) {X : ℕ} {A B : ℚ} (ha : 0 ≤ A)
    (hsub : R ⊆ S)
    (hr : ∀ z ∈ R, ∀ p ∈ through (2^k), ¬p ∣ g z)
    (h : ∀ c : ℕ, 0 < c → c ≤ (2^k)^2 →
      |((joint S f g 1 c).card:ℚ) - X/(c:ℚ)| ≤ A/c+B) :
    (R.card:ℚ) ≤ X/mass (2^k) + A*((k:ℚ)+1)^3 + B*(2:ℚ)^(2*k) := by
  let D := 2^k
  let M := mass D
  have hm : 0 < M := by
    have hl := mass_lower hk
    change 0 < mass (2^k)
    linarith only [hl,Nat.cast_nonneg (α:=ℚ) k]
  have hlo : (R.card:ℚ)*M^2 ≤ ∑ z ∈ S, score D (g z)^2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun z hz => ?_
    rw [score_rough (Nat.one_le_pow _ _ (by decide):1 ≤ D) (hr z hz)]
  have he : (∑ z ∈ S, score D (g z)^2) =
      ∑ r ∈ rows D D, wt D D r * (joint S f g 1 (md r)).card := by
    simp only [pow_two,expansion]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_comm _ ((joint _ _ _ _ _).card:ℚ), ← nsmul_eq_mul, ← sum_const,joint,sum_filter]
    simp only [one_dvd,true_and]
  have hl : (∑ r ∈ rows D D, 1 / (md r:ℚ)) ≤ ((k:ℚ)+1)^3 := by
    rw [rows,sum_product]
    exact Spectral.lcm_two k
  have hu : (∑ r ∈ rows D D, (A/(md r:ℚ)+B)) ≤ A*((k:ℚ)+1)^3 + B*(2:ℚ)^(2*k) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hl ha) (le_refl _))
    simp only [sum_add_distrib, mul_sum, mul_one_div, sum_const,nsmul_eq_mul]
    rw [rows,card_product,Nat.card_Ioc,Nat.sub_zero,Nat.mul_comm 2 k,pow_mul]
    unfold D
    push_cast
    exact le_of_eq (by ring)
  have herr :
      (∑ z ∈ S, score D (g z)^2) - X*M ≤
        (A*((k:ℚ)+1)^3 + B*(2:ℚ)^(2*k))*M^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
    rw [he,show X*M = _ from (by simpa only [min_self] using (diagonal D D X).symm), ← sum_sub_distrib,sum_mul]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨hc,hC⟩ := row_bounds hr
    rw [←pow_two] at hC
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_comm,wt,abs_mul,pow_two]
    exact mul_le_mul (h _ hc hC) (mul_le_mul (abs_weight_le _ _) (abs_weight_le _ _)
      (abs_nonneg _) hm.le) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (h _ hc hC))
  apply le_of_mul_le_mul_right _ (show 0 < M^2 by positivity)
  have hmain : X/M*M^2 = X*M := by field_simp
  change _ ≤ (X/M + _ + _)*M^2
  linarith only [hlo,herr,hmain]

end Legendre.PairSieve
