import Legendre.MaxShift.Dirichlet
import Legendre.LcmMoment
import Mathlib.Data.Nat.ModEq
open Finset
open scoped ComplexConjugate
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

/-- Simultaneous residue coordinates have multiplicity at most gcd(v,w),
without coprimality restrictions on the two denominator directions. -/
private theorem residue_price {v w : ℕ} (hv : 0 < v) (hw : 0 < w)
    (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ r ∈ range (v*w), f (r%v)*g (r%w) ≤ (v.gcd w)*(∑ i ∈ range v, f i)*∑ j ∈ range w, g j := by
  let L := v.lcm w
  let d := v.gcd w
  have hL : 0 < L := Nat.lcm_pos hv hw
  have hd : d*L=v*w := Nat.gcd_mul_lcm v w
  let code (r : ℕ) := (r/L,(r%v,r%w))
  let price (s : ℕ × ℕ × ℕ) := f s.2.1 * g s.2.2
  have hinj : Function.Injective code := by
    intro r s hh
    have h₀ : r/L=s/L := congrArg Prod.fst hh
    have h₁ : r%v=s%v := congrArg (fun x => x.2.1) hh
    have h₂ : r%w=s%w := congrArg (fun x => x.2.2) hh
    have h₃ : r%L=s%L := Nat.mod_lcm h₁ h₂
    calc
      r = r%L+L*(r/L) := (Nat.mod_add_div r L).symm
      _ = s%L+L*(s/L) := by rw [h₀,h₃]
      _ = s := Nat.mod_add_div s L
  have hsub : (range (v*w)).image code ⊆ range d ×ˢ (range v ×ˢ range w) := by
    intro s hs; obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hL).mpr (hd ▸ mem_range.mp hr)),
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hv),mem_range.mpr (Nat.mod_lt _ hw)⟩⟩
  calc
    _ = ∑ s ∈ (range (v*w)).image code, price s := by rw [sum_image hinj.injOn]
    _ ≤ ∑ s ∈ range d ×ˢ (range v ×ˢ range w), price s :=
      sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => mul_nonneg (hf _) (hg _))
    _ = _ := by simp only [sum_product,price,←mul_sum,sum_const,card_range,nsmul_eq_mul,←sum_mul]; ring

/-- The normalized ℓ¹ cost after completing the shared numerator frequency.
Only a gcd price and two harmonic factors remain; there is no H-factor. -/
theorem aperture_joint {v w H : ℕ} (hv : 0 < v) (hw : 0 < w) (hHv : H ≤ v) (hHw : H ≤ w) :
    (∑ r ∈ range (v*w), ‖aperture v H r‖*‖aperture w H r‖) ≤
      25*(v*w:ℝ)*(v.gcd w)*harmonic v*harmonic w := by
  have he := residue_price hv hw (fun i => ‖aperture v H i‖) (fun i => ‖aperture w H i‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  calc
    _ = ∑ r ∈ range (v*w), ‖aperture v H (r%v)‖*‖aperture w H (r%w)‖ := by
      refine sum_congr rfl fun r _ => ?_; rw [aperture_period hv H r,aperture_period hw H r]
    _ ≤ _ := he
    _ ≤ (v.gcd w)*(5*v*harmonic v)*(5*w*harmonic w) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (aperture_L1 hv hHv) (Nat.cast_nonneg _)) (aperture_L1 hw hHw)
        (sum_nonneg (fun _ _ => norm_nonneg _))
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (by unfold harmonic; positivity))
    _ = _ := by ring

/-- Aggregate gcd price across the dyadic denominator shell; it costs
three dyadic logarithms, not a power of its scale. -/
theorem gcd_shell {V g : ℕ} (hg : 2*V ≤ 2^g) :
    (∑ v ∈ Ioc V (2*V), ∑ w ∈ Ioc V (2*V), ((v.gcd w):ℝ)) ≤ 4*(V:ℝ)^2*((g:ℝ)+1)^3 := by
  let S := Ioc V (2*V)
  let D := Ioc 0 (2^g)
  have sub : S ⊆ D := fun v hv => mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hv).1,(mem_Ioc.mp hv).2.trans hg⟩
  have hb (v w : ℕ) (hv : v ∈ S) (hw : w ∈ S) : (v.gcd w:ℝ) ≤ 4*V^2*(1/((v.lcm w):ℝ)) := by
    have h₁ : ((v.gcd w):ℝ)*((v.lcm w):ℝ) = (v:ℝ)*w := by exact_mod_cast Nat.gcd_mul_lcm v w
    have h₂ : 0 < ((v.lcm w):ℝ) := by exact_mod_cast Nat.lcm_pos (Nat.zero_lt_of_lt (mem_Ioc.mp hv).1) (Nat.zero_lt_of_lt (mem_Ioc.mp hw).1)
    have h₃ := Nat.mul_le_mul (mem_Ioc.mp hv).2 (mem_Ioc.mp hw).2
    rw [mul_one_div,le_div_iff₀ h₂,h₁]
    exact_mod_cast (show v*w ≤ 4*V^2 by nlinarith only [h₃])
  have ho : (∑ v ∈ D, ∑ w ∈ D, 1/((v.lcm w):ℝ)) ≤ ((g:ℝ)+1)^3 := by
    have he := (Rat.cast_le (K:=ℝ)).mpr (Spectral.lcm_two g)
    push_cast at he
    exact he
  calc
    _ ≤ ∑ v ∈ S, ∑ w ∈ S, 4*(V:ℝ)^2*(1/((v.lcm w):ℝ)) := sum_le_sum (fun v hv => sum_le_sum (fun w hw => hb v w hv hw))
    _ = 4*(V:ℝ)^2*(∑ v ∈ S, ∑ w ∈ S, 1/((v.lcm w):ℝ)) := by simp only [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ ho
      calc
        _ ≤ ∑ v ∈ S, ∑ w ∈ D, 1/((v.lcm w):ℝ) := sum_le_sum fun v _ => sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)

end
end Legendre.SquareShift
