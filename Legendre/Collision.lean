import Legendre.Saw

/-!
# Multiplicity of the joint frequency h/v

For h ≥ h', reduce h/h' to a/b. Equality h v' = h' v forces
(h,v)=(a g,a d) and (h',v')=(b g,b d), with b ≤ a, g ≤ H/a
and d ≤ 2V/a. Summing this box over a leaves one harmonic factor.
-/

open Finset
namespace Legendre.Reciprocal

private def codes (H V : ℕ) :=
  (Icc 1 H).sigma fun a => (Icc 1 a) ×ˢ ((Icc 1 (H/a)) ×ˢ (Icc 1 (2*V/a)))

private def pair (z : Σ _ : ℕ, ℕ × ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((z.1*z.2.2.1,z.1*z.2.2.2),(z.2.1*z.2.2.1,z.2.1*z.2.2.2))

private theorem encode {h v k w H V : ℕ} (hh : h ∈ Icc 1 H) (hv : v ∈ Ioc V (2*V))
    (hk : k ∈ Icc 1 H) (hkh : k ≤ h) (he : h*w=k*v) :
    ((h,v),(k,w)) ∈ (codes H V).image pair := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hh
  obtain ⟨vl,vu⟩ := mem_Ioc.mp hv
  obtain ⟨kl,_⟩ := mem_Icc.mp hk
  obtain ⟨g,a,b,hg,hab,rfl,rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left k hl)
  have ha := Nat.pos_of_mul_pos_right hl
  have hb := Nat.pos_of_mul_pos_right kl
  have h₁ : a*w=b*v := by
    apply Nat.eq_of_mul_eq_mul_right hg
    linarith only [he]
  have h₂ : a ∣ v := hab.dvd_of_dvd_mul_left (h₁ ▸ dvd_mul_right a w)
  obtain ⟨d,rfl⟩ := h₂
  have hw : w=b*d := by
    apply Nat.eq_of_mul_eq_mul_left ha
    linarith only [h₁]
  have hd := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt vl)
  refine mem_image.mpr ⟨⟨a,b,g,d⟩,mem_sigma.mpr ⟨mem_Icc.mpr
    ⟨ha,(Nat.le_mul_of_pos_right _ hg).trans hu⟩,mem_product.mpr ⟨mem_Icc.mpr
    ⟨hb,Nat.le_of_mul_le_mul_right hkh hg⟩,mem_product.mpr ⟨mem_Icc.mpr
    ⟨hg,(Nat.le_div_iff_mul_le ha).mpr (by rwa [mul_comm])⟩,mem_Icc.mpr
    ⟨hd,(Nat.le_div_iff_mul_le ha).mpr (by rwa [mul_comm])⟩⟩⟩⟩,?_⟩
  rw [hw]; rfl

private theorem boxes (H V : ℕ) : ((codes H V).card:ℝ) ≤ 2*H*V*harmonic H := by
  simp only [codes,card_sigma,card_product,Nat.card_Icc,Nat.add_sub_cancel,
    Nat.cast_sum,harmonic,mul_sum]
  refine sum_le_sum fun a ha => ?_
  have h₀ : (0:ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
  rw [←mul_div_assoc,mul_one,le_div_iff₀ h₀]
  have h := Nat.mul_le_mul (Nat.div_mul_le_self H a) (Nat.div_mul_le_self (2*V) a)
  have h' : a*(H/a*(2*V/a))*a ≤ 2*H*V := by linarith only [h]
  exact_mod_cast h'

/-- The sum of the joint-frequency multiplicities loses only one
harmonic factor, uniformly over both lengths. -/
theorem bin_collision {H V : ℕ} :
    let S := (Icc 1 H) ×ˢ (Ioc V (2*V))
    (∑ z ∈ S, ((S.filter (fun w => z.1*w.2 = w.1*z.2)).card:ℝ)) ≤
      4*H*V*harmonic H := by
  intro S
  let T := (S ×ˢ S).filter (fun z => z.1.1*z.2.2=z.2.1*z.1.2)
  let A := (codes H V).image pair
  have hc : T ⊆ A ∪ A.image Prod.swap := by
    rintro ⟨⟨h,v⟩,⟨k,w⟩⟩ hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    obtain ⟨hh,hv⟩ := mem_product.mp h₁
    obtain ⟨hk,hw⟩ := mem_product.mp h₂
    rcases le_total k h with hl | hl
    · exact mem_union_left _ (encode hh hv hk hl he)
    · exact mem_union_right _ (mem_image.mpr ⟨((k,w),(h,v)),encode hk hw hh hl he.symm,rfl⟩)
  have hcard : T.card ≤ (codes H V).card + (codes H V).card :=
    (card_le_card hc).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le (card_image_le.trans card_image_le)))
  have he : (∑ z ∈ S, ((S.filter (fun w => z.1*w.2 = w.1*z.2)).card:ℝ)) = T.card := by
    simp only [T,card_filter,sum_product,Nat.cast_sum]
  rw [he]
  have hh : (T.card:ℝ) ≤ (codes H V).card + ((codes H V).card:ℝ) := by exact_mod_cast hcard
  linarith only [hh,boxes H V]

end Legendre.Reciprocal
