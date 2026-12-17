import Legendre.MaxShift.Order
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section
open scoped Classical

/-- Translate signed tangent offsets exactly, with no truncation error or
multiplicity when the stationary center lies outside the denominator box. -/
private theorem offset_sum (U w : ℕ) (c : ℤ) (f : ℕ → ℂ) :
  (∑ u ∈ Ioc U (2*U), if c-(w:ℤ) ≤ u ∧ (u:ℤ) ≤ c+w then f u else 0) =
  ∑ j ∈ range (2*w+1), if U < (c+(j-w:ℤ)).toNat ∧ (c+(j-w:ℤ)).toNat ≤ 2*U
    then f ((c+(j-w:ℤ)).toNat) else 0 := by
  classical
  rw [←sum_filter,←sum_filter]
  let t (u : ℕ) := ((u:ℤ)-c+w).toNat
  let v (j : ℕ) := (c+(j-w:ℤ)).toNat
  have t_inv (u : ℕ) (hu : c-(w:ℤ) ≤ u) : v (t u)=u := by dsimp [t,v]; omega
  have v_inv (j : ℕ) (hj : 0 < v j) : t (v j)=j := by dsimp [v] at hj; dsimp [t,v]; omega
  refine sum_bij' (fun u _ => t u) (fun j _ => v j) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hl,hh⟩ := mem_filter.mp hu
    have he := t_inv u hh.1
    have hj : t u < 2*w+1 := by dsimp [t]; omega
    exact mem_filter.mpr ⟨mem_range.mpr hj,show U < v (t u) ∧ v (t u) ≤ 2*U by rw [he]; exact mem_Ioc.mp hl⟩
  · intro j hj
    obtain ⟨hl,hh⟩ := mem_filter.mp hj
    have hlen := mem_range.mp hl
    have hpos : 0 < v j := Nat.zero_lt_of_lt hh.1
    have he := v_inv j hpos
    refine mem_filter.mpr ⟨mem_Ioc.mpr hh,?_⟩
    dsimp [v] at hpos ⊢
    omega
  · intro u hu; exact t_inv u ((mem_filter.mp hu).2.1)
  · intro j hj; exact v_inv j (Nat.zero_lt_of_lt ((mem_filter.mp hj).2.1))
  · intro u hu; exact congrArg f (t_inv u ((mem_filter.mp hu).2.1)).symm

private theorem index_shift (R : ℕ) (G : ℕ → ℂ) :
    (∑ m ∈ range R, G (m+1)) = ∑ m ∈ Icc 1 R, G m := by
  refine sum_bij' (fun m _ => m+1) (fun m _ => m-1) ?_ ?_ ?_ ?_ ?_
  · intro m hm; change m+1 ∈ Icc 1 R; have := mem_range.mp hm; exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro m hm; change m-1 ∈ range R; obtain ⟨hl,hh⟩ := mem_Icc.mp hm; exact mem_range.mpr (by omega)
  · intro m _; change m+1-1=m; omega
  · intro m hm; change m-1+1=m; have := (mem_Icc.mp hm).1; omega
  · intros; rfl

private def stepValue (A θ : ℝ) (U ℓ k : ℕ) (s : ℤ) : ℂ :=
  if U < ordinate A ℓ s k ∧ ordinate A ℓ s k ≤ 2*U then e (A*k/(ordinate A ℓ s k)-θ*k) else 0

private theorem row_assembly {A P θ : ℝ} {k R U : ℕ}
    (ho : ∀ m < R, m≠0 → hiCut A P k (m+1) < loCut A P k m)
    (hn : ∀ u ∈ Ioc U (2*U), ¬before A P k R u) :
    (∑ u ∈ Ioc U (2*U), e (A*k/u-θ*k)) =
      (∑ ℓ ∈ Icc 1 R, ∑ j ∈ range (2*tangentRadius P ℓ+1),
        stepValue A θ U ℓ k ((j:ℤ)-tangentRadius P ℓ)) +
      ∑ m ∈ range R, farKernel A P θ U k m := by
  let f (u : ℕ) := e (A*k/u-θ*k)
  have he (m : ℕ) : (∑ u ∈ Ioc U (2*U), if nearPred A P k m u then f u else 0) =
      ∑ j ∈ range (2*tangentRadius P m+1), stepValue A θ U m k ((j:ℤ)-tangentRadius P m) := by
    simpa only [nearPred,loCut,hiCut,ordinate,center,stepValue,f] using
      offset_sum U (tangentRadius P m) (center A k m) f
  have hg (m : ℕ) : (∑ u ∈ Ioc U (2*U), if farPred A P k m u then f u else 0) = farKernel A P θ U k m := by
    simp only [farKernel,sum_filter,f]
  calc
    _ = ∑ u ∈ Ioc U (2*U), ∑ m ∈ range R, ((if nearPred A P k (m+1) u then f u else 0)+
        (if farPred A P k m u then f u else 0)) := sum_congr rfl fun u hu => point_partition (f u) ho (hn u hu)
    _ = (∑ m ∈ range R, ∑ j ∈ range (2*tangentRadius P (m+1)+1), stepValue A θ U (m+1) k ((j:ℤ)-tangentRadius P (m+1)))+
        ∑ m ∈ range R, farKernel A P θ U k m := by rw [sum_comm]; simp only [sum_add_distrib,he,hg]
    _ = _ := congrArg (· + _) (index_shift R (fun ℓ => ∑ j ∈ range (2*tangentRadius P ℓ+1), stepValue A θ U ℓ k ((j:ℤ)-tangentRadius P ℓ)))

/-- Exact row/column and signed-offset reassembly. In the first sum each
stationary column is a truncated square-root cell; in the second each row
is a complete nonstationary complement. -/
theorem kernel_assembly {A P θ : ℝ} {a z R U : ℕ} (hA : 0 < A) (hP : 0 < P) (hR : 0 < R)
    (hspace : 144*(R:ℝ)^3*(P^5300+1)^2 ≤ A*(a+1)) (hmax : A*z ≤ (R:ℝ)*U^2) :
    (∑ k ∈ Ioc a z, ∑ u ∈ Ioc U (2*U), e (A*k/u-θ*k)) =
      (∑ ℓ ∈ Icc 1 R, ∑ j ∈ range (2*tangentRadius P ℓ+1),
        cellKernel A θ a z U ℓ ((j:ℤ)-(tangentRadius P ℓ:ℤ))) +
      ∑ k ∈ Ioc a z, ∑ m ∈ range R, farKernel A P θ U k m := by
  have hk (k : ℕ) (he : k ∈ Ioc a z) := mem_Ioc.mp he
  have he (k : ℕ) (he' : k ∈ Ioc a z) := row_assembly (θ:=θ) (U:=U) (A:=A) (k:=k) (P:=P) (R:=R)
    (fun m hm hm' => strip_order hA hP (Nat.zero_lt_of_lt (hk k he').1) (Nat.pos_of_ne_zero hm') hm
      (hspace.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (hk k he').1 : (a:ℝ)+1 ≤ k) hA.le)))
    (fun u hu => not_before_last hA hR ((mem_Ioc.mp hu).1.le) ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hk k he').2) hA.le).trans hmax))
  rw [sum_congr rfl he,sum_add_distrib,add_left_inj,sum_comm]
  apply sum_congr rfl; intro ℓ _
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  simp only [stepValue,cellKernel,sum_filter]

end
end Legendre.SquareShift
