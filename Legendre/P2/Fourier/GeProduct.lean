import Legendre.P2.Fourier.EulerMoment
import Legendre.P2.Fourier.EulerTail
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! The g,e sum of Selberg mean-square factors is bounded by a single
Euler product for each power tuple. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

private theorem squarefree_weight_sum_le (S P : Finset ℕ) (f : Finset ℕ → ℝ)
    (hS : ∀ d ∈ S, Squarefree d ∧ d.primeFactors ⊆ P)
    (hf : ∀ T ⊆ P, 0 ≤ f T) :
    ∑ d ∈ S, f d.primeFactors ≤ ∑ T ∈ P.powerset, f T := by
  have hinj : Set.InjOn Nat.primeFactors (S : Set ℕ) := by
    intro d hd e he heq
    rw [← Nat.prod_primeFactors_of_squarefree (hS d hd).1,
      ← Nat.prod_primeFactors_of_squarefree (hS e he).1, heq]
  rw [← sum_image hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro T hT
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hT
    exact mem_powerset.mpr (hS d hd).2
  · exact fun _ hT _ => hf _ (mem_powerset.mp hT)

private theorem EulerMoment_eq_split (P : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (hP : ∀ p ∈ P, p.Prime) (hsub : d.primeFactors ⊆ P) :
    eulerMoment P d = (∏ p ∈ d.primeFactors, totientFactor p) *
      ∏ p ∈ P \ d.primeFactors, (1+(totientFactor p-1)/p) := by
  unfold eulerMoment
  conv_lhs => rw [← prod_sdiff hsub (f := fun p => if p ∣ d then totientFactor p
    else 1+(totientFactor p-1)/p), mul_comm]
  congr 1
  · exact prod_congr rfl fun p hp => ite_eq_left (Nat.dvd_of_mem_primeFactors hp)
  · refine prod_congr rfl fun p hp => ite_eq_right ?_
    exact fun h => (mem_sdiff.mp hp).2 ((hP p (mem_sdiff.mp hp).1).mem_primeFactors h hd.ne')

private theorem squarefree_rpow {d : ℕ} (hd : Squarefree d) (a : ℝ) :
    (d : ℝ)^a = ∏ p ∈ d.primeFactors, (p : ℝ)^a := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.cast_prod]
  exact (Real.finsetProd_rpow d.primeFactors (fun p => (p : ℝ))
    (fun _ _ => Nat.cast_nonneg _) a).symm

private theorem eulerFactor_eq (harmonic : Bool) {p : ℕ} (hp : p.Prime) :
    eulerFactor harmonic p =
      1+(totientFactor p-1)/p +
        (totientFactor p*(p : ℝ)^(if harmonic then -(5/2 : ℝ) else -(3/2 : ℝ)) +
         totientFactor p*(p : ℝ)^(if harmonic then -2 else -(3/2 : ℝ))) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsq := Real.sqrt_eq_rpow (p : ℝ)
  have hroot (k : ℕ) : 1/((p : ℝ)^k*Real.sqrt p) = (p : ℝ)^(-((k : ℝ)+1/2)) := by
    rw [hsq, ← Real.rpow_natCast, ← Real.rpow_add hp', Real.rpow_neg hp'.le, one_div]
  have h₁ : 1/((p : ℝ)*Real.sqrt p) = (p : ℝ)^(-(3/2 : ℝ)) := by
    simpa only [pow_one, show -(↑(1 : ℕ)+1/2 : ℝ) = -(3/2) by norm_num] using hroot 1
  have h₂ : 1/((p : ℝ)^2*Real.sqrt p) = (p : ℝ)^(-(5/2 : ℝ)) := by
    simpa only [show -(↑(2 : ℕ)+1/2 : ℝ) = -(5/2) by norm_num] using hroot 2
  have h₃ : 1/(p : ℝ)^2 = (p : ℝ)^(-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(↑(2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hp'.le, Real.rpow_natCast, one_div]
  cases harmonic
  · simp only [eulerFactor, totientFactor, Bool.false_eq_true, ite_false]
    rw [← mul_one_div 2 ((p : ℝ)*Real.sqrt p), h₁]
    ring
  · simp only [eulerFactor, totientFactor, ite_true, h₂, h₃]
    ring

private theorem eulerMoment_mul_rpow_eq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {g e : ℕ} (hsq : Squarefree (g*e)) (hsub : (g*e).primeFactors ⊆ P) (a b : ℝ) :
    eulerMoment P (g*e)*(g : ℝ)^a*(e : ℝ)^b =
      (∏ p ∈ g.primeFactors, totientFactor p*(p : ℝ)^a) *
        ((∏ p ∈ e.primeFactors, totientFactor p*(p : ℝ)^b) *
          ∏ p ∈ (P \ g.primeFactors) \ e.primeFactors, (1+(totientFactor p-1)/p)) := by
  have hg := Squarefree.of_mul_left hsq
  have he := Squarefree.of_mul_right hsq
  have hc := (Nat.coprime_of_squarefree_mul hsq).disjoint_primeFactors
  have hcomp : P \ (g.primeFactors ∪ e.primeFactors) = (P \ g.primeFactors) \ e.primeFactors := by
    rw [Finset.sdiff_union_distrib, Finset.sdiff_sdiff_left']
  rw [EulerMoment_eq_split P (Nat.pos_of_ne_zero hsq.ne_zero) hP hsub,
    Nat.primeFactors_mul hg.ne_zero he.ne_zero, prod_union hc, hcomp,
    squarefree_rpow hg a, squarefree_rpow he b]
  simp only [prod_mul_distrib]
  ring

/-- Summation over the squarefree, coprime g,e pairs in any finite support of
a fixed prime set. This is the Euler factor in the dyadic box price. -/
theorem ge_euler_sum_le (harmonic : Bool) (P S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    let a : ℝ := if harmonic then -(5/2 : ℝ) else -(3/2 : ℝ)
    let b : ℝ := if harmonic then -2 else -(3/2 : ℝ)
    ∑ g ∈ S, ∑ e ∈ S with Squarefree (g*e) ∧ (g*e).primeFactors ⊆ P,
      eulerMoment P (g*e)*(g : ℝ)^a*(e : ℝ)^b ≤ if harmonic then 12 else 33 := by
  classical
  dsimp only
  let a : ℝ := if harmonic then -(5/2 : ℝ) else -(3/2 : ℝ)
  let b : ℝ := if harmonic then -2 else -(3/2 : ℝ)
  let E (g : ℕ) := S.filter (fun e => Squarefree (g*e) ∧ (g*e).primeFactors ⊆ P)
  let G := S.filter (fun g => Squarefree g ∧ g.primeFactors ⊆ P)
  let A (p : ℕ) := totientFactor p*(p : ℝ)^a
  let B (p : ℕ) := totientFactor p*(p : ℝ)^b
  let C (p : ℕ) := 1+(totientFactor p-1)/p
  let row (g : ℕ) : ℝ := ∑ e ∈ E g, eulerMoment P (g*e)*(g : ℝ)^a*(e : ℝ)^b
  have hA (p : ℕ) : 0 ≤ A p := by dsimp [A, totientFactor]; positivity
  have hB (p : ℕ) : 0 ≤ B p := by dsimp [B, totientFactor]; positivity
  have hC (p : ℕ) (hp : p ∈ P) : 0 ≤ C p := by
    dsimp [C]
    positivity [sub_nonneg.mpr (totientFactor_one_le (hP p hp))]
  have hg (g : ℕ) (hg : g ∈ G) : Squarefree g ∧ g.primeFactors ⊆ P := (mem_filter.mp hg).2
  have he (g e : ℕ) (he : e ∈ E g) : Squarefree (g*e) ∧ (g*e).primeFactors ⊆ P :=
    (mem_filter.mp he).2
  have hfilter : ∑ g ∈ S, row g = ∑ g ∈ G, row g := by
    symm
    dsimp only [G]
    rw [sum_filter]
    refine sum_congr rfl fun g _ => ?_
    split_ifs with hgood
    · rfl
    · have hn : E g = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨e, hm⟩
        obtain ⟨hsq, hsub⟩ := he g e hm
        exact hgood ⟨Squarefree.of_mul_left hsq,
          fun p hp => hsub (Nat.primeFactors_mono (dvd_mul_right g e) hsq.ne_zero hp)⟩
      simp only [row, hn, sum_empty]
  have hrow (g : ℕ) :
      row g ≤
        (∏ p ∈ g.primeFactors, A p) * ∏ p ∈ P \ g.primeFactors, (B p+C p) := by
    let T := P \ g.primeFactors
    have hEm (e : ℕ) (hem : e ∈ E g) : Squarefree e ∧ e.primeFactors ⊆ T := by
      obtain ⟨hsq,hsub⟩ := he g e hem
      exact ⟨Squarefree.of_mul_right hsq, fun p hp => mem_sdiff.mpr
        ⟨hsub (Nat.primeFactors_mono (dvd_mul_left e g) hsq.ne_zero hp),
          fun h => (disjoint_left.mp (Nat.coprime_of_squarefree_mul hsq).disjoint_primeFactors) h hp⟩⟩
    dsimp only [row]
    calc
      _ = (∏ p ∈ g.primeFactors, A p) *
          ∑ e ∈ E g, (∏ p ∈ e.primeFactors, B p) * ∏ p ∈ T \ e.primeFactors, C p := by
        rw [mul_sum]
        refine sum_congr rfl fun e hem => ?_
        exact eulerMoment_mul_rpow_eq P hP (he g e hem).1 (he g e hem).2 a b
      _ ≤ (∏ p ∈ g.primeFactors, A p) *
          ∑ U ∈ T.powerset, (∏ p ∈ U, B p) * ∏ p ∈ T \ U, C p := by
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p _ => hA p)
        refine squarefree_weight_sum_le (E g) T
          (fun U => (∏ p ∈ U, B p) * ∏ p ∈ T \ U, C p) hEm (fun U _ => ?_)
        refine mul_nonneg (prod_nonneg fun p _ => hB p) (prod_nonneg fun p hp => ?_)
        have hpT : p ∈ P \ g.primeFactors := (mem_sdiff.mp hp).1
        exact hC p (mem_sdiff.mp hpT).1
      _ = _ := by rw [prod_add B C T]
  have hfactor (p : ℕ) (hp : p ∈ P) : A p+(B p+C p) = eulerFactor harmonic p := by
    calc
      _ = C p+(A p+B p) := by ring
      _ = _ := (eulerFactor_eq harmonic (hP p hp)).symm
  change (∑ g ∈ S, row g) ≤ _
  calc
    _ = ∑ g ∈ G, row g := hfilter
    _ ≤ ∑ g ∈ G, (∏ p ∈ g.primeFactors, A p) * ∏ p ∈ P \ g.primeFactors, (B p + C p) :=
      sum_le_sum fun g _ => hrow g
    _ ≤ ∑ T ∈ P.powerset, (∏ p ∈ T, A p) * ∏ p ∈ P \ T, (B p + C p) :=
      squarefree_weight_sum_le G P (fun T => (∏ p ∈ T, A p) * ∏ p ∈ P \ T, (B p + C p))
        hg (fun T _ => mul_nonneg (prod_nonneg fun p _ => hA p)
          (prod_nonneg fun p hp => add_nonneg (hB p) (hC p (mem_sdiff.mp hp).1)))
    _ = ∏ p ∈ P, eulerFactor harmonic p := by
      rw [← prod_add A (fun p => B p+C p) P]
      exact prod_congr rfl hfactor
    _ ≤ _ := euler_product_le harmonic P hP

end
end Legendre.P2.Fourier
