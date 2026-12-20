import Legendre.P2.Fourier.GeProduct
import Legendre.P2.Fourier.OddGrid

/-! Sum the Selberg shell and Euler factors in each of the four monomials. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

theorem shellGram_nonneg (j : ℕ) : 0 ≤ shellGram j := by
  rcases j with _ | _ | _ | j
  · norm_num [shellGram]
  · norm_num [shellGram]
  · norm_num [shellGram]
  · have h₁ : j+3 ≠ 1 := by omega
    have h₂ : j+3 ≠ 2 := by omega
    simp only [shellGram, Nat.succ_ne_zero, ite_false, sub_zero]
    simp only [h₁, h₂, ite_false, sub_zero]
    positivity

private theorem geom_gram_le (S : Finset ℕ) {p : ℝ} (hp : 0 < p) :
    ∑ j ∈ S, shellGram j*((2 : ℝ)^(-p))^j ≤ dyadicSum true p := by
  have h : HasSum (fun j : ℕ => shellGram j*((2 : ℝ)^(-p))^j) (dyadicSum true p) := by
    simpa only [shellRatio, ite_true] using hasSum_dyadic true hp
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum S fun j _ => mul_nonneg (shellGram_nonneg j) (by positivity)

theorem eulerMoment_nonneg (P : Finset ℕ) (d : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    0 ≤ eulerMoment P d := by
  unfold eulerMoment
  apply prod_nonneg
  intro p hp
  have h := totientFactor_one_le (hP p hp)
  split
  · exact zero_le_one.trans h
  · positivity [sub_nonneg.mpr h]

/-- The four physical box powers summed over the g,e decomposition. The
shell index sets can depend on `g,e` and can omit empty boxes. -/
theorem ge_grid_sum_le (k : PriceTerm) (l L v H G J : ℝ)
    (P S : Finset ℕ) (U V : ℕ → ℕ → Finset ℕ)
    (hl : 0 < l) (hL : l ≤ L) (hG : 0 < G) (hP : ∀ p ∈ P, p.Prime)
    (hdec : FourierDecay .ge l v H) :
    let a := (axes .ge v H).1
    let b := (axes .ge v H).2
    (L^(1+k.polynomialPower)/(G*(tau : ℝ)*L)^2) *
      (∑ g ∈ S, ∑ e ∈ S with Squarefree (g*e) ∧ (g*e).primeFactors ⊆ P,
        eulerMoment P (g*e) *
          ∑ u ∈ U g e, ∑ d ∈ V g e, shellGram u*shellGram d *
            k.monomial L (dyadicTop (Real.exp (a*L-J)/(↑(g*e : ℕ) : ℝ)) u)
              (dyadicTop (Real.exp (b*L-J)/(↑(g*e : ℕ) : ℝ)) d) (g*e^2)) ≤
      l^k.polynomialPower*k.scale .ge l 0 v H G J := by
  classical
  dsimp only
  let i : ℝ := k.powers.1
  let j : ℝ := k.powers.2.1
  let z : ℝ := k.powers.2.2
  let f := max 0 z
  let a := (axes .ge v H).1
  let b := (axes .ge v H).2
  let E := baseExponent .ge v H i j z
  let p := 1+k.polynomialPower
  let gg := dyadicSum true (i+f)
  let eg := dyadicSum true (j+f)
  let C := gg*eg*Real.exp (-(i+j+2*f)*J)
  let B (g e : ℕ) := eulerMoment P (g*e)*(g : ℝ)^(-(i+j+f+z))*(e : ℝ)^(-(i+j+2*z))
  have hL' := hl.trans_le hL
  have hτ : (0 : ℝ) < (tau : ℝ) := by norm_num [tau]
  have hG' : 0 < G*(tau : ℝ) := mul_pos hG hτ
  have hi : 0 < i+f := by have hf : 0 ≤ f := le_max_left _ _; cases k <;> norm_num [i,PriceTerm.powers] <;> linarith
  have hj : 0 < j+f := by have hf : 0 ≤ f := le_max_left _ _; cases k <;> norm_num [j,PriceTerm.powers] <;> linarith
  have hgg : 0 ≤ gg := by simpa [gg] using geom_gram_le ∅ hi
  have heg : 0 ≤ eg := by simpa [eg] using geom_gram_le ∅ hj
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hgg heg) (Real.exp_nonneg _)
  have hp : 0 ≤ p := by dsimp [p,PriceTerm.polynomialPower]; split <;> norm_num
  have hE : E*l ≤ -p := by
    have h := hdec.2 _ (PriceTerm.powers_mem k)
    cases k <;> norm_num [E,p,i,j,z,PriceTerm.powers,PriceTerm.polynomialPower] at h ⊢ <;> exact h
  have hEeq : E = i*a+j*b+z-1/2+f*(a+b-1/2) := by
    have hab : a+b = H := by
      simp [a,b,axes]
      ring
    calc
      E = i*a+j*b+z-1/2+f*(H-1/2) := by simp [E,baseExponent,a,b,axes,f]
      _ = _ := by rw [hab]
  have hmono (g e u d : ℕ) (hge : Squarefree (g*e)) :
      k.monomial L (dyadicTop (Real.exp (a*L-J)/(↑(g*e : ℕ) : ℝ)) u)
        (dyadicTop (Real.exp (b*L-J)/(↑(g*e : ℕ) : ℝ)) d) (g*e^2) =
      (g : ℝ)^(-(i+j+f+z))*(e : ℝ)^(-(i+j+2*z))*Real.exp (E*L-(i+j+2*f)*J) *
        ((2 : ℝ)^(-(i+f)))^u*((2 : ℝ)^(-(j+f)))^d := by
    have hg : (0 : ℝ) < g := by exact_mod_cast Nat.pos_of_ne_zero (Squarefree.of_mul_left hge).ne_zero
    have he : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero (Squarefree.of_mul_right hge).ne_zero
    simpa [PriceTerm.monomial,i,j,z,f,hEeq,Nat.cast_mul] using
      ge_boxMonomial_eq L a b J g e i j z u d hg he
  have hterm (g e : ℕ) (hge : Squarefree (g*e)) :
      eulerMoment P (g*e) *
        (∑ u ∈ U g e, ∑ d ∈ V g e, shellGram u*shellGram d *
          k.monomial L (dyadicTop (Real.exp (a*L-J)/(↑(g*e : ℕ) : ℝ)) u)
            (dyadicTop (Real.exp (b*L-J)/(↑(g*e : ℕ) : ℝ)) d) (g*e^2)) ≤
      Real.exp (E*L)*C*B g e := by
    simp_rw [hmono g e _ _ hge]
    let D := (g : ℝ)^(-(i+j+f+z))*(e : ℝ)^(-(i+j+2*z))*Real.exp (E*L-(i+j+2*f)*J)
    have heq :
        (∑ u ∈ U g e, ∑ d ∈ V g e, shellGram u*shellGram d *
          ((g : ℝ)^(-(i+j+f+z))*(e : ℝ)^(-(i+j+2*z))*Real.exp (E*L-(i+j+2*f)*J) *
            ((2 : ℝ)^(-(i+f)))^u*((2 : ℝ)^(-(j+f)))^d)) =
        ((g : ℝ)^(-(i+j+f+z))*(e : ℝ)^(-(i+j+2*z))*Real.exp (E*L-(i+j+2*f)*J)) *
          (∑ u ∈ U g e, shellGram u*((2 : ℝ)^(-(i+f)))^u) *
          (∑ d ∈ V g e, shellGram d*((2 : ℝ)^(-(j+f)))^d) := by
      calc
        _ = ∑ u ∈ U g e, (D*(shellGram u*((2 : ℝ)^(-(i+f)))^u)) *
            ∑ d ∈ V g e, shellGram d*((2 : ℝ)^(-(j+f)))^d := by
          refine sum_congr rfl fun u _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun d _ => by dsimp only [D]; ring
        _ = _ := by rw [← sum_mul, ← mul_sum]
    rw [heq]
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hu := geom_gram_le (U g e) hi
    have hd := geom_gram_le (V g e) hj
    have hnn : 0 ≤ ∑ d ∈ V g e, shellGram d*((2 : ℝ)^(-(j+f)))^d :=
      sum_nonneg fun d _ => mul_nonneg (shellGram_nonneg d) (by positivity)
    calc
      _ ≤ eulerMoment P (g*e)*(D*gg*eg) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hu hD) hd hnn (mul_nonneg hD hgg))
          (eulerMoment_nonneg P _ hP)
      _ = _ := by
        dsimp [D,C,B]
        rw [show E*L-(i+j+2*f)*J = E*L+(-(i+j+2*f))*J by ring, Real.exp_add]
        ring
  have hsum :
      (∑ g ∈ S, ∑ e ∈ S with Squarefree (g*e) ∧ (g*e).primeFactors ⊆ P,
        eulerMoment P (g*e) *
          ∑ u ∈ U g e, ∑ d ∈ V g e, shellGram u*shellGram d *
            k.monomial L (dyadicTop (Real.exp (a*L-J)/(↑(g*e : ℕ) : ℝ)) u)
              (dyadicTop (Real.exp (b*L-J)/(↑(g*e : ℕ) : ℝ)) d) (g*e^2)) ≤
      Real.exp (E*L)*C*(if z < 0 then 12 else 33) := by
    apply le_trans (sum_le_sum fun g _ => sum_le_sum fun e he => hterm g e (mem_filter.mp he).2.1)
    simp only [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_nonneg _) hC)
    cases k
    case harmonic =>
      have h := ge_euler_sum_le true P S hP
      norm_num [B,i,j,z,f,PriceTerm.powers] at h ⊢
      exact h
    all_goals
      have h := ge_euler_sum_le false P S hP
      norm_num [B,i,j,z,f,PriceTerm.powers] at h ⊢
      exact h
  refine (mul_le_mul_of_nonneg_left hsum
    (div_nonneg (Real.rpow_nonneg hL'.le _) (sq_nonneg _))).trans ?_
  have hray := gram_shell_ray_le hl hL hp hE hG'
  have hfactor : 0 ≤ (if z < 0 then (12 : ℝ) else 33) := by split <;> norm_num
  have hscale : k.scale .ge l 0 v H G J =
      (gg*eg)*((if z < 0 then 12 else 33)*Real.exp (-(i+j+2*f)*J)/(G*(tau : ℝ)*l)^2) *
        l*Real.exp (E*l) := by
    simp [PriceTerm.scale, fourierScale, gg, eg, i, j, f, z, E]
  have hlpow : l^p = l*l^k.polynomialPower := by
    dsimp only [p]
    rw [Real.rpow_add hl, Real.rpow_one]
  calc
    _ = C*(if z < 0 then 12 else 33) * ((L^p*Real.exp (E*L))/(G*(tau : ℝ)*L)^2) := by ring
    _ ≤ C*(if z < 0 then 12 else 33) * ((l^p*Real.exp (E*l))/(G*(tau : ℝ)*l)^2) :=
      mul_le_mul_of_nonneg_left hray (mul_nonneg hC hfactor)
    _ = _ := by
      rw [hscale, hlpow]
      dsimp only [C]
      ring

end
end Legendre.P2.Fourier
