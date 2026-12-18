-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Vaaler/Envelope.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Vaaler.ZeroCount
import Legendre.P2.Vaaler.Fejer

/-! # Fourier degree of the lower-envelope derivative and period reduction
We use the lower envelope in R1, *audit_lemma_b*. Reflection gives the upper
envelope. The affine comparison on the closed unit interval includes both
one-sided endpoint values; taking the fractional part selects the required one.
-/
noncomputable section
open Complex
namespace Legendre.P2.Vaaler

def lowerError (K : ℕ) (t : ℝ) : ℝ :=
  t - 1/2 - (poly K t).re + (fejer K t).re / (2 * ((K:ℝ)+1))

theorem lowerError_continuous (K : ℕ) : Continuous (lowerError K) := by
  unfold lowerError poly fejer character
  fun_prop

private theorem band_deriv (K : ℕ) (a b : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (band K a b) (band K
      (fun j => a j * (2 * (Real.pi:ℂ) * I * (((j+1:ℕ):ℝ):ℂ)))
      (fun j => b j * (2 * (Real.pi:ℂ) * I * ((-((j+1:ℕ):ℝ)):ℂ))) t) t := by
  unfold band
  apply HasDerivAt.fun_sum
  intro j _
  convert ((character_mode_deriv ((j+1:ℕ):ℝ) t).const_mul (a j)).add
    ((character_mode_deriv (-((j+1:ℕ):ℝ)) t).const_mul (b j)) using 1; push_cast; ring

theorem lowerError_critical (K : ℕ) : CriticalBound K (lowerError K) := by
  let den : ℂ := 2 * ((K:ℂ)+1)
  let w (j : ℕ) : ℂ := (↑(1 - ((j+1:ℕ):ℝ) / ((K:ℝ)+1)) : ℂ) / den
  let a (j : ℕ) := w j - coeff K (↑(j+1:ℕ))
  let b (j : ℕ) := w j - coeff K (-(↑(j+1:ℕ)))
  have hex (t : ℝ) : (lowerError K t : ℂ) =
      ((t:ℂ) - 1/2 + 1/den) + band K a b t := by
    simp only [lowerError, ofReal_add, ofReal_sub, ofReal_div, ofReal_one,
      ofReal_ofNat, ofReal_mul, ofReal_natCast, poly_real, fejer_real]
    change (t:ℂ) - 1/2 - poly K t + fejer K t / den = _
    unfold poly fejer band
    rw [add_div, Finset.sum_div]
    have rearrange (u v : ℂ) : (t:ℂ) - 1/2 - u + (1/den + v) =
        ((t:ℂ) - 1/2 + 1/den) + (v-u) := by abel
    rw [rearrange]
    congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a,b,w]
    ring
  apply critical_of_band
    (fun j => a j * (2 * (Real.pi:ℂ) * I * (((j+1:ℕ):ℝ):ℂ)))
    (fun j => b j * (2 * (Real.pi:ℂ) * I * ((-((j+1:ℕ):ℝ)):ℂ)))
  intro t
  have hbase := ((hasDerivAt_id t).ofReal_comp.sub_const (1/2:ℂ)).add_const (1/den)
  have hd := hbase.add (band_deriv K a b t)
  have hd' : HasDerivAt (fun x => (lowerError K x : ℂ))
      (1 + band K (fun j => a j * (2 * (Real.pi:ℂ) * I * (((j+1:ℕ):ℝ):ℂ)))
        (fun j => b j * (2 * (Real.pi:ℂ) * I * ((-((j+1:ℕ):ℝ)):ℂ))) t) t := by
    simpa only [hex, id_eq, Pi.add_def, ofReal_one] using hd
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd'
  have hr' : DifferentiableAt ℝ (lowerError K) t := by
    simpa [Function.comp_def] using hr.differentiableAt
  exact hr'.hasDerivAt.ofReal_comp.unique hd'

theorem pointwise_of_lower (K : ℕ)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ lowerError K x) (t : ℝ) :
    ‖(saw t : ℂ) - poly K t‖ ≤ (fejer K t).re / (2 * ((K:ℝ)+1)) := by
  let x := Int.fract t
  have hx : x ∈ Set.Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hp : poly K t = poly K x := by
    simpa [x] using poly_add_int K x ⌊t⌋
  have hf : fejer K t = fejer K x := by
    simpa [x] using fejer_add_int K x ⌊t⌋
  have hl := h x hx
  have hu := h (1-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hp' : poly K (1-x) = -poly K x := by
    simpa [sub_eq_neg_add, poly_neg] using poly_add_int K (-x) 1
  have hf' : fejer K (1-x) = fejer K x := by
    simpa [sub_eq_neg_add, fejer_neg] using fejer_add_int K (-x) 1
  unfold lowerError at hl hu
  rw [hp',hf',Complex.neg_re] at hu
  rw [hp, hf, ← poly_real K x, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  change |x - 1/2 - (poly K x).re| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Legendre.P2.Vaaler
