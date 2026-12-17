import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Complete-period transfer for sums of periodic functions

A finite Dirichlet kernel majorizes the initial segment. Against each
periodic summand its squared norm has the exact mean: translation by the
summand's period annihilates all off-diagonal frequencies. Positivity is
only required after summing, as in a quadratic large-sieve estimate.
-/

open Finset
open scoped ComplexConjugate Real

namespace Legendre.Spectral

noncomputable section

/-- Translating a sum through a complete period does not change it. -/
theorem sum_translate {R : Type*} [AddCommGroup R] {f : ℕ → R} {L : ℕ}
    (h : Function.Periodic f L) (p : ℕ) :
    ∑ n ∈ range L, f (n+p) = ∑ n ∈ range L, f n := by
  have he := (sum_range_add f p L).symm.trans
    ((congrArg (fun m => ∑ n ∈ range m, f n) (Nat.add_comm p L)).trans
      (sum_range_add f L p))
  simp_rw [Nat.add_comm p _, Nat.add_comm L _, h _] at he
  rw [add_comm] at he
  exact add_right_cancel he

/-- Any multiple of a period is again a period. -/
theorem multiple_period {R : Type*} {f : ℕ → R} {d L : ℕ}
    (hdiv : d ∣ L) (hf : Function.Periodic f d) : Function.Periodic f L := by
  obtain ⟨k, rfl⟩ := hdiv
  rw [Nat.mul_comm]
  simpa using hf.nat_mul k

/-- A nonzero frequency below the reciprocal period annihilates each summand. -/
private lemma orthogonal {L p B r s : ℕ} (hL : 0 < L)
    (hp : 0 < p) (hdiv : p ∣ L) (hsep : B*p ≤ L)
    (hr : r < B) (hs : s < B) (hrs : r ≠ s)
    {z : ℂ} (hz : IsPrimitiveRoot z L) {f : ℕ → ℝ} (hf : Function.Periodic f p) :
    (∑ n ∈ range L, (f n : ℂ) * z^(r*n) * conj (z^(s*n))) = 0 := by
  let g (n : ℕ) := (f n : ℂ) * z^(r*n) * conj (z^(s*n))
  have hfp := multiple_period hdiv hf
  have hg : Function.Periodic g L := by
    intro n
    dsimp [g]
    rw [hfp n,Nat.mul_add,Nat.mul_add s,pow_add,pow_add _ (s*n),
      Nat.mul_comm r L,Nat.mul_comm s L,pow_mul z L,pow_mul z L,hz.pow_eq_one]
    simp
  have key : (z^(r*p) - z^(s*p)) * (∑ n ∈ range L, g n) = 0 := by
    rw [sub_mul, sub_eq_zero]
    conv_rhs => rw [← sum_translate hg p]
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun n _ => ?_
    have hunit : z^(s*p) * conj (z^(s*p)) = 1 := by
      rw [Complex.mul_conj',norm_pow,hz.norm'_eq_one hL.ne',one_pow]
      simp
    dsimp [g]
    rw [hf n,Nat.mul_add,Nat.mul_add s,pow_add,pow_add _ (s*n),map_mul]
    linear_combination -(z^(r*p) * (f n : ℂ) * z^(r*n) * conj (z^(s*n))) * hunit
  refine (mul_eq_zero.mp key).resolve_left ?_
  intro he
  have hi := hz.pow_inj ((Nat.mul_lt_mul_of_pos_right hr hp).trans_le hsep)
    ((Nat.mul_lt_mul_of_pos_right hs hp).trans_le hsep) (sub_eq_zero.mp he)
  exact hrs (Nat.eq_of_mul_eq_mul_right hp hi)

private def kernel (z : ℂ) (B n : ℕ) : ℝ := ‖∑ r ∈ range B, z^(r*n)‖^2

private lemma exact_average {L p B : ℕ} (hL : 0 < L)
    (hp : 0 < p) (hdiv : p ∣ L) (hsep : B*p ≤ L)
    {z : ℂ} (hz : IsPrimitiveRoot z L) {f : ℕ → ℝ} (hf : Function.Periodic f p) :
    (∑ n ∈ range L, f n * kernel z B n) = B * ∑ n ∈ range L, f n := by
  apply Complex.ofReal_injective
  push_cast
  let T (n r s : ℕ) := (f n : ℂ) * z^(r*n) * conj (z^(s*n))
  calc
    _ = ∑ n ∈ range L, ∑ r ∈ range B, ∑ s ∈ range B, T n r s := by
      refine sum_congr rfl fun n _ => ?_
      unfold kernel T
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, ← mul_assoc, mul_sum _ _ (f n : ℂ), sum_mul]
      simp_rw [mul_sum]
    _ = ∑ r ∈ range B, ∑ s ∈ range B, ∑ n ∈ range L, T n r s := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ _r ∈ range B, ∑ n ∈ range L, (f n : ℂ) := by
      refine sum_congr rfl fun r hr => ?_
      rw [sum_eq_single_of_mem r hr]
      · refine sum_congr rfl fun n _ => ?_
        unfold T
        rw [mul_assoc,Complex.mul_conj',norm_pow,hz.norm'_eq_one hL.ne']
        simp
      · exact fun s hs hne => orthogonal hL hp hdiv hsep
          (mem_range.mp hr) (mem_range.mp hs) hne.symm hz hf
    _ = _ := by simp

private lemma kernel_lower {L B N n : ℕ} (hL : 0 < L)
    (hsize : 6*B*N ≤ L) (hn : n < N) :
    (B : ℝ)^2 ≤ 4 * kernel (Complex.exp (2*π*Complex.I/L)) B n := by
  let z := Complex.exp (2*π*Complex.I/L)
  have hc : (B : ℝ) / 2 ≤ ‖∑ r ∈ range B, z^(r*n)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    calc
      _ = ∑ _r ∈ range B, (1/2:ℝ) := by simp; ring
      _ ≤ _ := by
        refine sum_le_sum fun r hr => ?_
        have hθ : 2*π*(r*n:ℕ)/L ≤ π/3 := by
          have h : 6*(r*n:ℕ) ≤ L := by
            rw [← Nat.mul_assoc]
            exact (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (mem_range.mp hr).le) hn.le).trans hsize
          have hr' : 6*((r*n:ℕ) : ℝ) ≤ L := by exact_mod_cast h
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [mul_le_mul_of_nonneg_left hr' Real.pi_pos.le]
        have he : z^(r*n) = Complex.exp (↑(2*π*(r*n:ℕ)/L : ℝ) * Complex.I) := by
          unfold z
          rw [← Complex.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [he,Complex.exp_ofReal_mul_I_re,← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hθ
  change _ ≤ 4*‖∑ r ∈ range B, z^(r*n)‖^2
  nlinarith [sq_le_sq₀ (by positivity : 0 ≤ (B:ℝ)/2) (norm_nonneg _) |>.mpr hc]

/-- For a nonnegative function admitting a decomposition into periodic
functions, the sum on a short initial range is at most `4L/B` times
the average over a complete period. In this large-sieve inequality,
the summands need not be nonnegative and may have different periods. -/
theorem period_transfer {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ)
    {N B L : ℕ} (hB : 0 < B) (hL : 0 < L) (hsize : 6*B*N ≤ L)
    (hp : ∀ i ∈ S, ∃ p : ℕ, 0 < p ∧ p ∣ L ∧ B*p ≤ L ∧ Function.Periodic (f i) p)
    (hpos : ∀ n : ℕ, 0 ≤ ∑ i ∈ S, f i n) :
    (B : ℝ) * (∑ n ∈ range N, ∑ i ∈ S, f i n) ≤ 4 * (∑ n ∈ range L, ∑ i ∈ S, f i n) := by
  let z := Complex.exp (2*π*Complex.I/L)
  have hz : IsPrimitiveRoot z L := Complex.isPrimitiveRoot_exp L hL.ne'
  have hn : N ≤ L := (Nat.le_mul_of_pos_left N (by positivity : 0 < 6*B)).trans hsize
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < B)
  calc
    _ = ∑ n ∈ range N, (∑ i ∈ S, f i n) * B^2 := by
      rw [← sum_mul]
      ring
    _ ≤ 4 * (∑ n ∈ range N, (∑ i ∈ S, f i n) * kernel z B n) := by
      rw [mul_sum]
      refine sum_le_sum fun n hn' => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (kernel_lower hL hsize (mem_range.mp hn')) (hpos n)
    _ ≤ 4 * (∑ n ∈ range L, (∑ i ∈ S, f i n) * kernel z B n) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg (range_mono hn) fun n _ _ =>
        mul_nonneg (hpos n) (sq_nonneg _)
    _ = _ := by
      simp_rw [sum_mul]
      rw [sum_comm, mul_left_comm, sum_comm (s := range L) (t := S), mul_sum _ _ (B:ℝ)]
      apply congrArg ((4 : ℝ) * ·)
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨p,hp',hd,hs,hf⟩ := hp i hi
      exact exact_average hL hp' hd hs hz hf

end

end Legendre.Spectral
