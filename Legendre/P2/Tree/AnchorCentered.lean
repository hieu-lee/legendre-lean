-- Product-correction arguments adapted from legendre-almost-primes (Apache-2.0),
-- lean/LegendreP2/Primes/{ProductCore,Product}.lean at commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- License and contributors: third_party/legendre-almost-primes/.
import Legendre.P2.Tree.AnchorGrid
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Centering the strict odd-prime product

Use the center `γ - ∑ primeCorrection` for the reciprocal sum, with
`primeCorrection p = -log (1 - 1/p) - 1/p` at each prime. Splitting the
convergent correction at `⌈z⌉₊` gives the strict product identity. Removing
the factor at 2 accounts for the division by 2 in the normalization.
The logarithm series bounds each correction by the telescoping term
`1 / (2(p - 1)) - 1 / (2p)`.

The reciprocal tiers use this same center: `AnchorMertensLimit` identifies
it with the limit of the reciprocal prime sum, `AnchorMertensSeed` encloses
it numerically, and the packed receipts (`AnchorPackedFinite`) bound the
strict error below the analytic cutoff `2^25 + 1`.
-/

namespace Legendre.P2.Tree
open Finset Real

/-- Higher prime powers in the logarithm of an Euler factor. -/
noncomputable def primeCorrection (n : ℕ) : ℝ :=
  if n.Prime then -(log (1 - (n : ℝ)⁻¹) + (n : ℝ)⁻¹) else 0

/-- The center of the reciprocal prime sum in the product identity. -/
noncomputable def mertensCenter : ℝ := eulerMascheroniConstant - ∑' n : ℕ, primeCorrection n

/-- The strict prime reciprocal error measured from the product center. -/
noncomputable def centeredReciprocal (z : ℝ) : ℝ :=
  (∑ p ∈ Greaves.primesBelow z, (p : ℝ)⁻¹) - log (log z) - mertensCenter

/-- The omitted correction starts at the cutoff itself when it is a prime. -/
noncomputable def correctionTail (z : ℝ) : ℝ :=
  ∑' i : ℕ, primeCorrection (i + ⌈z⌉₊)

private theorem correction_bounds_real {p : ℝ} (hp : 1 < p) :
    0 ≤ -(Real.log (1 - p⁻¹) + p⁻¹) ∧
    -(Real.log (1 - p⁻¹) + p⁻¹) ≤ 1 / (2 * (p - 1)) - 1 / (2 * p) := by
  have hp0 : 0 < p := by linarith
  have hi : p⁻¹ < 1 := (inv_lt_one₀ hp0).2 hp
  have hy : 0 < 2 * p - 1 := by linarith
  have hy1 : (2 * p - 1)⁻¹ < 1 := (inv_lt_one₀ hy).2 (by linarith)
  constructor
  · linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hi)]
  · have h := Real.log_div_le_sum_range_add (inv_nonneg.mpr hy.le) hy1 0
    simp only [sum_range_zero, Nat.mul_zero, zero_add, pow_one] at h
    have he : (1 + (2 * p - 1)⁻¹) / (1 - (2 * p - 1)⁻¹) = (1 - p⁻¹)⁻¹ := by
      field_simp (disch := first | positivity | linarith)
      ring
    rw [he, Real.log_inv] at h
    have hrs : (2 * p - 1)⁻¹ / (1 - (2 * p - 1)⁻¹ ^ 2) =
        (1 / (2 * (p - 1)) + 1 / (2 * p)) / 2 := by
      have hquad : 0 < p * (p - 1) := mul_pos hp0 (sub_pos.mpr hp)
      field_simp (disch := first | positivity | nlinarith)
      ring
    rw [hrs] at h
    have heq : 1 / (2 * p) = p⁻¹ / 2 := by ring
    rw [heq] at h ⊢
    linarith

private theorem primeCorrection_nonneg (n : ℕ) : 0 ≤ primeCorrection n := by
  unfold primeCorrection
  split_ifs with h
  · exact (correction_bounds_real (by exact_mod_cast h.one_lt)).1
  · exact le_rfl

private theorem primeCorrection_le {n : ℕ} (hn : 2 ≤ n) :
    primeCorrection n ≤ 1 / (2 * ((n : ℝ) - 1)) - 1 / (2 * (n : ℝ)) := by
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  unfold primeCorrection
  split_ifs
  · exact (correction_bounds_real h).2
  · apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le <;> linarith

private theorem sum_correction_tail_bound {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    ∑ i ∈ range k, primeCorrection (i + N) ≤
      1 / (2 * ((N : ℝ) - 1)) - 1 / (2 * ((k : ℝ) + N - 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have h := primeCorrection_le (n := k + N) (by omega)
    push_cast at h ⊢
    rw [show (k : ℝ) + 1 + N - 1 = k + N by ring]
    linarith

private theorem tsum_correction_tail_bound {N : ℕ} (hN : 2 ≤ N) :
    ∑' i : ℕ, primeCorrection (i + N) ≤ 1 / (2 * ((N : ℝ) - 1)) := by
  apply Real.tsum_le_of_sum_range_le (fun i => primeCorrection_nonneg _)
  intro k
  apply (sum_correction_tail_bound hN k).trans
  have h : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  apply sub_le_self
  have : 0 < (k : ℝ) + N - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  positivity

private theorem primeCorrection_summable : Summable primeCorrection := by
  apply (summable_nat_add_iff 2).mp
  apply summable_of_sum_range_le (fun _ => primeCorrection_nonneg _) (c := 1 / 2)
  intro k
  have h := sum_correction_tail_bound (N := 2) (by decide) k
  apply le_trans h
  push_cast
  have : 0 < (k : ℝ) + 2 - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (sub_le_self _ (by positivity)).trans_eq (by norm_num)

/-- The omitted prime powers are bounded by a telescoping integer tail. -/
theorem correctionTail_bounds {z : ℝ} (hz : 1 < z) :
    0 ≤ correctionTail z ∧ correctionTail z ≤ 1 / (2 * ((⌈z⌉₊ : ℝ) - 1)) := by
  have hc : (1 : ℝ) < (⌈z⌉₊ : ℝ) := hz.trans_le (Nat.le_ceil z)
  have hc' : 2 ≤ ⌈z⌉₊ := by exact_mod_cast hc
  exact ⟨tsum_nonneg fun i => primeCorrection_nonneg _, tsum_correction_tail_bound hc'⟩

private noncomputable def allDensity (z : ℝ) : ℝ :=
  ∏ p ∈ Greaves.primesBelow z, (1 - (p : ℝ)⁻¹)

private theorem primesBelow_eq (z : ℝ) :
    Greaves.primesBelow z = (range ⌈z⌉₊).filter Nat.Prime := by
  ext p
  simp only [Greaves.primesBelow, Greaves.mem_primesIn, mem_filter, mem_range, Nat.lt_ceil]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  tauto

private theorem factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (p : ℝ)⁻¹ := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr h)

private theorem allDensity_pos (z : ℝ) : 0 < allDensity z := by
  exact prod_pos fun _ hp => factor_pos (Greaves.primesBelow_primes z _ hp)

private theorem allDensity_eq {z : ℝ} (hz : 2 < z) : allDensity z = oddDensity z / 2 := by
  have he : Greaves.primesBelow z = insert 2 ((Greaves.primesBelow z).filter (fun p => 3 ≤ p)) := by
    ext p
    simp only [mem_insert, mem_filter]
    constructor
    · intro hp
      have htwo := (Greaves.primesBelow_primes z _ hp).two_le
      rcases eq_or_ne p 2 with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (rfl | ⟨hp, _⟩)
      · exact Greaves.mem_primesIn.mpr ⟨Nat.prime_two, by norm_num, by simpa using hz⟩
      · exact hp
  unfold allDensity
  rw [he, prod_insert (fun hm => by have := (mem_filter.mp hm).2; omega)]
  unfold oddDensity
  simp only [one_div]
  norm_num
  ring

private theorem correction_sum (z : ℝ) :
    ∑ i ∈ range ⌈z⌉₊, primeCorrection i =
      -(log (allDensity z) + ∑ p ∈ Greaves.primesBelow z, (p : ℝ)⁻¹) := by
  have hlog : log (allDensity z) = ∑ p ∈ Greaves.primesBelow z, log (1 - (p : ℝ)⁻¹) :=
    log_prod fun p hp => (factor_pos (Greaves.primesBelow_primes z _ hp)).ne'
  rw [hlog, ← sum_add_distrib, ← sum_neg_distrib, primesBelow_eq, sum_filter]
  rfl

/-- Exact strict odd Euler product identity with the common Mertens center. -/
theorem log_oddDensity_centered {z : ℝ} (hz : 2 < z) :
    log (oddDensity z * log z / 2) =
      -eulerMascheroniConstant - centeredReciprocal z + correctionTail z := by
  have hs := primeCorrection_summable.sum_add_tsum_nat_add ⌈z⌉₊
  rw [correction_sum] at hs
  have he : oddDensity z * log z / 2 = log z * allDensity z := by
    rw [allDensity_eq hz]
    ring
  rw [he, log_mul (log_pos (by linarith)).ne' (allDensity_pos z).ne']
  unfold centeredReciprocal mertensCenter correctionTail
  linarith only [hs]

/-- Any upper bound on the centered reciprocal error gives a product floor. -/
theorem oddDensity_centered_lower {z e : ℝ} (hz : 2 < z) (he : centeredReciprocal z ≤ e) :
    exp (-eulerMascheroniConstant - e) ≤ oddDensity z * log z / 2 := by
  have hd := allDensity_pos z
  rw [allDensity_eq hz] at hd
  have hpos : 0 < oddDensity z * log z / 2 := by
    have hl : 0 < log z := log_pos (by linarith)
    have hm := mul_pos hd hl
    convert hm using 1
    ring
  apply (le_log_iff_exp_le hpos).mp
  rw [log_oddDensity_centered hz]
  linarith only [he, (correctionTail_bounds (show 1 < z by linarith)).1]

/-- The normalized smoothed-slab product floor at the cutoff `exp (b * ℓ)`. -/
theorem oddDensity_smoothed_lower {b ℓ e : ℝ} (hb : 0 < b)
    (hz : 2 < exp (b * ℓ)) (he : centeredReciprocal (exp (b * ℓ)) ≤ e) :
    exp (-eulerMascheroniConstant - e) / b ≤ (ℓ / 2) * oddDensity (exp (b * ℓ)) := by
  apply (div_le_iff₀ hb).mpr
  have h := oddDensity_centered_lower hz he
  rw [log_exp] at h
  convert h using 1
  ring

end Legendre.P2.Tree
