import Legendre.EulerSmall
import Legendre.ExplicitMertens

/-!
# The Mertens product through 2^16, and its explicit size beyond

The kernel walks down from 2^16 twice, rounding the running product
`∏ (1 − 1/p)` down and up at scale 2^96, and certifies
`0.05061325 ≤ ∏_{p ≤ 2^16} (1 − 1/p) ≤ 0.05061326`. Schoenfeld's bound
carries this anchor to every `z ≥ 2^16` in both directions
(`ExplicitMertens.density_lower`, `ExplicitMertens.density_upper`):

  `0.5578 ≤ log z · ∏_{p ≤ z} (1 − 1/p) ≤ 0.5747`.

Mertens' third theorem gives the limit `e^{−γ} = 0.56146…`; the proof
never needs the constant itself.
-/

namespace Legendre.ExplicitMertens
open Finset Real Legendre.Rough Legendre.EulerSieve

private def lowWalk : ℕ → ℕ → ℕ
  | 0, v => v
  | n+1, v => if ptest (n+1) then lowWalk n (v*n/(n+1)) else lowWalk n v

private def highWalk : ℕ → ℕ → ℕ
  | 0, v => v
  | n+1, v => if ptest (n+1) then highWalk n ((v*n+n)/(n+1)) else highWalk n v

private def scale : ℕ := 2^96

set_option maxRecDepth 200000 in
private theorem walks_ok :
    5061325 * scale ≤ 100000000 * lowWalk 65536 scale ∧
      100000000 * highWalk 65536 scale ≤ 5061326 * scale := by
  decide +kernel

private theorem density_step {n : ℕ} (hn : n + 1 ≤ 65536) (hp : Nat.Prime (n+1)) :
    density (above n) = n / (n+1) * density (above (n+1)) := by
  have hnot : n+1 ∉ above (n+1) := by
    unfold above; rw [mem_filter]; exact fun h => lt_irrefl _ h.2
  rw [above_succ hn, ite_eq_left hp, density_insert hnot]
  push_cast; field_simp; ring

private theorem lowWalk_spec (c : ℚ) : ∀ n (v : ℕ), n ≤ 65536 →
    (v:ℚ) ≤ c * density (above n) → (lowWalk n v : ℚ) ≤ c * density (above 0) := by
  intro n
  induction n with
  | zero => intro v _ hv; exact hv
  | succ n ih =>
    intro v hn hv
    by_cases hpr : Nat.Prime (n+1)
    · have ht : ptest (n+1) = true := (ptest_iff hn).mpr hpr
      simp only [lowWalk, ht, ite_true]
      refine ih _ (by omega) ?_
      rw [density_step hn hpr]
      have h1 : ((v*n/(n+1) : ℕ):ℚ) * (n+1) ≤ v * n := by
        exact_mod_cast Nat.div_mul_le_self (v*n) (n+1)
      have hn1 : (0:ℚ) < n + 1 := by positivity
      have hD := density_pos (above_primes (n+1))
      calc ((v*n/(n+1) : ℕ):ℚ) ≤ v * n / (n+1) := by rw [le_div_iff₀ hn1]; exact h1
        _ ≤ c * density (above (n+1)) * n / (n+1) := by
          apply div_le_div_of_nonneg_right _ hn1.le
          exact mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n)
        _ = _ := by ring
    · have ht : ptest (n+1) = false := by
        cases h' : ptest (n+1)
        · rfl
        · exact absurd ((ptest_iff hn).mp h') hpr
      simp only [lowWalk, ht, Bool.false_eq_true, ite_false]
      exact ih v (by omega) (by rw [above_succ hn, ite_eq_right hpr]; exact hv)

private theorem highWalk_spec (c : ℚ) : ∀ n (v : ℕ), n ≤ 65536 →
    c * density (above n) ≤ (v:ℚ) → c * density (above 0) ≤ (highWalk n v : ℚ) := by
  intro n
  induction n with
  | zero => intro v _ hv; exact hv
  | succ n ih =>
    intro v hn hv
    by_cases hpr : Nat.Prime (n+1)
    · have ht : ptest (n+1) = true := (ptest_iff hn).mpr hpr
      simp only [highWalk, ht, ite_true]
      refine ih _ (by omega) ?_
      rw [density_step hn hpr]
      have h1 : (v * n : ℚ) ≤ (((v*n+n)/(n+1) : ℕ):ℚ) * (n+1) := by
        have := Nat.lt_div_mul_add (a := v*n+n) (show 0 < n+1 by omega)
        have h' : v*n ≤ (v*n+n)/(n+1)*(n+1) := by
          generalize (v*n+n)/(n+1) = q at this ⊢
          have : v*n < q*(n+1) + 1 := by linarith
          exact Nat.lt_succ_iff.mp this
        exact_mod_cast h'
      have hn1 : (0:ℚ) < n + 1 := by positivity
      calc c * (n / (n+1) * density (above (n+1))) = c * density (above (n+1)) * n / (n+1) := by
            ring
        _ ≤ v * n / (n+1) := by
          apply div_le_div_of_nonneg_right _ hn1.le
          exact mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n)
        _ ≤ _ := by rw [div_le_iff₀ hn1]; exact h1
    · have ht : ptest (n+1) = false := by
        cases h' : ptest (n+1)
        · rfl
        · exact absurd ((ptest_iff hn).mp h') hpr
      simp only [highWalk, ht, Bool.false_eq_true, ite_false]
      exact ih v (by omega) (by rw [above_succ hn, ite_eq_right hpr]; exact hv)

private theorem above_zero : above 0 = through 65536 := by
  unfold above
  exact filter_true_of_mem fun p hp => (mem_filter.mp hp).2.pos

set_option maxRecDepth 200000 in
/-- **Anchor.** `0.05061325 ≤ ∏_{p ≤ 2^16} (1 − 1/p) ≤ 0.05061326`. -/
theorem density_anchor :
    (5061325 / 100000000 : ℚ) ≤ density (through 65536) ∧
      density (through 65536) ≤ 5061326 / 100000000 := by
  have hs : (0:ℚ) < scale := by unfold scale; positivity
  have h1 : (density (above 65536)) = 1 := by
    have : above 65536 = ∅ := by
      ext q; simp only [above, through, mem_filter, mem_Ioc, notMem_empty, iff_false]; omega
    rw [this]; simp [density]
  have hl := lowWalk_spec scale 65536 scale le_rfl (by rw [h1, mul_one])
  have hh := highWalk_spec scale 65536 scale le_rfl (by rw [h1, mul_one])
  rw [above_zero] at hl hh
  obtain ⟨w1, w2⟩ := walks_ok
  have w1' : (5061325 : ℚ) * scale ≤ 100000000 * lowWalk 65536 scale := by exact_mod_cast w1
  have w2' : (100000000 : ℚ) * highWalk 65536 scale ≤ 5061326 * scale := by exact_mod_cast w2
  clear w1 w2 h1
  generalize (lowWalk 65536 scale : ℚ) = L at hl w1'
  generalize (highWalk 65536 scale : ℚ) = U at hh w2'
  generalize (scale : ℚ) = S at hs hl hh w1' w2'
  generalize density (through 65536) = D at hl hh ⊢
  constructor
  · have h := w1'.trans (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℚ) ≤ 100000000))
    have h' : S * 5061325 ≤ S * (100000000 * D) := by linarith
    have := le_of_mul_le_mul_left h' hs
    rw [div_le_iff₀ (by norm_num)]; linarith
  · have h := (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℚ) ≤ 100000000)).trans w2'
    have h' : S * (100000000 * D) ≤ S * 5061326 := by linarith
    have := le_of_mul_le_mul_left h' hs
    rw [le_div_iff₀ (by norm_num)]; linarith

private theorem split (z : ℕ) (hz : 65536 ≤ z) :
    density (through z) = density (through 65536) * density ((through z).filter (65536 < ·)) := by
  have hlow : (through z).filter (fun p => ¬ 65536 < p) = through 65536 := by
    ext q; simp only [through, mem_filter, mem_Ioc, not_lt]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
  unfold density
  rw [← prod_filter_mul_prod_filter_not (through z) (65536 < ·), hlow, mul_comm]

private theorem log_65536 : Real.log ((65536:ℕ):ℝ) = 16 * Real.log 2 := by
  rw [show ((65536:ℕ):ℝ) = 2 ^ 16 by norm_num, Real.log_pow]; norm_num

private theorem sqrt_65536 : √((65536:ℕ):ℝ) = 256 := by
  rw [show ((65536:ℕ):ℝ) = 256 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Explicit Mertens' third theorem beyond 2^16.** Under Schoenfeld's bound,
`0.5578 ≤ log z · ∏_{p ≤ z} (1 − 1/p) ≤ 0.5747` for every integer `z ≥ 2^16`. -/
theorem mertens_third (hS : SchoenfeldPsi) {z : ℕ} (hz : 65536 ≤ z) :
    0.5578 ≤ Real.log z * ((density (through z) : ℚ) : ℝ) ∧
      Real.log z * ((density (through z) : ℚ) : ℝ) ≤ 0.5747 := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hπ := Real.pi_gt_d2
  have hz' : (65536:ℝ) ≤ z := by exact_mod_cast hz
  have hlz : 0 < Real.log (z:ℝ) := Real.log_pos (by linarith)
  obtain ⟨a1, a2⟩ := density_anchor
  have a1' : (0.05061325:ℝ) ≤ ((density (through 65536) : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr a1; push_cast at this ⊢; linarith
  have a2' : ((density (through 65536) : ℚ) : ℝ) ≤ 0.05061326 := by
    have := (Rat.cast_le (K := ℝ)).mpr a2; push_cast at this ⊢; linarith
  have hsplit : ((density (through z) : ℚ) : ℝ) = ((density (through 65536) : ℚ) : ℝ) *
      ((density ((through z).filter (65536 < ·)) : ℚ) : ℝ) := by
    rw [split z hz]; push_cast; ring
  have herr : err ((65536:ℕ):ℝ) ≤ 0.0061069 := by
    unfold err; rw [log_65536, sqrt_65536, div_le_iff₀ (by positivity)]; nlinarith
  have herr₂ : err₂ ((65536:ℕ):ℝ) ≤ 0.023153 := by
    unfold err₂; rw [sqrt_65536]
    have : (48:ℝ) / (11 * 256) ≤ 0.0170455 := by norm_num
    linarith
  have herr₂0 : 0 ≤ err₂ ((65536:ℕ):ℝ) := by
    unfold err₂ err; rw [log_65536, sqrt_65536]; positivity
  have hlo := density_lower hS (y := 65536) (x := z) le_rfl hz
  have hhi := density_upper hS (y := 65536) (x := z) le_rfl hz
  rw [log_65536] at hlo hhi
  set T := ((density ((through z).filter (65536 < ·)) : ℚ) : ℝ)
  set A := ((density (through 65536) : ℚ) : ℝ)
  have hT0 : 0 ≤ T := by
    have := density_pos (S := (through z).filter (65536 < ·))
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
    exact Rat.cast_nonneg.mpr this.le
  rw [hsplit]
  constructor
  · -- log z · A · T ≥ A · 16 log 2 · (1 − err − 1/65536)
    have h1 : Real.log z * T ≥ 16 * Real.log 2 * (1 - err ((65536:ℕ):ℝ) - 1 / ((65536:ℕ):ℝ)) := by
      have e : Real.log z * (16 * Real.log 2 / Real.log z * (1 - err ((65536:ℕ):ℝ) - 1 / ((65536:ℕ):ℝ))) =
          16 * Real.log 2 * (1 - err ((65536:ℕ):ℝ) - 1 / ((65536:ℕ):ℝ)) := by field_simp
      rw [← e]; exact mul_le_mul_of_nonneg_left hlo hlz.le
    have h2 : 16 * Real.log 2 * (1 - err ((65536:ℕ):ℝ) - 1 / ((65536:ℕ):ℝ)) ≥ 11.0224 := by
      norm_num; nlinarith
    calc (0.5578:ℝ) ≤ 0.05061325 * 11.0224 := by norm_num
      _ ≤ A * (Real.log z * T) := mul_le_mul a1' (by linarith) (by norm_num) (by linarith)
      _ = Real.log z * (A * T) := by ring
  · have hexp : Real.exp (err₂ ((65536:ℕ):ℝ)) ≤ 1 / (1 - 0.023153) := by
      refine (Real.exp_bound_div_one_sub_of_interval herr₂0 (lt_of_le_of_lt herr₂ (by norm_num))).trans ?_
      apply one_div_le_one_div_of_le (by norm_num); linarith
    have h1 : Real.log z * T ≤ 16 * Real.log 2 * Real.exp (err₂ ((65536:ℕ):ℝ)) := by
      have e : Real.log z * (16 * Real.log 2 / Real.log z * Real.exp (err₂ ((65536:ℕ):ℝ))) =
          16 * Real.log 2 * Real.exp (err₂ ((65536:ℕ):ℝ)) := by field_simp
      rw [← e]; exact mul_le_mul_of_nonneg_left hhi hlz.le
    have h2 : 16 * Real.log 2 * Real.exp (err₂ ((65536:ℕ):ℝ)) ≤ 11.3533 := by
      have : 16 * Real.log 2 ≤ 11.0903549 := by linarith
      calc 16 * Real.log 2 * Real.exp (err₂ ((65536:ℕ):ℝ)) ≤ 11.0903549 * (1 / (1 - 0.023153)) :=
            mul_le_mul this hexp (Real.exp_pos _).le (by norm_num)
        _ ≤ 11.3533 := by norm_num
    calc Real.log z * (A * T) = A * (Real.log z * T) := by ring
      _ ≤ 0.05061326 * 11.3533 := mul_le_mul a2' (h1.trans h2)
          (mul_nonneg hlz.le hT0) (by norm_num)
      _ ≤ 0.5747 := by norm_num

end Legendre.ExplicitMertens
