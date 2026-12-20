import Legendre.P2.Fourier.Dyadic
import Legendre.P2.Selberg.GramTable

/-! Pointwise upper bounds for the Selberg coefficients in a dyadic shell. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

private theorem gram_multiples_le {R z : ℝ} {d : ℕ} (hd : 0 < d) :
    ∑ k ∈ Selberg.support R z with d ∣ k, 1/(k.totient : ℝ) ≤
      Selberg.gram (Selberg.support (R/d) (R/d)) / (d.totient : ℝ) := by
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
  let D := Selberg.support (R/d) (R/d)
  let A := D.filter (Nat.Coprime d)
  have himage : (Selberg.support R z).filter (d ∣ ·) ⊆ A.image (d * ·) := by
    intro k hk
    obtain ⟨hkS, a, rfl⟩ := mem_filter.mp hk
    obtain ⟨hR, hsq, _⟩ := Selberg.mem_support.mp hkS
    have ha : (a : ℝ) < R/d := by
      rw [lt_div_iff₀ hd₀]
      push_cast at hR
      linarith only [hR, mul_comm (a : ℝ) d]
    refine mem_image.mpr ⟨a, mem_filter.mpr ⟨Selberg.mem_support.mpr
      ⟨ha, Squarefree.of_mul_right hsq, ?_⟩, Nat.coprime_of_squarefree_mul hsq⟩, rfl⟩
    intro p hp
    have hp' := Nat.le_of_dvd (Nat.pos_of_ne_zero (Squarefree.of_mul_right hsq).ne_zero)
      (Nat.dvd_of_mem_primeFactors hp)
    exact (Nat.cast_le.mpr hp').trans_lt ha
  calc
    _ ≤ ∑ k ∈ A.image (d * ·), 1/(k.totient : ℝ) :=
      sum_le_sum_of_subset_of_nonneg himage fun _ _ _ => by positivity
    _ = ∑ a ∈ A, 1/((d*a).totient : ℝ) :=
      sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hd h
    _ = ∑ a ∈ A, (1/(a.totient : ℝ))/(d.totient : ℝ) := by
      refine sum_congr rfl fun a ha => ?_
      rw [Nat.totient_mul (mem_filter.mp ha).2]
      push_cast
      rw [div_div, mul_comm]
    _ ≤ _ := by
      rw [Selberg.gram, sum_div]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem shell_gram_le (j : ℕ) :
    Selberg.gram (Selberg.support ((2 : ℝ)^(j+1)) ((2 : ℝ)^(j+1))) ≤ shellGram j := by
  let Q : ℕ := 1000000000000000
  have hQ : 0 < Q := by decide
  rcases j with _ | _ | _ | j
  · have h := Selberg.gramScaled_upper (R := 2) (N := 1) hQ
      (by decide) (by norm_num)
    have hc : Selberg.gramScaled Q 1 = 1000000000000000 := by decide +kernel
    rw [hc] at h
    norm_num [Q, shellGram] at h ⊢
    linarith
  · have h := Selberg.gramScaled_upper (R := 4) (N := 3) hQ
      (by decide) (by norm_num)
    have hc : Selberg.gramScaled Q 3 = 2500000000000000 := by decide +kernel
    rw [hc] at h
    norm_num [Q, shellGram] at h ⊢
    linarith
  · have h := Selberg.gramScaled_upper (R := 8) (N := 7) hQ
      (by decide) (by norm_num)
    have hc : Selberg.gramScaled Q 7 = 3416666666666666 := by decide +kernel
    rw [hc] at h
    norm_num [Q, shellGram] at h ⊢
    linarith
  · have h := (Selberg.gram_bounds ((2 : ℝ)^(j+3+1))
      (by apply one_le_pow₀; norm_num)).2.1
    rw [Real.log_pow] at h
    simp only [shellGram, Nat.succ_ne_zero, ite_false, sub_zero]
    have hb : j+3 ≠ 1 ∧ j+3 ≠ 2 := by omega
    simp only [hb.1, hb.2, ite_false, sub_zero]
    exact h.trans (by
      apply add_le_add_left
      have hc : (↑(j+3+1) : ℝ) = (↑(j+1+1+1) : ℝ)+1 := by
        rw [show j+3+1 = (j+1+1+1)+1 by omega, Nat.cast_add, Nat.cast_one]
      rw [← hc]
      calc
        _ ≤ (↑(j+3+1) : ℝ)*0.694 :=
          mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg _)
        _ = _ := mul_comm _ _)

/-- The Selberg inversion on a shell costs at most its Gram majorant, times
the quotient of the divisor by its totient, divided by the Gram sum of the
support. -/
theorem abs_weight_le_shell {R z : ℝ} {d : ℕ} (hR : 1 < R) (hd : 0 < d)
    (j : ℕ) (hsize : R ≤ (d : ℝ)*(2 : ℝ)^(j+1)) :
    |Selberg.weight (Selberg.support R z) d| ≤
      ((d : ℝ)/(d.totient : ℝ)) * shellGram j / Selberg.gram (Selberg.support R z) := by
  let S := Selberg.support R z
  let G := Selberg.gram S
  have hG : 0 < G := Selberg.gram_pos S (Selberg.support_one_mem hR)
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum₀ : 0 ≤ ∑ k ∈ S with d ∣ k, 1/(k.totient : ℝ) :=
    sum_nonneg (fun _ _ => by positivity)
  have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have hs : R/d ≤ (2 : ℝ)^(j+1) := (div_le_iff₀ hd₀).2 (by simpa [mul_comm] using hsize)
  change |Selberg.weight S d| ≤ _
  rw [Selberg.weight_eq S (Selberg.support_squarefree (R := R) (z := z)), abs_mul,
    abs_div, abs_mul, abs_of_pos hG, abs_of_pos hd₀, abs_of_nonneg hsum₀]
  calc
    _ ≤ (↑d/G) * ∑ k ∈ S with d ∣ k, 1/(k.totient : ℝ) := by
      gcongr
      simpa using mul_le_mul_of_nonneg_right hμ hd₀.le
    _ ≤ (↑d/G) * (Selberg.gram (Selberg.support (R/d) (R/d))/(d.totient : ℝ)) :=
      mul_le_mul_of_nonneg_left (gram_multiples_le hd) (by positivity)
    _ ≤ (↑d/G) * (shellGram j/(d.totient : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        ((Selberg.gram_full_mono hs).trans (shell_gram_le j)) hφ.le) (by positivity)
    _ = _ := by dsimp [G, S]; ring

end
end Legendre.P2.Fourier
