import Legendre.P2.Tree.AnchorReciprocalSuffix

namespace Legendre.P2.Tree
open Real

private theorem exp_gt_two_of_seven {u : ℝ} (hu : 7 ≤ u) :
    2 < exp u := by
  linarith only [add_one_le_exp u, hu]

private theorem smoothed_of_tier {b ℓ t cap : ℝ}
    (hb : 0 < b) (ht : 7 ≤ t) (hle : t ≤ b * ℓ) (hc : 0 ≤ cap)
    (hE : |centeredReciprocal (exp (b * ℓ))| ≤ cap / (b * ℓ)^3) :
    exp (-eulerMascheroniConstant - cap/t^3) / b ≤
      (ℓ / 2) * oddDensity (exp (b * ℓ)) := by
  have ht₀ : 0 < t := by linarith
  have herr := div_le_div_of_nonneg_left hc (pow_pos ht₀ 3)
    (pow_le_pow_left₀ ht₀.le hle 3)
  exact oddDensity_smoothed_lower hb (exp_gt_two_of_seven (ht.trans hle))
    ((le_abs_self _).trans (hE.trans herr))

/-- Product floor using the reciprocal tier at a slab's lower endpoint. -/
theorem oddDensity_smoothed_seven (hS : ExplicitMertens.SchoenfeldPsi)
    (hR : Primes.IntegratedPsiBound) {b ℓ t : ℝ} (hb : 0 < b)
    (ht : 7 ≤ t) (hle : t ≤ b * ℓ) :
    exp (-eulerMascheroniConstant - 2.5/t^3) / b ≤
      (ℓ / 2) * oddDensity (exp (b * ℓ)) := by
  apply smoothed_of_tier hb ht hle (by norm_num)
  have h := centeredReciprocal_seven hS hR (exp_pos (b * ℓ))
    (show 7 ≤ log (exp (b * ℓ)) by rw [log_exp]; exact ht.trans hle)
  simpa only [log_exp] using h

theorem oddDensity_smoothed_eleven (hS : ExplicitMertens.SchoenfeldPsi)
    (hR : Primes.IntegratedPsiBound) {b ℓ t : ℝ} (hb : 0 < b)
    (ht : 11 ≤ t) (hle : t ≤ b * ℓ) :
    exp (-eulerMascheroniConstant - 1/t^3) / b ≤
      (ℓ / 2) * oddDensity (exp (b * ℓ)) := by
  apply smoothed_of_tier hb (show 7 ≤ t by linarith) hle (by norm_num)
  have h := centeredReciprocal_eleven hS hR (exp_pos (b * ℓ))
    (show 11 ≤ log (exp (b * ℓ)) by rw [log_exp]; exact ht.trans hle)
  simpa only [log_exp] using h

theorem oddDensity_smoothed_twentyThree (hS : ExplicitMertens.SchoenfeldPsi)
    (hR : Primes.IntegratedPsiBound) {b ℓ t : ℝ} (hb : 0 < b)
    (ht : 23 ≤ t) (hle : t ≤ b * ℓ) :
    exp (-eulerMascheroniConstant - 0.21/t^3) / b ≤
      (ℓ / 2) * oddDensity (exp (b * ℓ)) := by
  apply smoothed_of_tier hb (show 7 ≤ t by linarith) hle (by norm_num)
  have h := centeredReciprocal_analytic_twentyThree hS hR (exp_pos (b * ℓ))
    (show 23 ≤ log (exp (b * ℓ)) by rw [log_exp]; exact ht.trans hle)
  simpa only [log_exp] using h

theorem oddDensity_smoothed_suffix (hS : ExplicitMertens.SchoenfeldPsi)
    (hR : Primes.IntegratedPsiBound) {p : ℕ} (hp : p.Prime) {b ℓ : ℝ}
    (hb : 0 < b) (hz : 2 < exp (b * ℓ)) (h : (p : ℝ) ≤ exp (b * ℓ)) :
    exp (-eulerMascheroniConstant - smallEndpointSuffix p) / b ≤
      (ℓ / 2) * oddDensity (exp (b * ℓ)) :=
  oddDensity_smoothed_lower hb hz ((le_abs_self _).trans (smallEndpointSuffix_bound hS hR hp h))

end Legendre.P2.Tree
