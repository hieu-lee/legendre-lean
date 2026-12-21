import Legendre.P2.Smooth.RayInterfaces
import Legendre.P2.Smooth.RayEndpoints
import Legendre.P2.Greaves.Singleton

namespace Legendre.P2.Smooth.Ray

open Finset Greaves
noncomputable section

variable {R : Ray}

private def params (R : Ray) (n : ℕ) : Greaves.Params :=
  ⟨R.cut n 1, R.degree, R.U, R.V, R.z n, R.Z n⟩

private theorem mark_paid_by_deficit {n v p q : ℕ} (hℓ : 0 < R.ell n)
    (hq : 0 < (q : ℝ)) (hp : p ∈ factorsBetween v (R.z n) (R.roughCut n q)) :
    R.linearWeight n p ≤ R.deficit n q := by
  obtain ⟨hpv, hpz, hpCut⟩ := mem_filter.mp hp
  have hmin : (p : ℝ) < (min (q : ℝ) (Real.sqrt (R.cut n 1 / q))) := by
    exact (lt_max_iff.mp hpCut).resolve_left (not_lt_of_ge hpz)
  have hs := (Real.lt_sqrt (Nat.cast_nonneg p)).mp (lt_min_iff.mp hmin).2
  have hD : (p : ℝ)^2 * q < R.cut n 1 := (lt_div_iff₀ hq).mp hs
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors hpv)
  have hlog := Real.log_lt_log (mul_pos (by positivity : 0 < (p : ℝ)^2) hq) hD
  rw [Real.log_mul (by positivity : (p : ℝ)^2 ≠ 0) hq.ne', Real.log_pow,
    show R.cut n 1 = Real.exp (R.ell n) by simp [cut], Real.log_exp] at hlog
  have hexp : 2*R.logCoordinate n p + R.logCoordinate n q < 1 := by
    unfold logCoordinate
    rw [← mul_div_assoc, ← add_div, div_lt_one hℓ]
    simpa using hlog
  have hV : 2*(R.V : ℝ) + (R.U : ℝ) = 1 := by
    unfold V
    push_cast
    ring
  have hW : (R.W : ℝ) = (R.U : ℝ)-(R.V : ℝ) := by simp [W]
  have hpw : R.linearWeight n p ≤ R.logCoordinate n p - (R.V : ℝ) := min_le_right _ _
  have hc₀ : 0 ≤ R.deficit n q := sub_nonneg.mpr (min_le_left _ _)
  have hc : (R.U : ℝ)-R.logCoordinate n q ≤ R.deficit n q := by
    have hw : R.linearWeight n q ≤ R.logCoordinate n q - (R.V : ℝ) := min_le_right _ _
    unfold deficit
    linarith only [hW, hw]
  by_cases h : 0 ≤ (R.U : ℝ)-R.logCoordinate n q
  · linarith only [hexp, hV, hpw, hc, h]
  · linarith only [hexp, hV, hpw, hc₀, le_of_not_ge h]

private theorem rough_of_survivingMark {n v p q : ℕ} (hqz : R.z n ≤ (q : ℝ))
    (hp : p ∈ factorsBetween v (R.z n) (R.roughCut n q)) (h : Rough (v/p) q) :
    Rough v (R.z n) := by
  obtain ⟨hpv, hpz, _⟩ := mem_filter.mp hp
  obtain ⟨hpp, hpd, hv⟩ := Nat.mem_primeFactors.mp hpv
  intro s hs
  obtain ⟨hsp, hsd, _⟩ := Nat.mem_primeFactors.mp hs
  rw [← Nat.div_mul_cancel hpd] at hsd
  rcases hsp.dvd_mul.mp hsd with hd | hd
  · have hv' := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hpd) hpp.pos
    exact hqz.trans (h s (hsp.mem_primeFactors hd hv'.ne'))
  · rw [(Nat.prime_dvd_prime_iff_eq hsp hpp).mp hd]
    exact hpz

/-- The rough and singleton cases are exclusive, and the surviving
linear mark never costs more than the outer deficit. -/
theorem linearCharge_le_rough {n v q : ℕ} (hℓ : 0 < R.ell n) (hq : 0 < (q : ℝ))
    (hqz : R.z n ≤ (q : ℝ)) :
    R.linearCharge n v q ≤ R.deficit n q * I v (R.z n) := by
  classical
  let S := factorsBetween v (R.z n) (R.roughCut n q)
  have hexclusive (p : ℕ) (hp : p ∈ S) : ¬ Rough v (R.roughCut n q) :=
    Greaves.mark_exclusive (params R n) hp
  have hzero {p : ℕ} (h : ¬ Rough (v/p) q) : R.linearWeight n p * I (v/p) q = 0 := by
    simp [I, h]
  unfold linearCharge
  change R.deficit n q * I v (R.roughCut n q) +
    (∑ p ∈ S, R.linearWeight n p * I (v/p) q) ≤ _
  by_cases hCut : Rough v (R.roughCut n q)
  · have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => hexclusive p hp hCut
    have hZ : Rough v (R.z n) := fun p hp => (le_max_left _ _).trans (hCut p hp)
    simp [I, hCut, hZ, hS]
  · by_cases hmark : ∃ p ∈ S, Rough (v/p) q
    · obtain ⟨p, hp, hRough⟩ := hmark
      have hZ := rough_of_survivingMark hqz hp hRough
      have hsum : (∑ s ∈ S, R.linearWeight n s * I (v/s) q) =
          R.linearWeight n p * I (v/p) q := by
        apply sum_eq_single_of_mem p hp
        intro s hs hsp
        exact hzero (fun h => hsp (Greaves.mark_unique (params R n) hqz hs hp h))
      rw [hsum]
      simpa [I, hCut, hZ, hRough] using mark_paid_by_deficit hℓ hq hp
    · have hsum : (∑ p ∈ S, R.linearWeight n p * I (v/p) q) = 0 :=
        sum_eq_zero fun p hp => hzero (fun h => hmark ⟨p, hp, h⟩)
      rw [hsum, add_zero]
      have hn : 0 ≤ R.deficit n q := sub_nonneg.mpr (min_le_left _ _)
      have hI : 0 ≤ I v (R.z n) := by unfold I; split <;> norm_num
      simpa [I, hCut] using mul_nonneg hn hI

/-- The unproved part of the linear Greaves transfer is the corrected
pointwise comparison with the final (P₂) indicator. -/
def LinearLedgerBound (R : Ray) : Prop :=
  ∀ n, R.InSlab n → ∀ m ∈ squareWindow n, R.linearLedger n m ≤
    (R.W : ℝ) * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0)

theorem linearGreaves_of_pointwise (C : R.Certificate) (hab : R.a ≤ R.b)
    (hLedger : R.LinearLedgerBound) : R.LinearGreavesInputs := by
  intro n hn
  refine ⟨hLedger n hn, ?_⟩
  intro i q hq v
  obtain ⟨hp, hleft, _⟩ := mem_primesIn.mp hq
  have hℓ := ell_pos C hn
  have hab' : (R.a : ℝ) ≤ R.b := by exact_mod_cast hab
  have ht : (R.a : ℝ) ≤ R.edgeAt i := by
    rw [← edge_start C] at hab'
    exact hab'.trans (edgeAt_mono R (Nat.zero_le i))
  have hcut : R.z n ≤ R.cut n (R.edgeAt i) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hℓ.le)
  exact linearCharge_le_rough hℓ (Nat.cast_pos.mpr hp.pos) (hcut.trans hleft)

end
end Legendre.P2.Smooth.Ray
