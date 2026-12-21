-- Adapted from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Primes/SmallEndpoints.lean,
-- commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- License and contributors: third_party/legendre-almost-primes/.
import Legendre.P2.Tree.AnchorReciprocalTiers

/-!
# The small-endpoint suffix envelope

Use the maximum of both one-sided jump errors through the reference point
60001. Their common reference offset is covered by the certified error
at 60001. The analytic tier covers all later endpoints.
-/

namespace Legendre.P2.Tree

open Finset Real

private noncomputable abbrev primesLT := Greaves.primesBelow

private noncomputable def Hleft (x : ℝ) : ℝ := ∑ p ∈ primesLT x, (p : ℝ)⁻¹

private theorem mem_primesLT_real {x : ℝ} {p : ℕ} (_hx : 0 ≤ x) :
    p ∈ primesLT x ↔ (p : ℝ) < x ∧ p.Prime := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  simp only [primesLT, Greaves.primesBelow, Greaves.mem_primesIn, hp, true_and, and_comm]

private theorem mem_primesLE_real {x : ℝ} {p : ℕ} (hx : 0 ≤ x) :
    p ∈ primesLE ⌊x⌋₊ ↔ (p : ℝ) ≤ x ∧ p.Prime := by
  simp only [primesLE, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hx]


private noncomputable def referenceCenter : ℝ := Hleft 60001 - log (log 60001)

private noncomputable def centeredJumpCost (p : ℕ) : ℝ :=
  max |Hleft p - log (log p) - referenceCenter| |primeH p - log (log p) - referenceCenter|

private noncomputable def jumpCosts (p : ℕ) : Finset ℝ := by
  classical
  exact insert 0 (((primesLT 60001).filter (p ≤ ·)).image centeredJumpCost)

/-- Analytic reference fee plus the maximum centered deviation, reading
the jump at p itself and every subsequent jump strictly before 60001. -/
noncomputable def smallEndpointSuffix (p : ℕ) : ℝ :=
  1 / (11:ℝ)^3 + (jumpCosts p).max' (by
    classical
    exact insert_nonempty ..)

private lemma loglog_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    log (log x) ≤ log (log y) :=
  log_le_log (log_pos hx) (log_le_log (zero_lt_one.trans hx) hxy)

/-- Jump comparisons imply the centered envelope throughout the finite range.
The upper comparison uses the last prime at or below x. The lower comparison
uses the first prime at or above x, or the reference point beyond the last jump. -/
private theorem centeredEnvelope_of_jumps {p : ℕ} (hp : p.Prime) {e : ℝ} (he : 0 ≤ e)
    (hj : ∀ q : ℕ, p ≤ q → (q:ℝ) < 60001 → q.Prime → centeredJumpCost q ≤ e)
    {x : ℝ} (hx : (p:ℝ) ≤ x) (hr : x < 60001) :
    |Hleft x - log (log x) - referenceCenter| ≤ e := by
  classical
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hx1 := hp1.trans_le hx
  have hx0 := zero_lt_one.trans hx1
  let A := primesLE ⌊x⌋₊
  have hpA : p ∈ A := (mem_primesLE_real hx0.le).mpr ⟨hx,hp⟩
  let q := A.max' ⟨p,hpA⟩
  have hqA : q ∈ A := A.max'_mem _
  obtain ⟨hqx,hqp⟩ := (mem_primesLE_real hx0.le).mp hqA
  have hq1 : (1:ℝ) < q := by exact_mod_cast hqp.one_lt
  have hq := hj q (A.le_max' _ hpA) (hqx.trans_lt hr) hqp
  have hU : Hleft x ≤ primeH q := by
    unfold Hleft primeH
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
    intro r hrx
    obtain ⟨hr',hpr⟩ := (mem_primesLT_real hx0.le).mp hrx
    apply (mem_primesLE_real (Nat.cast_nonneg (α:=ℝ) q)).mpr
    refine ⟨?_,hpr⟩
    have hrA : r ∈ A := (mem_primesLE_real hx0.le).mpr ⟨hr'.le,hpr⟩
    exact_mod_cast A.le_max' r hrA
  apply abs_le.mpr
  constructor
  · let B := (primesLT 60001).filter fun r : ℕ ↦ x ≤ (r:ℝ)
    by_cases hb : B.Nonempty
    · let r := B.min' hb
      obtain ⟨hrf,hxr⟩ := mem_filter.mp (show r ∈ B from B.min'_mem hb)
      obtain ⟨hrr,hpr⟩ := (mem_primesLT_real (by norm_num : (0:ℝ) ≤ 60001)).mp hrf
      have H : Hleft r ≤ Hleft x := by
        unfold Hleft
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
        intro d hd
        obtain ⟨hdr,hpd⟩ := (mem_primesLT_real (Nat.cast_nonneg (α:=ℝ) r)).mp hd
        apply (mem_primesLT_real hx0.le).mpr
        refine ⟨?_,hpd⟩
        by_contra! hxd
        have hdB : d ∈ B := mem_filter.mpr
          ⟨(mem_primesLT_real (by norm_num)).mpr ⟨hdr.trans hrr,hpd⟩,hxd⟩
        have : (r:ℝ) ≤ d := by exact_mod_cast B.min'_le _ hdB
        linarith
      have hcost := hj r (by exact_mod_cast hx.trans hxr) hrr hpr
      have hlow := (abs_le.mp ((le_max_left _ _).trans hcost)).1
      linarith only [H,hlow,loglog_mono hx1 hxr]
    · have H : Hleft 60001 ≤ Hleft x := by
        unfold Hleft
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
        intro d hd
        obtain ⟨_,hpd⟩ := (mem_primesLT_real (by norm_num : (0:ℝ) ≤ 60001)).mp hd
        apply (mem_primesLT_real hx0.le).mpr
        exact ⟨lt_of_not_ge (fun h ↦ hb ⟨d,mem_filter.mpr ⟨hd,h⟩⟩),hpd⟩
      unfold referenceCenter
      linarith only [H,he,loglog_mono hx1 hr.le]
  · have hhigh := (abs_le.mp ((le_max_right _ _).trans hq)).2
    linarith only [hU,hhigh,loglog_mono hq1 hqx]

/-- The exact S8/S9 suffix fee is valid at every real x from the
retained starting prime onwards, including the analytic tail at 60001. -/
theorem smallEndpointSuffix_bound (hS : ExplicitMertens.SchoenfeldPsi)
    (hR : Primes.IntegratedPsiBound) {p : ℕ} (hp : p.Prime)
    {x : ℝ} (hx : (p:ℝ) ≤ x) :
    |centeredReciprocal x| ≤ smallEndpointSuffix p := by
  classical
  let m := (jumpCosts p).max' (by exact insert_nonempty ..)
  have hm : 0 ≤ m := (jumpCosts p).le_max' 0 (by simp [jumpCosts])
  have hex : exp 11 ≤ 60001 := by
    have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 11
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  have tail (y : ℝ) (hy : 60001 ≤ y) :
      |centeredReciprocal y| ≤ 1/(11:ℝ)^3 := by
    have ey := hex.trans hy
    have ly : 11 ≤ log y := (le_log_iff_exp_le ((exp_pos _).trans_le ey)).mpr ey
    exact (centeredReciprocal_eleven hS hR ((exp_pos _).trans_le ey) ly).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by gcongr))
  change |Hleft x - log (log x) - mertensCenter| ≤ 1/(11:ℝ)^3 + m
  by_cases hr : x < 60001
  · have cen := centeredEnvelope_of_jumps hp hm (fun r hpr hrr hrp ↦
      (jumpCosts p).le_max' _ (by
        apply mem_insert_of_mem
        apply mem_image_of_mem
        exact mem_filter.mpr ⟨(mem_primesLT_real (by norm_num)).mpr ⟨hrr,hrp⟩,hpr⟩)) hx hr
    have ha := centeredReciprocal_reference
    change |referenceCenter - mertensCenter| ≤ _ at ha
    calc
      _ = |(Hleft x - log (log x) - referenceCenter) + (referenceCenter - mertensCenter)| := by
        congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (by linarith only [cen,ha])
  · exact (tail x (le_of_not_gt hr)).trans (by linarith only [hm])

end Legendre.P2.Tree
