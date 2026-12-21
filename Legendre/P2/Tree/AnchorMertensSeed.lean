import Legendre.P2.Tree.AnchorCentered
import Legendre.P2.Primes.ProductGamma
import Legendre.P2.Capacity.PrimeTable
import Legendre.MertensAnchor

/-!
# Numerical enclosure of the exact Mertens center

At the strict cutoff `z = 65537`, combine the verified product through 65536
with the rounded reciprocal sum, a bound on gamma, and the positive omitted
prime-power tail. This yields a center interval for the finite reciprocal
checks and certifies the reference point at 60001.
-/

namespace Legendre.P2.Tree
open Finset Real

private def seedScale : ℕ := 2^50

private noncomputable def seedPrimes (n : ℕ) : List ℕ :=
  Capacity.primeList 2 (min (n + 1) 65536)

private noncomputable def seedFloor (n : ℕ) : ℕ :=
  ((seedPrimes n).map (fun p => seedScale / p)).sum

private theorem seedPrimes_eq {n : ℕ} (hn : n ≤ 65536) :
    (seedPrimes n).toFinset = primesLE n := by
  ext p
  simp only [seedPrimes, List.mem_toFinset, Capacity.mem_primeList (min_le_right _ _),
    primesLE, mem_filter, mem_range]
  constructor
  · rintro ⟨_, h, hp⟩
    exact ⟨h.trans_le (min_le_left _ _), hp⟩
  · rintro ⟨h, hp⟩
    refine ⟨hp.two_le, lt_min h ?_, hp⟩
    by_contra! hn'
    have he : p = 65536 := by omega
    subst p
    exact (Nat.not_prime_of_dvd_of_ne (show 2 ∣ (65536 : ℕ) from ⟨32768, rfl⟩)
      (by decide) (by decide)) hp

private theorem reciprocal_round {p : ℕ} (hp : 0 < p) :
    ((seedScale / p : ℕ) : ℝ) ≤ (seedScale : ℝ) * (p : ℝ)⁻¹ ∧
      (seedScale : ℝ) * (p : ℝ)⁻¹ ≤ ((seedScale / p : ℕ) : ℝ) + 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← div_eq_mul_inv, le_div_iff₀ hp', div_le_iff₀ hp']
  constructor
  · exact_mod_cast Nat.div_mul_le_self seedScale p
  · have h := Nat.lt_div_mul_add (a := seedScale) hp
    exact_mod_cast (show seedScale ≤ (seedScale / p + 1) * p by rw [Nat.add_mul, Nat.one_mul]; omega)

private theorem seedFloor_bounds {n : ℕ} (hn : n ≤ 65536) :
    (seedFloor n : ℝ) ≤ (seedScale : ℝ) * primeH n ∧
      (seedScale : ℝ) * primeH n ≤ (seedFloor n : ℝ) + (n + 1 : ℕ) := by
  have hnd : (seedPrimes n).Nodup := Capacity.nodup_primeList _ _
  have ht := List.sum_toFinset (fun p => seedScale / p) hnd
  rw [seedPrimes_eq hn] at ht
  have he : (seedFloor n : ℝ) = ∑ p ∈ primesLE n, ((seedScale / p : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, ht, seedFloor]
  have hp (p : ℕ) (h : p ∈ primesLE n) : 0 < p := (mem_filter.mp h).2.pos
  rw [he, primeH, Nat.floor_natCast, mul_sum]
  refine ⟨sum_le_sum fun p h => (reciprocal_round (hp p h)).1, ?_⟩
  calc
    _ ≤ ∑ p ∈ primesLE n, (((seedScale / p : ℕ) : ℝ) + 1) :=
      sum_le_sum fun p h => (reciprocal_round (hp p h)).2
    _ = (∑ p ∈ primesLE n, ((seedScale / p : ℕ) : ℝ)) + (primesLE n).card := by
      simp [sum_add_distrib]
    _ ≤ _ := by
      gcongr
      exact_mod_cast (show (primesLE n).card ≤ n+1 by
        simpa [primesLE] using card_filter_le (s := range (n+1)) (p := Nat.Prime))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem seedFloor_center : seedFloor 65536 = 3003702763599002 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem seedFloor_reference : seedFloor 60000 = 2994996599809844 := by
  decide +kernel

private theorem strict_eq_through_next (n : ℕ) :
    Greaves.primesBelow ((n : ℝ) + 1) = Legendre.Rough.through n := by
  ext p
  simp only [Greaves.primesBelow, Greaves.mem_primesIn, Legendre.Rough.through,
    mem_filter, mem_Ioc, Nat.cast_nonneg, true_and]
  have hp : (p : ℝ) < (n : ℝ) + 1 ↔ p ≤ n := by exact_mod_cast Nat.lt_succ_iff
  rw [hp]
  exact ⟨fun ⟨hp, hn⟩ => ⟨⟨hp.pos, hn⟩, hp⟩, fun ⟨⟨_, hn⟩, hp⟩ => ⟨hp, hn⟩⟩

private theorem primeH_eq_sum (n : ℕ) :
    primeH (n : ℝ) = ∑ p ∈ Legendre.Rough.through n, 1 / (p : ℝ) := by
  have he : primesLE n = Legendre.Rough.through n := by
    ext p
    simp only [primesLE, Legendre.Rough.through, mem_filter, mem_Ioc, mem_range, Nat.lt_succ_iff]
    exact ⟨fun ⟨hn, hp⟩ => ⟨⟨hp.pos, hn⟩, hp⟩, fun ⟨⟨_, hn⟩, hp⟩ => ⟨hn, hp⟩⟩
  simp only [primeH, Nat.floor_natCast, he, one_div]

private theorem half_oddDensity_eq_product {n : ℕ} (hn : 2 ≤ n) :
    oddDensity ((n : ℝ) + 1) / 2 = (Legendre.Rough.density (Legendre.Rough.through n) : ℝ) := by
  let S := (Legendre.Rough.through n).filter (fun p => 3 ≤ p)
  have hS : Legendre.Rough.through n = insert 2 S := by
    ext p
    simp only [S, Legendre.Rough.through, mem_insert, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨_, hpN⟩, hp⟩
      rcases eq_or_ne p 2 with rfl | hne
      · exact Or.inl rfl
      · have hp2 := hp.two_le
        exact Or.inr ⟨⟨⟨hp.pos, hpN⟩, hp⟩, by omega⟩
    · rintro (rfl | ⟨hp, _⟩)
      · exact ⟨⟨by decide, hn⟩, Nat.prime_two⟩
      · exact hp
  have hnot : 2 ∉ S := fun h => (by decide : ¬ 3 ≤ 2) (mem_filter.mp h).2
  unfold oddDensity Legendre.Rough.density
  rw [strict_eq_through_next]
  have hR : ((∏ p ∈ Legendre.Rough.through n, (1 - 1 / (p : ℚ)) : ℚ) : ℝ) =
      (1 - 1 / 2) * ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    rw [hS, prod_insert hnot]
    push_cast
    ring
  rw [hR]
  simp only [S]
  ring

private theorem mertensCenter_prefix {n : ℕ} (hn : 2 ≤ n) :
    mertensCenter = eulerMascheroniConstant +
      log (Legendre.Rough.density (Legendre.Rough.through n) : ℝ) + primeH (n : ℝ) -
        correctionTail ((n : ℝ) + 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hz : (2 : ℝ) < (n : ℝ) + 1 := by linarith
  have hd : 0 < (Legendre.Rough.density (Legendre.Rough.through n) : ℝ) := by
    apply Rat.cast_pos.mpr
    exact Legendre.Rough.density_pos fun _ h => (mem_filter.mp h).2
  have h := log_oddDensity_centered hz
  have he : oddDensity ((n : ℝ) + 1) * log ((n : ℝ) + 1) / 2 =
      (Legendre.Rough.density (Legendre.Rough.through n) : ℝ) * log ((n : ℝ) + 1) := by
    rw [← half_oddDensity_eq_product hn]
    ring
  rw [he, log_mul hd.ne' (log_pos (by linarith)).ne', centeredReciprocal, strict_eq_through_next] at h
  rw [primeH_eq_sum]
  simp only [one_div] at h ⊢
  linarith only [h]

private def gammaLo : ℚ := (Primes.logBaseBounds (178104/100000) 10).1
private def gammaHi : ℚ := (Primes.logBaseBounds (178110/100000) 10).2

private theorem gamma_enclosure :
    (gammaLo : ℝ) ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ (gammaHi : ℝ) := by
  have hlo := (Primes.logBaseBounds_correct (178104/100000) (by norm_num) 10).1
  have hhi := (Primes.logBaseBounds_correct (178110/100000) (by norm_num) 10).2
  have h := Primes.exp_euler_bounds
  constructor
  · refine hlo.trans ((log_le_iff_le_exp (by norm_num)).mpr ?_)
    simpa using h.1
  · refine ((le_log_iff_exp_le (by norm_num)).mpr ?_).trans hhi
    simpa using h.2

private def logInverseBounds (d : ℚ) : ℚ × ℚ :=
  let v := Primes.scaledLogBounds 4 10 ((1/d)/16)
  (-v.2, -v.1)

private theorem logInverseBounds_correct (d : ℚ) (hy : 1 ≤ (1/d)/16) :
    ((logInverseBounds d).1 : ℝ) ≤ log (d : ℝ) ∧
      log (d : ℝ) ≤ ((logInverseBounds d).2 : ℝ) := by
  have h := Primes.scaledLogBounds_correct 4 10 ((1/d)/16) hy
  have he : (2:ℝ)^4 * (((1/d)/16 : ℚ) : ℝ) = (d : ℝ)⁻¹ := by
    push_cast
    norm_num
    ring
  rw [he, log_inv] at h
  unfold logInverseBounds
  push_cast
  constructor <;> linarith [h.1, h.2]

private def productLo : ℚ := (logInverseBounds (5061325/100000000)).1
private def productHi : ℚ := (logInverseBounds (5061326/100000000)).2

private theorem product_enclosure :
    (productLo : ℝ) ≤ log (Legendre.Rough.density (Legendre.Rough.through 65536) : ℝ) ∧
      log (Legendre.Rough.density (Legendre.Rough.through 65536) : ℝ) ≤ (productHi : ℝ) := by
  have hlo := (logInverseBounds_correct (5061325/100000000) (by norm_num)).1
  have hhi := (logInverseBounds_correct (5061326/100000000) (by norm_num)).2
  obtain ⟨hl, hu⟩ := Legendre.ExplicitMertens.density_anchor
  have hdl := (Rat.cast_le (K := ℝ)).mpr hl
  have hdu := (Rat.cast_le (K := ℝ)).mpr hu
  have hpos : (0 : ℝ) < ((5061325/100000000 : ℚ) : ℝ) := by norm_num
  exact ⟨hlo.trans (log_le_log hpos hdl), (log_le_log (hpos.trans_le hdl) hdu).trans hhi⟩

private theorem seedFloor_center_bounds :
    (3003702763599002 / 1125899906842624 : ℝ) ≤ primeH 65536 ∧
      primeH 65536 ≤ (3003702763599002 + 65537) / 1125899906842624 := by
  have h := seedFloor_bounds (n := 65536) le_rfl
  rw [seedFloor_center] at h
  norm_num [seedScale] at h
  constructor
  · apply (div_le_iff₀ (by norm_num)).mpr
    linarith [h.1]
  · apply (le_div_iff₀ (by norm_num)).mpr
    linarith [h.2]

/-- An enclosure of the same center used in the exact odd-product identity. -/
theorem mertensCenter_enclosure : (0.2614718 : ℝ) ≤ mertensCenter ∧
    mertensCenter ≤ (0.2615136 : ℝ) := by
  have hlo : (0.2614718 : ℚ) ≤ gammaLo + productLo +
      (3003702763599002 / 1125899906842624) - 1 / 131072 := by decide +kernel
  have hhi : gammaHi + productHi + (3003702763599002 + 65537) / 1125899906842624 ≤
      (0.2615136 : ℚ) := by decide +kernel
  have hrlo := (Rat.cast_le (K := ℝ)).mpr hlo
  have hrhi := (Rat.cast_le (K := ℝ)).mpr hhi
  push_cast at hrlo hrhi
  have he := mertensCenter_prefix (n := 65536) (by decide)
  norm_num at he
  have ht := correctionTail_bounds (z := 65537) (by norm_num)
  norm_num at ht
  have hG := gamma_enclosure
  have hP := product_enclosure
  have hH := seedFloor_center_bounds
  constructor <;> linarith only [hrlo, hrhi, he, ht.1, ht.2, hG.1, hG.2, hP.1, hP.2, hH.1, hH.2]

private def referenceLog : ℚ × ℚ := Primes.scaledLogBounds 15 10 (60001/32768)

private def referenceLogLog : ℚ × ℚ :=
  ((Primes.scaledLogBounds 3 10 (referenceLog.1/8)).1,
    (Primes.scaledLogBounds 3 10 (referenceLog.2/8)).2)

private theorem referenceLogLog_correct :
    ((referenceLogLog.1 : ℚ) : ℝ) ≤ log (log 60001) ∧
      log (log 60001) ≤ ((referenceLogLog.2 : ℚ) : ℝ) := by
  have h := Primes.scaledLogBounds_correct 15 10 (60001/32768) (by norm_num)
  change ((referenceLog.1 : ℚ) : ℝ) ≤ log (2^15 * (((60001/32768 : ℚ)) : ℝ)) ∧
    log (2^15 * (((60001/32768 : ℚ)) : ℝ)) ≤ ((referenceLog.2 : ℚ) : ℝ) at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat, show
    (2:ℝ)^15 * (60001/32768) = 60001 by norm_num] at h
  have hlo := (Primes.scaledLogBounds_correct 3 10 (referenceLog.1/8) (by decide +kernel)).1
  have hhi := (Primes.scaledLogBounds_correct 3 10 (referenceLog.2/8) (by decide +kernel)).2
  have hpositive : (0 : ℝ) < (referenceLog.1 : ℚ) := by
    exact_mod_cast (show (0 : ℚ) < referenceLog.1 by decide +kernel)
  push_cast at hlo hhi
  rw [show (2:ℝ)^3 * ((referenceLog.1 : ℝ)/8) = (referenceLog.1 : ℝ) by ring] at hlo
  rw [show (2:ℝ)^3 * ((referenceLog.2 : ℝ)/8) = (referenceLog.2 : ℝ) by ring] at hhi
  exact ⟨hlo.trans (log_le_log hpositive h.1),
    (log_le_log (hpositive.trans_le h.1) h.2).trans hhi⟩

/-- Centered error at the reference point for the small-endpoint suffix table. -/
theorem centeredReciprocal_reference :
    |centeredReciprocal 60001| ≤ 1 / (11 : ℝ)^3 := by
  have hlo : -(1 / 11^3 : ℚ) ≤
      2994996599809844 / 1125899906842624 - referenceLogLog.2 - 0.2615136 := by decide +kernel
  have hhi : (2994996599809844 + 60001) / 1125899906842624 -
      referenceLogLog.1 - 0.2614718 ≤ (1 / 11^3 : ℚ) := by decide +kernel
  have hl := (Rat.cast_le (K := ℝ)).mpr hlo
  have hu := (Rat.cast_le (K := ℝ)).mpr hhi
  push_cast at hl hu
  have h := seedFloor_bounds (n := 60000) (by decide)
  rw [seedFloor_reference] at h
  norm_num [seedScale] at h
  have he : Greaves.primesBelow 60001 = Legendre.Rough.through 60000 := by
    have h := strict_eq_through_next 60000
    norm_num at h
    exact h
  unfold centeredReciprocal
  simp only [← one_div]
  rw [he, ← primeH_eq_sum]
  have hM := mertensCenter_enclosure
  have hh := referenceLogLog_correct
  rw [abs_le]
  constructor <;> linarith only [hl, hu, h.1, h.2, hM.1, hM.2, hh.1, hh.2]

end Legendre.P2.Tree
