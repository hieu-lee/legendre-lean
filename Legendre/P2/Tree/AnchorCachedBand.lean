import Legendre.P2.Tree.AnchorBandSound
import Legendre.P2.Tree.AnchorCachedBandData
import Legendre.MertensAnchor

/-! Cached prime-list bands below 65536. These consume the existing
membership and distinctness proofs for the prime table. -/

namespace Legendre.P2.Tree.Anchor
open Finset

private theorem walkCached_spec {ps : List ℕ} (hp : ∀ p ∈ ps, 3 ≤ p)
    {x : ℝ} {v : ℕ × ℕ} (hv : (v.1 : ℝ) ≤ x ∧ x ≤ (v.2 : ℝ)) :
    ((walkCached ps v).1 : ℝ) ≤ x * (ps.map fun p : ℕ => 1 - 1 / (p : ℝ)).prod ∧
      x * (ps.map fun p : ℕ => 1 - 1 / (p : ℝ)).prod ≤ ((walkCached ps v).2 : ℝ) := by
  induction ps generalizing x v with
  | nil => simpa [walkCached] using hv
  | cons p ps ih =>
    have hp3 := hp p (by simp)
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hp0 : (0 : ℝ) < p := by linarith
    have hf : 0 ≤ 1 - 1 / (p : ℝ) :=
      sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith))
    have he (q : ℕ) : ((q * (p - 1) : ℕ) : ℝ) / (p : ℝ) =
        (q : ℝ) * (1 - 1 / (p : ℝ)) := by
      rw [Nat.cast_mul, mul_div_assoc, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one,
        sub_div, div_self hp0.ne']
    rcases v with ⟨lo, hi⟩
    have hlo := round_down (lo * (p - 1)) p (by omega)
    have hhi := round_up (hi * (p - 1)) p (by omega)
    rw [he lo] at hlo
    rw [he hi] at hhi
    have hl := hlo.trans (mul_le_mul_of_nonneg_right hv.1 hf)
    have hu := (mul_le_mul_of_nonneg_right hv.2 hf).trans hhi
    have ht := ih (x := x * (1 - 1 / (p : ℝ)))
      (v := (lo * (p - 1) / p, (hi * (p - 1) + (p - 1)) / p))
      (fun q hq => hp q (by simp [hq])) ⟨hl, hu⟩
    simpa only [walkCached, List.map_cons, List.prod_cons, mul_assoc] using ht

private theorem prefixProduct_eq_mul_cached {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hb : b + 1 ≤ 65536) :
    prefixProduct b = prefixProduct a *
      ((Capacity.primeList (a + 1) (b + 1)).map fun p : ℕ => 1 - 1 / (p : ℝ)).prod := by
  let S := (range (b + 1)).filter (fun p => p.Prime ∧ 3 ≤ p)
  let R := Capacity.primeList (a + 1) (b + 1)
  have hleft : S.filter (fun p => ¬a < p) =
      (range (a + 1)).filter (fun p => p.Prime ∧ 3 ≤ p) := by
    ext p
    simp only [S, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨_, hp, h3⟩, hpa⟩
      exact ⟨by omega, hp, h3⟩
    · rintro ⟨hpa, hp, h3⟩
      exact ⟨⟨by omega, hp, h3⟩, by omega⟩
  have hright : S.filter (a < ·) = R.toFinset := by
    ext p
    simp only [S, R, mem_filter, mem_range, List.mem_toFinset, Capacity.mem_primeList hb]
    constructor
    · rintro ⟨⟨hpb, hp, _⟩, hpa⟩
      exact ⟨by omega, hpb, hp⟩
    · rintro ⟨hpa, hpb, hp⟩
      exact ⟨⟨hpb, hp, by omega⟩, by omega⟩
  change ∏ p ∈ S, (1 - 1 / (p : ℝ)) = prefixProduct a *
    (R.map fun p : ℕ => 1 - 1 / (p : ℝ)).prod
  rw [← prod_filter_not_mul_prod_filter S (a < ·), hleft, hright,
    List.prod_toFinset _ (Capacity.nodup_primeList _ _), prefixProduct]

/-- The existing prime chunks transport an enclosure without a new primality walk. -/
theorem cachedBand_spec {a b : ℕ} {v : ℕ × ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hb : b + 1 ≤ 65536) (hv : Encloses a v) :
    Encloses b (cachedBand a b v) := by
  have hp : ∀ p ∈ Capacity.primeList (a + 1) (b + 1), 3 ≤ p := by
    intro p hp
    have h := (Capacity.mem_primeList hb).mp hp
    omega
  have h := walkCached_spec hp hv
  unfold Encloses cachedBand
  rw [prefixProduct_eq_mul_cached ha hab hb, ← mul_assoc]
  exact h

/-- Soundness of a chain of cached prime-list cells and their upper log quotes. -/
theorem checkCachedProductBand_spec {k a : ℕ} {ds : List ℕ} {seed w : ℕ × ℕ}
    (hka : 2^k ≤ a) (ha : 2 ≤ a) (hd : a + ds.sum + 1 ≤ 65536)
    (hv : Encloses a seed) (h : checkCachedProductBand k a seed ds = (w, true)) :
    Encloses (a + ds.sum) w ∧ ∀ z : ℝ, (a : ℝ) < z → z ≤ (a + ds.sum : ℕ) →
      Real.log z * oddDensity z ≤ 1.1266 := by
  induction ds generalizing a seed w with
  | nil =>
    simp only [checkCachedProductBand, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨by simpa using hv, fun z hz hz' => (not_lt_of_ge (by simpa using hz') hz).elim⟩
  | cons d ds ih =>
    have he : a + (d :: ds).sum = a+d+ds.sum := by simp [Nat.add_assoc]
    rw [he] at hd ⊢
    let r := checkCachedProductBand k (a+d) (cachedBand a (a+d) seed) ds
    change (r.1, decide (bandLogUpper k (a+d) * seed.2 * 10^4 ≤ 11266 * 10^9 * 10^15) &&
      r.2) = (w, true) at h
    simp only [Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hr₁, hc, hr₂⟩ := h
    have hab : a ≤ a+d := by omega
    have hstate := cachedBand_spec ha hab (by omega) hv
    have ht := ih (hka.trans hab) (ha.trans hab) hd hstate (Prod.ext hr₁ hr₂)
    refine ⟨ht.1, fun z hz hz' => ?_⟩
    rcases le_or_gt z ((a+d : ℕ) : ℝ) with hf | hh
    · exact productBand_window hka ha hab hv hc hz hf
    · exact ht.2 z hh hz'

private theorem seed_product_eq :
    prefixProduct 65536 =
      2 * (Legendre.Rough.density (Legendre.Rough.through 65536) : ℝ) := by
  let S := (range (65536 + 1)).filter (fun p => p.Prime ∧ 3 ≤ p)
  have he : Legendre.Rough.through 65536 = insert 2 S := by
    ext p
    simp only [S, Legendre.Rough.through, mem_filter, mem_Ioc, mem_insert, mem_range]
    constructor
    · rintro ⟨⟨hp0, hpN⟩, hp⟩
      have hp2 := hp.two_le
      rcases eq_or_ne p 2 with rfl | hn
      · exact Or.inl rfl
      · exact Or.inr ⟨by omega, hp, by omega⟩
    · rintro (rfl | ⟨hn, hp, h3⟩)
      · exact ⟨⟨by decide, by decide⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, by omega⟩, hp⟩
  have hnot : 2 ∉ S := fun h => (by decide : ¬ 3 ≤ 2) (mem_filter.mp h).2.2
  unfold prefixProduct Legendre.Rough.density
  rw [he, prod_insert hnot]
  push_cast
  ring

/-- The existing Mertens seed, with the factor at 2 removed. -/
theorem cached_seed : Encloses 65536 (101226500000000, 101226520000000) := by
  obtain ⟨hl, hu⟩ := Legendre.ExplicitMertens.density_anchor
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hl' hu'
  unfold Encloses
  rw [seed_product_eq]
  norm_num [scale]
  constructor <;> linarith only [hl', hu']

/-- The final unit interval at the cached cutoff. -/
theorem cached_last {z : ℝ} (hz : 65535 < z) (hhi : z ≤ 65536) :
    Real.log z * oddDensity z ≤ 1.1266 := by
  have hp : ¬(65536 : ℕ).Prime :=
    Nat.not_prime_of_dvd_of_ne (show 2 ∣ (65536 : ℕ) from ⟨32768, rfl⟩) (by decide) (by decide)
  have he : prefixProduct 65536 = prefixProduct 65535 := by
    rw [show (65536 : ℕ) = 65535 + 1 by decide, prefix_succ,
      ite_eq_right (fun h => hp h.1)]
  have hv : prefixProduct 65535 ≤ (0.10122652 : ℝ) := by
    have ht := cached_seed.2
    rw [he] at ht
    norm_num [scale] at ht
    linarith
  have hl : Real.log (65536 : ℝ) ≤ 11.0903549 := by
    rw [show (65536 : ℝ) = 2^16 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hpos : 0 ≤ Real.log (65536 : ℝ) := Real.log_nonneg (by norm_num)
  rw [oddDensity_eq_prefix (n := 65535) (by exact hz) (by norm_num; exact hhi)]
  calc
    _ ≤ Real.log (65536 : ℝ) * prefixProduct 65535 :=
      mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) hhi) (prefix_pos _).le
    _ ≤ 11.0903549 * 0.10122652 := mul_le_mul hl hv (prefix_pos _).le (by norm_num)
    _ ≤ _ := by norm_num

end Legendre.P2.Tree.Anchor
