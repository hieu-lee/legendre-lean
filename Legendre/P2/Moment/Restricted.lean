import Legendre.P2.Moment.Price
import Mathlib.Analysis.Complex.Exponential

/-!
# Removing the labels above a prime cap

For a radius at most the square of the cap, a removed label has a unique prime
at or above the cap. The remaining labels in its summand are automatically
smaller than that prime.
-/

namespace Legendre.P2.Moment

open Finset Selberg
noncomputable section

/-- Coprime class mass below a radius and a strict prime cap. -/
def cappedCofactorMass (Y C : ℝ) : ℝ :=
  ∑ u ∈ support Y C with u.Coprime 210, ampProd 1 u

/-- The primes at or above the cap and strictly below the radius. -/
def capPrimes (Y C : ℝ) : Finset ℕ :=
  (Nat.primesBelow ⌈Y⌉₊).filter fun p => C ≤ (p : ℝ)

theorem mem_capPrimes {p : ℕ} {Y C : ℝ} :
    p ∈ capPrimes Y C ↔ p.Prime ∧ C ≤ (p : ℝ) ∧ (p : ℝ) < Y := by
  unfold capPrimes
  simp only [mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]
  tauto

private theorem cap_prime_coprime {p : ℕ} (hp : p.Prime) (hp7 : (7 : ℝ) < p) :
    p.Coprime 210 := by
  rw [hp.coprime_iff_not_dvd]
  intro h
  have h₀ : 7 < p := by exact_mod_cast hp7
  have h₁ : p ∈ (210 : ℕ).primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero (by decide)).mpr ⟨hp, h⟩
  have h₂ : ∀ p ∈ (210 : ℕ).primeFactors, p ≤ 7 := by decide +kernel
  exact (not_le_of_gt h₀) (h₂ p h₁)

private theorem prime_unique_of_cap {k p q : ℕ} {Y C : ℝ} (hC : 0 ≤ C) (hY : Y ≤ C^2)
    (hk₀ : 0 < k) (hk : (k : ℝ) < Y)
    (hp : p.Prime) (hq : q.Prime) (hpC : C ≤ (p : ℝ)) (hqC : C ≤ (q : ℝ))
    (hpk : p ∣ k) (hqk : q ∣ k) : p = q := by
  by_contra hne
  have hdvd := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hpk hqk
  have hle : (p : ℝ)*q ≤ k := by exact_mod_cast Nat.le_of_dvd hk₀ hdvd
  have hCp : C*C ≤ (p : ℝ)*q := mul_le_mul hpC hqC hC (Nat.cast_nonneg p)
  exact (not_lt_of_ge (hCp.trans hle)) (hk.trans_le (by simpa [pow_two] using hY))

/-- Squarefree labels below the radius and coprime to 210. -/
def fullCofactors (Y : ℝ) : Finset ℕ :=
  (support Y Y).filter (·.Coprime 210)

theorem mem_fullCofactors_iff {i : ℕ} {Y : ℝ} :
    i ∈ fullCofactors Y ↔ (i : ℝ) < Y ∧ Squarefree i ∧ i.Coprime 210 := by
  unfold fullCofactors
  simp only [mem_filter, mem_support]
  constructor
  · tauto
  · rintro ⟨hi, hs, hc⟩
    refine ⟨⟨hi, hs, fun p hp => lt_of_le_of_lt ?_ hi⟩, hc⟩
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) (Nat.dvd_of_mem_primeFactors hp)

private def badCofactors (Y C : ℝ) : Finset ℕ :=
  (fullCofactors Y).filter fun k => ∃ p ∈ k.primeFactors, C ≤ (p : ℝ)

private theorem cap_removal_sum {Y C : ℝ} (hC : 7 < C) (hY : Y ≤ C^2) :
    (∑ k ∈ badCofactors Y C, ampProd 1 k) =
      ∑ p ∈ capPrimes Y C, ampProd 1 p * classMass 1 210 (Y/p) := by
  let S := (capPrimes Y C).sigma fun p => fullCofactors (Y/p)
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun z => z.1 * z.2
  have two (z : Σ _ : ℕ, ℕ) (hz : z ∈ S) :
      z.1.Prime ∧ C ≤ (z.1 : ℝ) ∧ (z.2 : ℝ) < Y/z.1 ∧ Squarefree z.2 ∧ z.2.Coprime 210 := by
    have ⟨h₁, h₂⟩ := mem_sigma.mp hz
    obtain ⟨hp, hpC, _⟩ := mem_capPrimes.mp h₁
    obtain ⟨hi, hcop⟩ := mem_filter.mp h₂
    have h := mem_support.mp hi
    exact ⟨hp, hpC, h.1, h.2.1, hcop⟩
  have hmul (z : Σ _ : ℕ, ℕ) (hz : z ∈ S) : (f z : ℝ) < Y := by
    obtain ⟨hp, _, hi, _, _⟩ := two z hz
    have hp₀ : (0 : ℝ) < z.1 := by exact_mod_cast hp.pos
    simpa [f, Nat.cast_mul, mul_comm] using (lt_div_iff₀ hp₀).mp hi
  have hcop (z : Σ _ : ℕ, ℕ) (hz : z ∈ S) : z.1.Coprime z.2 := by
    obtain ⟨hp, hpC, hi, hsq, _⟩ := two z hz
    have hp₀ : (0 : ℝ) < z.1 := by exact_mod_cast hp.pos
    have hp₂ : C^2 ≤ (z.1 : ℝ)^2 :=
      pow_le_pow_left₀ (by linarith) hpC 2
    have hil : z.2 < z.1 := by
      have : (z.2 : ℝ) < z.1 := by
        exact hi.trans_le ((div_le_iff₀ hp₀).mpr
          (by simpa [pow_two] using hY.trans hp₂))
      exact_mod_cast this
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact (Nat.not_le_of_gt hil) (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hd)
  have hinj : Set.InjOn f (S : Set _) := by
    intro z hz w hw heq
    obtain ⟨hp, hpC, _, hsqz, _⟩ := two z hz
    obtain ⟨hq, hqC, _, _, _⟩ := two w hw
    have hk₀ : 0 < f z := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hsqz.ne_zero)
    have hpz : z.1 ∣ f z := dvd_mul_right _ _
    have hqz : w.1 ∣ f z := heq.symm ▸ dvd_mul_right w.1 w.2
    have h₁ := prime_unique_of_cap (by linarith : 0 ≤ C) hY hk₀ (hmul z hz) hp hq hpC hqC hpz hqz
    have h₂ : z.2 = w.2 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa only [f, h₁] using heq)
    obtain ⟨p,u⟩ := z
    obtain ⟨q,v⟩ := w
    simp only at h₁ h₂
    subst q
    subst v
    rfl
  have himage : S.image f = badCofactors Y C := by
    ext k
    constructor
    · rintro hk
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
      obtain ⟨hp, hpC, _, hi, hi210⟩ := two z hz
      have hk' := hmul z hz
      have hsq : Squarefree (f z) := Nat.squarefree_mul_iff.mpr ⟨hcop z hz, hp.squarefree, hi⟩
      have hp210 := cap_prime_coprime hp (hC.trans_le hpC)
      have hf210 : (f z).Coprime 210 := Nat.coprime_mul_iff_left.mpr ⟨hp210, hi210⟩
      have hpos : 0 < f z := Nat.pos_of_ne_zero hsq.ne_zero
      have hk : f z ∈ support Y Y := mem_support.mpr ⟨hk', hsq, fun p h =>
        (show (p : ℝ) ≤ f z by exact_mod_cast Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors h)).trans_lt hk'⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hk, hf210⟩, z.1,
        (Nat.mem_primeFactors_of_ne_zero hsq.ne_zero).mpr ⟨hp, dvd_mul_right _ _⟩, hpC⟩
    · rintro hk
      obtain ⟨hkU, p, hp, hpC⟩ := mem_filter.mp hk
      obtain ⟨hkS, hk210⟩ := mem_filter.mp hkU
      obtain ⟨hkY, hsq, hpY⟩ := mem_support.mp hkS
      have hpp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨i, hi⟩ := Nat.dvd_of_mem_primeFactors hp
      have hpi : p*i = k := hi.symm
      have hisq : Squarefree i := hsq.squarefree_of_dvd (hpi ▸ dvd_mul_left i p)
      have hi210 : i.Coprime 210 := hk210.coprime_dvd_left (hpi ▸ dvd_mul_left i p)
      have hpr : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hiY : (i : ℝ) < Y/p := by
        rw [lt_div_iff₀ hpr, mul_comm]
        have h : (p : ℝ) * i = k := by exact_mod_cast hpi
        rwa [h]
      have hiS : i ∈ support (Y/p) (Y/p) := mem_support.mpr ⟨hiY, hisq, fun q h =>
        (show (q : ℝ) ≤ i by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hisq.ne_zero)
            (Nat.dvd_of_mem_primeFactors h)).trans_lt hiY⟩
      exact mem_image.mpr ⟨⟨p,i⟩, mem_sigma.mpr ⟨mem_capPrimes.mpr ⟨hpp, hpC, hpY p hp⟩,
        mem_filter.mpr ⟨hiS, hi210⟩⟩, hpi⟩
  rw [← himage, sum_image hinj]
  unfold classMass
  simp only [mul_sum]
  calc
    (∑ z ∈ S, ampProd 1 (f z)) = ∑ z ∈ S, ampProd 1 z.1 * ampProd 1 z.2 :=
      sum_congr rfl fun z hz => ampProd_mul 1 (hcop z hz)
    _ = _ :=
      sum_sigma (capPrimes Y C) (fun p => fullCofactors (Y/p))
        (fun z => ampProd 1 z.1 * ampProd 1 z.2)

/-- Exact mass removed by the cap, without overlap between different large primes. -/
theorem cappedCofactorMass_eq {Y C : ℝ} (hC : 7 < C) (hY : Y ≤ C^2) :
    cappedCofactorMass Y C =
      classMass 1 210 Y -
        ∑ p ∈ capPrimes Y C, ampProd 1 p * classMass 1 210 (Y/p) := by
  have he : (fullCofactors Y).filter
      (fun k => ¬ ∃ p : ℕ, p ∈ k.primeFactors ∧ C ≤ (p : ℝ)) =
        (support Y C).filter (·.Coprime 210) := by
    ext k
    simp only [fullCofactors, mem_filter, mem_support, not_exists, not_and, not_le]
    constructor
    · rintro ⟨⟨⟨hR, hsq, _⟩, hcop⟩, hc⟩
      exact ⟨⟨hR, hsq, hc⟩, hcop⟩
    · rintro ⟨⟨hR, hsq, hc⟩, hcop⟩
      refine ⟨⟨⟨hR, hsq, fun p hp => ?_⟩, hcop⟩, hc⟩
      apply lt_of_le_of_lt _ hR
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
  have hp := sum_filter_add_sum_filter_not (fullCofactors Y)
    (fun k => ∃ p : ℕ, p ∈ k.primeFactors ∧ C ≤ (p : ℝ)) (ampProd 1)
  rw [he] at hp
  change (∑ k ∈ badCofactors Y C, ampProd 1 k) + cappedCofactorMass Y C = classMass 1 210 Y at hp
  rw [cap_removal_sum hC hY] at hp
  linarith

/-- Normalized removal of a specified part of the cofactor support. -/
def removal (Y C : ℝ) (keep : ℕ → Prop) [DecidablePred keep] : ℝ :=
  ∑ p ∈ capPrimes Y C, ampProd 1 p *
    (∑ u ∈ fullCofactors (Y/p) with keep u, ampProd 1 u) / Y^2

/-- The two sides of a cofactor cutoff can be added because they have disjoint labels. -/
theorem removal_split (Y C : ℝ) (N : ℕ) :
    removal Y C (fun _ => True) =
      removal Y C (· ≤ N) + removal Y C (N < ·) := by
  unfold removal
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [filter_true]
  rw [← sum_filter_add_sum_filter_not (fullCofactors (Y/p)) (· ≤ N) (ampProd 1)]
  simp only [not_le, mul_add, add_div]

/-- Combine the all-cofactor deduction with the separate short and long
deductions. Only the latter two may be added. -/
theorem cappedCofactorMass_le_max {Y C U all short long : ℝ} (N : ℕ)
    (hC : 7 < C) (hY : Y ≤ C^2)
    (hU : classMass 1 210 Y / Y^2 ≤ U)
    (hall : all ≤ removal Y C (fun _ => True))
    (hshort : short ≤ removal Y C (· ≤ N)) (hlong : long ≤ removal Y C (N < ·)) :
    cappedCofactorMass Y C / Y^2 ≤ U - max all (short + long) := by
  have h := add_le_add hshort hlong
  rw [← removal_split] at h
  have hmax := max_le hall h
  unfold removal at hmax
  simp only [filter_true, fullCofactors] at hmax
  rw [cappedCofactorMass_eq hC hY, sub_div, sum_div]
  exact sub_le_sub hU hmax

/-- Translate the capped cofactor price to the actual class of the support. -/
theorem restricted_class_cap_le (D : Finset ℕ) {R C : ℝ} {s : ℕ}
    (hR : 0 < R) (hC : 7 < C) (hRC : R ≤ C^2) (hs : s ∣ 210)
    (hD : ∀ k ∈ D, k ∈ support R C) (N : ℕ) {U all short long : ℝ}
    (hU : classMass 1 210 (R/s) / (R/s)^2 ≤ U)
    (hall : all ≤ removal (R/s) C (fun _ => True))
    (hshort : short ≤ removal (R/s) C (· ≤ N)) (hlong : long ≤ removal (R/s) C (N < ·)) :
    supportClassMass D s ≤ R^2 * (ampProd 1 s / (s : ℝ)^2) * (U - max all (short + long)) := by
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast Nat.pos_of_dvd_of_pos hs (by decide : 0 < 210)
  have hs₀ : (0 : ℝ) < s := by linarith
  have hY : 0 < R/(s : ℝ) := div_pos hR hs₀
  have hYR := (div_le_self hR.le hs₁).trans hRC
  have hsub : supportClassMass D s ≤ ampProd 1 s * cappedCofactorMass (R/s) C :=
    supportClassMass_le_cofactor_sum D _ (fun k hk => support_squarefree k (hD k hk)) hs
      (fun k hk hc => cofactor_mem_of_class (hD k hk) hc)
  have h := (div_le_iff₀ (sq_pos_of_pos hY)).mp
    (cappedCofactorMass_le_max N hC hYR hU hall hshort hlong)
  refine hsub.trans ((mul_le_mul_of_nonneg_left h (ampProd_nonneg 1 s)).trans_eq ?_)
  field_simp [hs₀.ne']

/-- The slab exponents imply the geometric conditions needed for unique removal. -/
theorem restricted_geometry (r c l : ℚ) (hl : 0 < l)
    (hC : max c (r/2) * l > 14) (hCr : max c (r/2) < r) (hr : r ≤ 2 * max c (r/2)) :
    let C := Real.exp ((max c (r/2) * l : ℚ) : ℝ)
    let R := Real.exp ((r*l : ℚ) : ℝ)
    7 < C ∧ C < R ∧ R ≤ C^2 := by
  dsimp
  constructor
  · have h : (14 : ℝ) < ((max c (r/2) * l : ℚ) : ℝ) := by exact_mod_cast hC
    linarith [Real.add_one_le_exp (((max c (r/2) * l : ℚ) : ℝ))]
  · constructor
    · exact Real.exp_lt_exp.mpr (by exact_mod_cast mul_lt_mul_of_pos_right hCr hl)
    · rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hq : r*l ≤ 2 * (max c (r/2) * l) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hr hl.le
      have h := (Rat.cast_le (K := ℝ)).mpr hq
      norm_num only [Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat] at h ⊢
      exact h

end
end Legendre.P2.Moment
