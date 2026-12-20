import Legendre.P2.Moment.Restricted
import Legendre.P2.Selberg.ClassMass
import Legendre.P2.Ledger.Mertens

/-! Lower class masses from the 210-wheel count and a union bound for square divisors. -/

namespace Legendre.P2.Moment

open Finset Selberg Real
noncomputable section

private def allCofactors (Y : ℝ) : Finset ℕ :=
  (range ⌈Y⌉₊).filter (·.Coprime 210)

private abbrev c210 (n : ℕ) : ℕ := Nat.count (fun k => k.Coprime 210) n
private abbrev t210 (n : ℕ) : ℕ := ∑ k ∈ range n, if k.Coprime 210 then k else 0

/-- The same integer Abel identity as in `Selberg.ClassMass`, now used with
the opposite endpoint inequalities. -/
private theorem t210_abel (N : ℕ) :
    t210 (N + 1) + ∑ k ∈ range N, c210 (k + 1) = N * c210 (N + 1) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have ht : t210 (N + 1 + 1) = t210 (N + 1) + if (N + 1).Coprime 210 then N + 1 else 0 :=
      sum_range_succ _ _
    have hc : c210 (N + 1 + 1) = c210 (N + 1) + if (N + 1).Coprime 210 then 1 else 0 :=
      Nat.count_succ _ _
    rw [ht, hc, sum_range_succ]
    by_cases h : (N + 1).Coprime 210
    · rw [ite_eq_left h, ite_eq_left h]
      nlinarith [ih]
    · rw [ite_eq_right h, ite_eq_right h]
      nlinarith [ih]

private theorem t210_ge (N : ℕ) : 4 * N^2 ≤ 35 * t210 (N + 1) + 94 * N := by
  have h1 := t210_abel N
  have h2 : N * (8 * N + 8) ≤ N * (35 * c210 (N + 1) + 53) :=
    Nat.mul_le_mul_left N (by have := c210_ge (N + 1); omega)
  have h3 : 35 * ∑ k ∈ range N, c210 (k + 1) ≤ 8 * ∑ k ∈ range N, (k + 1) + 45 * N := by
    rw [mul_sum, mul_sum]
    calc
      _ ≤ ∑ k ∈ range N, (8 * (k+1) + 45) := sum_le_sum fun k _ => c210_le (k+1)
      _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, Nat.mul_comm N 45]
  have g : (∑ k ∈ range N, (k + 1)) * 2 = N * (N + 1) := by
    clear h1 h2 h3
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, add_mul, ih]; ring
  nlinarith [h1, h2, h3, g]

private theorem allCofactors_mass_ge {Y : ℝ} (hY : 0 ≤ Y) :
    4/35 * Y^2 - 106/35 * Y ≤ ∑ k ∈ allCofactors Y, (k : ℝ) := by
  unfold allCofactors
  rw [sum_filter]
  have he : (∑ k ∈ range ⌈Y⌉₊, if k.Coprime 210 then (k : ℝ) else 0) = (t210 ⌈Y⌉₊ : ℝ) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [he]
  rcases Nat.eq_zero_or_pos ⌈Y⌉₊ with hz | hp
  · have h0 := Nat.le_ceil Y
    rw [hz, Nat.cast_zero] at h0
    have hzero : Y = 0 := le_antisymm h0 hY
    rw [hz, hzero]
    norm_num [t210]
  · let N := ⌈Y⌉₊ - 1
    have hN : N+1 = ⌈Y⌉₊ := Nat.sub_add_cancel hp
    have hl : (N : ℝ) ≤ Y := by
      have hh := Nat.ceil_lt_add_one hY
      have hnc : (N : ℝ) + 1 = ⌈Y⌉₊ := by exact_mod_cast hN
      linarith
    have hu : Y ≤ (N : ℝ)+1 := by
      have hnc : (N : ℝ) + 1 = ⌈Y⌉₊ := by exact_mod_cast hN
      rw [hnc]
      exact Nat.le_ceil Y
    have hq : 4*(N : ℝ)^2 ≤ 35*t210 ⌈Y⌉₊ + 94*(N : ℝ) := by
      exact_mod_cast hN ▸ t210_ge N
    have hprod := mul_le_mul (show Y-(N : ℝ) ≤ 1 by linarith) (show Y+N ≤ 2*Y by linarith)
      (show 0 ≤ Y+N by positivity) (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith only [hq, hprod, hl, hY]

private theorem allCofactors_mass_le {Y : ℝ} (hY : 0 ≤ Y) :
    (∑ k ∈ allCofactors Y, (k : ℝ)) ≤ 4/35 * Y^2 + 106/35 * Y := by
  have h := count210_one hY
  unfold allCofactors
  norm_num at h
  linarith

private theorem label_le_ampProd {k : ℕ} (hk : Squarefree k) :
    (k : ℝ) ≤ ampProd 1 k := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hk, Nat.cast_prod]
  unfold ampProd
  refine prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) (fun p hp => ?_)
  have hp' := Nat.prime_of_mem_primeFactors hp
  have h₁ : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
  unfold amp
  rw [le_div_iff₀ (by linarith)]
  norm_num
  nlinarith

private def badPrimes (Y : ℝ) : Finset ℕ :=
  (Nat.primesBelow ⌈√Y⌉₊).filter (7 < ·)

private theorem multiples_sum (Y : ℝ) {p : ℕ} (hp : p.Prime) :
    (∑ k ∈ allCofactors Y with p*p ∣ k, (k : ℝ)) ≤
      (p : ℝ)^2 * ∑ u ∈ allCofactors (Y/(p : ℝ)^2), (u : ℝ) := by
  let S := (allCofactors (Y/(p : ℝ)^2)).image (fun u : ℕ => p*p*u)
  have hsub : (allCofactors Y).filter (p*p ∣ ·) ⊆ S := by
    intro k hk
    obtain ⟨hkU, hkdiv⟩ := mem_filter.mp hk
    obtain ⟨hkR, hc⟩ := mem_filter.mp hkU
    obtain ⟨u, rfl⟩ := hkdiv
    have hpp : (0 : ℝ) < (p : ℝ)^2 := sq_pos_of_pos (by exact_mod_cast hp.pos)
    have hh : ((p*p*u : ℕ) : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hkR)
    refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr ?_), ?_⟩, rfl⟩
    · rw [lt_div_iff₀ hpp, mul_comm]
      push_cast at hh
      simpa [pow_two] using hh
    · exact hc.coprime_dvd_left (dvd_mul_left _ _)
  refine (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => Nat.cast_nonneg k).trans_eq ?_
  unfold S
  have hm : 0 < p*p := Nat.mul_pos hp.pos hp.pos
  rw [sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm h), mul_sum]
  exact sum_congr rfl fun u _ => by push_cast; ring

private theorem square_loss_le {Y : ℝ} (hY : 0 < Y) :
    (∑ k ∈ allCofactors Y with ¬ Squarefree k, (k : ℝ)) ≤
       4/35 * Y^2 / 7 + 106/35 * Y * √Y := by
  let P := badPrimes Y
  have hbad : ∀ k ∈ allCofactors Y, ¬ Squarefree k → ∃ p ∈ P, p*p ∣ k := by
    intro k hk hsq
    obtain ⟨hkR, hc⟩ := mem_filter.mp hk
    have hb : ¬ ∀ p, p.Prime → ¬ p*p ∣ k :=
      fun h => hsq (Nat.squarefree_iff_prime_squarefree.mpr h)
    push Not at hb
    obtain ⟨p, hp, hpk⟩ := hb
    have hpp : p.Prime ∧ p*p ∣ k := ⟨hp, hpk⟩
    have hpdvd : p ∣ k := (dvd_mul_right p p).trans hpp.2
    have hp7 : 7 < p := by
      by_contra h
      have hd : ∀ p : Fin 8, p.val.Prime → p.val ∣ 210 := by decide +kernel
      exact Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, hpp.1, hpdvd, hd ⟨p, by omega⟩ hpp.1⟩ hc
    have hk₀ : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro e
      subst k
      norm_num at hc
    have hppY : (p : ℝ)^2 < Y := by
      have hle : (p : ℝ)*(p : ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd hk₀ hpp.2
      rw [pow_two]
      exact hle.trans_lt (Nat.lt_ceil.mp (mem_range.mp hkR))
    have hpl : (p : ℝ) < √Y := (sq_lt_sq₀ (Nat.cast_nonneg p) (sqrt_nonneg Y)).mp
      (by rwa [sq_sqrt hY.le])
    exact ⟨p, mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr hpl, hpp.1⟩, hp7⟩, hpp.2⟩
  have hcard : (P.card : ℝ) ≤ √Y := by
    have hsub : P ⊆ Ioo 0 ⌈√Y⌉₊ := fun p hp => mem_Ioo.mpr
      ⟨(Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2.pos, (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).1⟩
    apply (show (P.card : ℝ) ≤ (Ioo 0 ⌈√Y⌉₊).card by exact_mod_cast card_le_card hsub).trans
    rw [Nat.card_Ioo, Nat.sub_zero]
    have hpos : 1 ≤ ⌈√Y⌉₊ := Nat.ceil_pos.mpr (sqrt_pos.mpr hY)
    rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (sqrt_nonneg Y)]
  have hsum : (∑ p ∈ P, (1 : ℝ)/(p : ℝ)^2) ≤ 1/7 := by
    have hsub : P ⊆ Ioc 7 ⌈√Y⌉₊ := fun p hp => mem_Ioc.mpr
      ⟨(mem_filter.mp hp).2, (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).1.le⟩
    calc
      _ ≤ ∑ p ∈ Ioc 7 ⌈√Y⌉₊, (1 : ℝ)/(p : ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ Ioc 7 ⌈√Y⌉₊, (1 : ℝ)/((p : ℝ)*(p-1)) := by
        refine sum_le_sum fun p hp => ?_
        have hlarge := (mem_Ioc.mp hp).1
        have h₁ : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      _ ≤ _ := Legendre.P2.Ledger.tail_le 7 _ (by decide)
  calc
    _ ≤ ∑ k ∈ allCofactors Y, ∑ p ∈ P, if p*p ∣ k then (k : ℝ) else 0 := by
      rw [sum_filter]
      refine sum_le_sum fun k hk => ?_
      change (if ¬Squarefree k then (k : ℝ) else 0) ≤
        ∑ p ∈ P, if p*p ∣ k then (k : ℝ) else 0
      have hnonneg (p : ℕ) (_ : p ∈ P) : 0 ≤ (if p*p ∣ k then (k : ℝ) else 0) := by
        split_ifs
        · exact Nat.cast_nonneg k
        · exact le_rfl
      by_cases hs : Squarefree k
      · rw [ite_eq_right (show ¬¬ Squarefree k from fun h => h hs)]
        exact sum_nonneg hnonneg
      · rw [ite_eq_left hs]
        obtain ⟨p, hp, hd⟩ := hbad k hk hs
        have h : (if p*p ∣ k then (k : ℝ) else 0) ≤
            ∑ q ∈ P, if q*q ∣ k then (k : ℝ) else 0 :=
          single_le_sum hnonneg hp
        simpa only [ite_eq_left hd] using h
    _ = ∑ p ∈ P, ∑ k ∈ allCofactors Y with p*p ∣ k, (k : ℝ) := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ p ∈ P, (4/35 * Y^2 / (p : ℝ)^2 + 106/35 * Y) := by
      refine sum_le_sum fun p hp => ?_
      have hpp := (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2
      have hp₀ : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      refine (multiples_sum Y hpp).trans ?_
      refine (mul_le_mul_of_nonneg_left (allCofactors_mass_le
        (div_nonneg hY.le (sq_nonneg (p : ℝ)))) (sq_nonneg (p : ℝ))).trans_eq ?_
      field_simp [hp₀.ne']
    _ = (4/35 * Y^2) * (∑ p ∈ P, (1 : ℝ)/(p : ℝ)^2) +
        (P.card : ℝ) * (106/35 * Y) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun p _ => by rw [mul_one_div]
    _ ≤ _ := by
      have hrecip := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4/35*Y^2 by positivity)
      have hcount := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 106/35*Y by positivity)
      calc
        _ ≤ (4/35 * Y^2) * (1/7) + √Y * (106/35 * Y) := add_le_add hrecip hcount
        _ = _ := by ring

/-- Analytic lower cofactor mass following removal of all possible square factors. -/
theorem classMass_lower_tail {Y : ℝ} (hY : 0 < Y) :
    (3/7)*(8/35) - (106/35)*(1/Y+1/√Y) ≤ classMass 1 210 Y / Y^2 := by
  have hparts := sum_filter_add_sum_filter_not (allCofactors Y) Squarefree (fun k => (k : ℝ))
  have hgood : (allCofactors Y).filter Squarefree = fullCofactors Y := by
    ext k
    simp only [allCofactors, mem_filter, mem_range, Nat.lt_ceil, mem_fullCofactors_iff]
    tauto
  rw [hgood] at hparts
  have hmain := allCofactors_mass_ge hY.le
  have hbad := square_loss_le hY
  have hgood' : (∑ k ∈ fullCofactors Y, (k : ℝ)) ≤ classMass 1 210 Y :=
    sum_le_sum fun k hk => label_le_ampProd (mem_fullCofactors_iff.mp hk).2.1
  have hroot := sqrt_pos.mpr hY
  apply (le_div_iff₀ (sq_pos_of_pos hY)).mpr
  have hyinv : (1/Y) * Y^2 = Y := by
    rw [one_div, pow_two, ← mul_assoc, inv_mul_cancel₀ hY.ne', one_mul]
  have hsinv : (1/√Y) * Y^2 = Y * √Y := by
    rw [mul_comm, mul_one_div, div_eq_iff hroot.ne', mul_assoc, ← pow_two, sq_sqrt hY.le, pow_two]
  have he : ((3/7)*(8/35) - (106/35)*(1/Y+1/√Y)) * Y^2 =
      (3/7)*(8/35)*Y^2- (106/35)*Y*(1+√Y) := by
    calc
      _ = (3/7)*(8/35)*Y^2 - (106/35)*((1/Y)*Y^2 + (1/√Y)*Y^2) := by ring
      _ = _ := by rw [hyinv, hsinv]; ring
  rw [he]
  nlinarith only [hparts, hmain, hbad, hgood']

end
end Legendre.P2.Moment
