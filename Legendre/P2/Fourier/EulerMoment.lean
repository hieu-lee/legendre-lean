import Legendre.P2.Fourier.SelbergShell
import Legendre.P2.Selberg.Shifts

/-! Selberg second moments from nonnegative divisor sums. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

def totientFactor (p : ℕ) : ℝ := ((p : ℝ)/(p-1))^2

def eulerMoment (P : Finset ℕ) (d : ℕ) : ℝ :=
  ∏ p ∈ P, if p ∣ d then totientFactor p else 1+(totientFactor p-1)/p

theorem totientFactor_one_le {p : ℕ} (hp : p.Prime) : 1 ≤ totientFactor p := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h := (one_le_div (sub_pos.mpr hp')).2 (sub_le_self (p : ℝ) zero_le_one)
  unfold totientFactor
  nlinarith [sq_nonneg ((p : ℝ)/(p-1)-1)]

private theorem totient_ratio_sq (d : ℕ) (hd : 0 < d) :
    ((d : ℝ)/(d.totient : ℝ))^2 = ∏ p ∈ d.primeFactors, totientFactor p := by
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp (p : ℕ) (hp : p ∈ d.primeFactors) : 0 < (p : ℝ)-1 :=
    sub_pos.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
  have hprod := Nat.totient_mul_prod_primeFactors d
  have hprod' : (d.totient : ℝ)*(∏ p ∈ d.primeFactors, (p : ℝ)) =
      (d : ℝ)*∏ p ∈ d.primeFactors, ((p : ℝ)-1) := by
    -- Cast subtraction prime by prime, where each prime is positive.
    have hc : ((∏ p ∈ d.primeFactors, (p-1) : ℕ) : ℝ) =
        ∏ p ∈ d.primeFactors, ((p : ℝ)-1) := by
      rw [Nat.cast_prod]
      refine prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    simpa only [Nat.cast_mul, Nat.cast_prod, hc] using congrArg (fun n : ℕ => (n : ℝ)) hprod
  have hn : (∏ p ∈ d.primeFactors, ((p : ℝ)-1)) ≠ 0 :=
    (prod_pos hp).ne'
  have he : (d : ℝ)/(d.totient : ℝ) =
      (∏ p ∈ d.primeFactors, (p : ℝ))/(∏ p ∈ d.primeFactors, ((p : ℝ)-1)) := by
    apply (div_eq_div_iff hφ.ne' hn).2
    linarith only [hprod', mul_comm (∏ p ∈ d.primeFactors, (p : ℝ)) (d.totient : ℝ)]
  rw [he, ← prod_div_distrib, ← prod_pow]
  rfl

private theorem card_divisible_le (S : Finset ℕ) {N : ℝ} (hN : 0 ≤ N) {d : ℕ} (hd : 0 < d)
    (hS : ∀ b ∈ S, 0 < b ∧ (b : ℝ) ≤ N) :
    (((S.filter (d ∣ ·)).card : ℕ) : ℝ) ≤ N/(d : ℝ) := by
  let M := ⌊N⌋₊
  have hs : S.filter (d ∣ ·) ⊆ (Ioc 0 M).filter (d ∣ ·) := by
    intro b hb
    obtain ⟨hbS, hdiv⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hS b hbS).1, (Nat.le_floor_iff hN).2 (hS b hbS).2⟩, hdiv⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)
  rw [Selberg.card_multiples _ _ _ (Nat.zero_le M), Nat.zero_div, Nat.sub_zero] at h
  refine h.trans ?_
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).2
  exact (by exact_mod_cast Nat.div_mul_le_self M d : (↑(M/d : ℕ) : ℝ)*d ≤ M).trans (Nat.floor_le hN)

private theorem prefix_totient_factor_le (P S : Finset ℕ) {N : ℝ}
    (hN : 0 ≤ N) (hp : ∀ p ∈ P, p.Prime)
    (hS : ∀ b ∈ S, 0 < b ∧ (b : ℝ) ≤ N ∧ b.primeFactors ⊆ P) :
    (∑ b ∈ S, ∏ p ∈ b.primeFactors, totientFactor p) ≤
      N * ∏ p ∈ P, (1+(totientFactor p-1)/p) := by
  classical
  let w (D : Finset ℕ) : ℝ := ∏ p ∈ D, (totientFactor p-1)
  let d (D : Finset ℕ) : ℕ := ∏ p ∈ D, p
  have hw {D : Finset ℕ} (hD : D ⊆ P) : 0 ≤ w D :=
    prod_nonneg fun p hp' => sub_nonneg.mpr (totientFactor_one_le (hp p (hD hp')))
  have hd {D : Finset ℕ} (hD : D ⊆ P) : 0 < d D :=
    prod_pos fun p hp' => (hp p (hD hp')).pos
  have hdiv {b : ℕ} {D : Finset ℕ} (hb : D ⊆ b.primeFactors) : d D ∣ b :=
    (prod_dvd_prod_of_subset _ _ _ hb).trans (Nat.prod_primeFactors_dvd b)
  have hexpand (b : ℕ) : (∏ p ∈ b.primeFactors, totientFactor p) =
      ∑ D ∈ b.primeFactors.powerset, w D := by
    simpa only [sub_add_cancel, prod_const_one, mul_one] using
      (prod_add (fun p => totientFactor p-1) (fun _ => (1 : ℝ)) b.primeFactors)
  have hterm (b : ℕ) (hb : b ∈ S) :
      (∑ D ∈ b.primeFactors.powerset, w D) ≤
        ∑ D ∈ P.powerset, if d D ∣ b then w D else 0 := by
    have hsub : b.primeFactors.powerset ⊆ P.powerset := powerset_mono.mpr (hS b hb).2.2
    calc
      _ = ∑ D ∈ b.primeFactors.powerset, if d D ∣ b then w D else 0 :=
        sum_congr rfl fun D hD => by simp [hdiv (mem_powerset.mp hD)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun D hD _ => by
        split
        · exact hw (mem_powerset.mp hD)
        · exact le_rfl
  calc
    _ ≤ ∑ b ∈ S, ∑ D ∈ P.powerset, if d D ∣ b then w D else 0 := by
      simp_rw [hexpand]
      exact sum_le_sum hterm
    _ = ∑ D ∈ P.powerset, w D * ((S.filter (d D ∣ ·)).card : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun D _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ D ∈ P.powerset, w D * (N/d D) := by
      refine sum_le_sum fun D hD => ?_
      exact mul_le_mul_of_nonneg_left (card_divisible_le S hN (hd (mem_powerset.mp hD))
        (fun b hb => ⟨(hS b hb).1, (hS b hb).2.1⟩)) (hw (mem_powerset.mp hD))
    _ = N * ∑ D ∈ P.powerset, w D / (d D : ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun D _ => by ring
    _ = _ := by
      congr 1
      calc
        _ = ∑ D ∈ P.powerset, ∏ p ∈ D, (totientFactor p-1)/p := by
          refine sum_congr rfl fun D _ => ?_
          dsimp only [w, d]
          rw [Nat.cast_prod, prod_div_distrib]
        _ = _ := by
          symm
          simpa only [add_comm (1 : ℝ), prod_const_one, mul_one] using
            (prod_add (fun p => (totientFactor p-1)/p) (fun _ => (1 : ℝ)) P)

/-- Prefix square mean of (db/arphi(db)) on the squarefree Selberg support.
Primes dividing (d) contribute exactly their full local factor. -/
theorem totient_moment_le (P S : Finset ℕ) {N : ℝ} (d : ℕ) (hN : 0 ≤ N)
    (hp : ∀ p ∈ P, p.Prime) (hd : d.primeFactors ⊆ P)
    (hS : ∀ b ∈ S, Squarefree (d*b) ∧ (b : ℝ) ≤ N ∧ (d*b).primeFactors ⊆ P) :
    ∑ b ∈ S, (((d*b : ℕ) : ℝ)/((d*b).totient : ℝ))^2 ≤ N * eulerMoment P d := by
  by_cases hd₀ : d = 0
  · have he : S = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨b, hb⟩
      exact (hS b hb).1.ne_zero (by simp [hd₀])
    rw [he, sum_empty]
    exact mul_nonneg hN (prod_nonneg fun p _ => by simp [hd₀, totientFactor]; positivity)
  let Q := P \ d.primeFactors
  let U := ∏ p ∈ d.primeFactors, totientFactor p
  have hU : 0 ≤ U := prod_nonneg fun p _ => sq_nonneg _
  have hdata (b : ℕ) (hb : b ∈ S) : 0 < b ∧ (b : ℝ) ≤ N ∧ b.primeFactors ⊆ Q := by
    obtain ⟨hsq, hB, hP⟩ := hS b hb
    have hb' := Nat.pos_of_ne_zero (Squarefree.of_mul_right hsq).ne_zero
    have hc := Nat.coprime_of_squarefree_mul hsq
    have hd' := Nat.pos_of_ne_zero (Squarefree.of_mul_left hsq).ne_zero
    refine ⟨hb', hB, fun p hp' => mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · exact hP (Nat.primeFactors_mono (dvd_mul_left b d) hsq.ne_zero hp')
    · exact fun hd' => (disjoint_left.mp hc.disjoint_primeFactors) hd' hp'
  have he : eulerMoment P d = U * ∏ p ∈ Q, (1+(totientFactor p-1)/p) := by
    unfold eulerMoment
    rw [← prod_sdiff hd (f := fun p => if p ∣ d then totientFactor p
      else 1+(totientFactor p-1)/p)]
    rw [mul_comm]
    congr 1
    · refine prod_congr rfl fun p hp' => ?_
      rw [ite_eq_left (Nat.dvd_of_mem_primeFactors hp')]
    · refine prod_congr rfl fun p hp' => ?_
      rw [ite_eq_right (fun h => (mem_sdiff.mp hp').2
        ((hp p (mem_sdiff.mp hp').1).mem_primeFactors h hd₀))]
  calc
    _ = U * ∑ b ∈ S, ∏ p ∈ b.primeFactors, totientFactor p := by
      rw [mul_sum]
      refine sum_congr rfl fun b hb => ?_
      have hsq := (hS b hb).1
      have hc := Nat.coprime_of_squarefree_mul hsq
      rw [totient_ratio_sq _ (Nat.pos_of_ne_zero hsq.ne_zero),
        Nat.primeFactors_mul (Squarefree.of_mul_left hsq).ne_zero
          (Squarefree.of_mul_right hsq).ne_zero, prod_union hc.disjoint_primeFactors]
    _ ≤ U * (N * ∏ p ∈ Q, (1+(totientFactor p-1)/p)) :=
      mul_le_mul_of_nonneg_left (prefix_totient_factor_le Q S hN
        (fun p hp' => hp p (mem_sdiff.mp hp').1) hdata) hU
    _ = _ := by rw [he]; ring

/-- The squared weight mass on either g,e shell. It also applies to the
individual q fibres of the merged outer shell. -/
theorem selberg_weight_moment_le (P S : Finset ℕ) {R z N : ℝ} (d j : ℕ)
    (hR : 1 < R) (hN : 0 ≤ N) (hp : ∀ p ∈ P, p.Prime) (hd : d.primeFactors ⊆ P)
    (hS : ∀ b ∈ S, d*b ∈ Selberg.support R z ∧ (b : ℝ) ≤ N ∧
      (d*b).primeFactors ⊆ P ∧ R ≤ ((d*b : ℕ) : ℝ)*(2 : ℝ)^(j+1)) :
    ∑ b ∈ S, Selberg.weight (Selberg.support R z) (d*b)^2 ≤
      (shellGram j / Selberg.gram (Selberg.support R z))^2 * N * eulerMoment P d := by
  let D := Selberg.support R z
  let G := Selberg.gram D
  let C := shellGram j / G
  have h (b : ℕ) (hb : b ∈ S) :
      Selberg.weight D (d*b)^2 ≤ C^2*(((d*b : ℕ) : ℝ)/((d*b).totient : ℝ))^2 := by
    have hd' := Nat.pos_of_ne_zero (Selberg.support_squarefree _ (hS b hb).1).ne_zero
    have habs := abs_weight_le_shell (z := z) hR hd' j (hS b hb).2.2.2
    change |Selberg.weight D (d*b)| ≤ _ at habs
    rw [← sq_abs (Selberg.weight D (d*b)), ← mul_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    convert habs using 1
    dsimp [C, G, D]
    ring
  calc
    _ ≤ ∑ b ∈ S, C^2*(((d*b : ℕ) : ℝ)/((d*b).totient : ℝ))^2 := sum_le_sum h
    _ = C^2 * ∑ b ∈ S, (((d*b : ℕ) : ℝ)/((d*b).totient : ℝ))^2 := by rw [mul_sum]
    _ ≤ C^2 * (N*eulerMoment P d) := mul_le_mul_of_nonneg_left
      (totient_moment_le P S d hN hp hd
        (fun b hb => ⟨Selberg.support_squarefree _ (hS b hb).1, (hS b hb).2.1, (hS b hb).2.2.1⟩))
      (sq_nonneg _)
    _ = _ := by dsimp [C, G, D]; ring

end
end Legendre.P2.Fourier
