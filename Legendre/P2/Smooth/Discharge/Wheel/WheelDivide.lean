-- Adapted from legendre-almost-primes (Apache-2.0),
-- lean/LegendreP2/Proofs/H25/FutureWheel37Sieve.lean,
-- commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- License and contributors: third_party/legendre-almost-primes/.
import Legendre.P2.Smooth.Discharge.Wheel.PackedScan

namespace Legendre.P2.Smooth.Wheel.PackedScan
open Finset

theorem wc_succ (W s B : ℕ) :
    wheelCount W s (B+1) = wheelCount W s B + (if (s+B).Coprime W then 1 else 0) := by
  unfold wheelCount
  rw [Finset.range_add_one, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · simp

theorem wc_mono (W s : ℕ) {a b : ℕ} (h : a ≤ b) : wheelCount W s a ≤ wheelCount W s b := by
  unfold wheelCount
  exact card_le_card (filter_subset_filter _ (range_mono h))

theorem wc_zero (W s : ℕ) : wheelCount W s 0 = 0 := by simp [wheelCount]

/-- Number of multiples of `p` below `s+B`, as a ceiling quotient. -/
def ceilq (p s B : ℕ) : ℕ := (s + B + (p-1)) / p

theorem ceilq_succ {p : ℕ} (hp : 0 < p) (s B : ℕ) :
    ceilq p s (B+1) = ceilq p s B + (if p ∣ s+B then 1 else 0) ∧
    (p ∣ s+B → p * ceilq p s B = s+B) := by
  unfold ceilq
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hsub : p'.succ - 1 = p' := rfl
  rw [hsub]
  change (s + (B+1) + p') / (p'+1) = (s + B + p') / (p'+1) + (if (p'+1) ∣ s+B then 1 else 0) ∧
    ((p'+1) ∣ s+B → (p'+1) * ((s + B + p') / (p'+1)) = s+B)
  have hx := Nat.mod_add_div (s+B) (p'+1)
  have hr := Nat.mod_lt (s+B) hp
  set y := (s+B)/(p'+1) with hy
  set r := (s+B)%(p'+1) with hr'
  have e1 : s + B + p' = (r + p') + (p'+1)*y := by omega
  have e2 : s + (B+1) + p' = (r + p' + 1) + (p'+1)*y := by omega
  rw [e1, e2, Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp]
  by_cases h : (p'+1) ∣ s+B
  · have hr0 : r = 0 := (Nat.dvd_iff_mod_eq_zero).mp h
    have a1 : (r + p')/(p'+1) = 0 := Nat.div_eq_of_lt (by omega)
    have a2 : (r + p' + 1)/(p'+1) = 1 := by rw [hr0]; simp
    rw [a1, a2, ite_eq_left h]
    refine ⟨by omega, fun _ => ?_⟩
    rw [Nat.zero_add]; omega
  · have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · exact absurd ((Nat.dvd_iff_mod_eq_zero).mpr h0) h
      · exact h0
    have a1 : (r + p')/(p'+1) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have a2 : (r + p' + 1)/(p'+1) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [a1, a2, ite_eq_right h]
    exact ⟨by omega, fun h' => absurd h' h⟩

theorem buchstab {W p : ℕ} (hp : p.Prime) (hW : Nat.Coprime p W) (s B : ℕ) :
    ceilq p s 0 ≤ ceilq p s B ∧
    wheelCount W s B = wheelCount (p*W) s B +
      wheelCount W (ceilq p s 0) (ceilq p s B - ceilq p s 0) := by
  induction B with
  | zero => simp [wc_zero]
  | succ B ih =>
    obtain ⟨hle, heq⟩ := ih
    obtain ⟨hstep, hmul⟩ := ceilq_succ hp.pos s B
    have cop : (s+B).Coprime (p*W) ↔ ¬ p ∣ s+B ∧ (s+B).Coprime W := by
      rw [Nat.coprime_mul_iff_right]
      exact and_congr_left' (Nat.coprime_comm.trans hp.coprime_iff_not_dvd)
    by_cases hd : p ∣ s+B
    · have hm := hmul hd
      simp only [hd, ite_true] at hstep
      refine ⟨by omega, ?_⟩
      have e : ceilq p s (B+1) - ceilq p s 0 = (ceilq p s B - ceilq p s 0) + 1 := by omega
      rw [wc_succ, wc_succ, e, wc_succ, heq]
      have e2 : ceilq p s 0 + (ceilq p s B - ceilq p s 0) = ceilq p s B := by omega
      have c1 : ¬ (s+B).Coprime (p*W) := fun h => (cop.mp h).1 hd
      have c2 : (ceilq p s B).Coprime W ↔ (s+B).Coprime W := by
        rw [← hm, Nat.coprime_mul_iff_left]
        exact ⟨fun h => ⟨hW, h⟩, fun h => h.2⟩
      rw [e2]
      simp only [c1, ite_false, c2]
      ring
    · simp only [hd, ite_false, Nat.add_zero] at hstep
      refine ⟨by omega, ?_⟩
      rw [wc_succ, wc_succ, hstep, heq]
      have c1 : (s+B).Coprime (p*W) ↔ (s+B).Coprime W := by
        rw [cop]; exact ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
      simp only [c1]
      ring

/-- Size of the divided window for a width `p*k+c`. -/
theorem ceilq_range {p : ℕ} (hp : 0 < p) (s k c : ℕ) (hc : c < p) :
    k ≤ ceilq p s (p*k+c) - ceilq p s 0 ∧
    ceilq p s (p*k+c) - ceilq p s 0 ≤ k + (if c = 0 then 0 else 1) := by
  unfold ceilq
  have e : s + (p*k+c) + (p-1) = (s + 0 + (p-1) + c) + p*k := by omega
  rw [e, Nat.add_mul_div_left _ _ hp]
  have h1 : (s + 0 + (p-1))/p ≤ (s + 0 + (p-1) + c)/p := Nat.div_le_div_right (by omega)
  have h2 : (s + 0 + (p-1) + c)/p ≤ (s + 0 + (p-1))/p + 1 := by
    rw [← Nat.add_div_right _ hp]
    exact Nat.div_le_div_right (by omega)
  by_cases h0 : c = 0
  · subst h0; simp
  · simp only [h0, ite_false]; omega


end Legendre.P2.Smooth.Wheel.PackedScan
