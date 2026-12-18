import Legendre.WheelCount

/-!
# A compressed base wheel

A difference of squares equal to 23 mod 24 forces the mean into 0 mod 12;
11 mod 24 forces it into 6 mod 12. Choose between the two progressions
according to the starting square. All surviving means now cost one slot per
twelve consecutive integers, and the first six means are excluded for free.
-/

namespace Legendre.LocalCutoff
open Finset Nat
open scoped Classical

private def phase (n : ℕ) := if n % 12 < 6 then 0 else 6
private def mark (n : ℕ) := if n % 12 < 6 then 23 else 11

set_option maxHeartbeats 800000 in
private theorem table24 : ∀ k d : Fin 24,
    ((k.val^2 ≡ 23 + d.val^2 [MOD 24]) → k.val % 12 = 0) ∧
    ((k.val^2 ≡ 11 + d.val^2 [MOD 24]) → k.val % 12 = 6) := by
  decide +kernel

private theorem slot24 {n k m : ℕ} (hm : m ≡ mark n [MOD 24]) (h : Fits 24 k m) :
    k % 12 = phase n := by
  obtain ⟨d,hd⟩ := h
  have hh := table24 ⟨k%24, Nat.mod_lt _ (by decide)⟩ ⟨d%24, Nat.mod_lt _ (by decide)⟩
  have he : (k%24)^2 ≡ mark n + (d%24)^2 [MOD 24] :=
    ((Nat.mod_modEq k 24).pow 2).trans (hd.trans (hm.add ((Nat.mod_modEq d 24).pow 2).symm))
  have hk : k % 24 % 12 = k % 12 := Nat.mod_mod_of_dvd _ (by decide)
  rw [← hk]
  unfold phase
  unfold mark at he
  split <;> rename_i hh'
  · rw [ite_eq_left hh'] at he
    exact hh.1 he
  · rw [ite_eq_right hh'] at he
    exact hh.2 he

def means24 (n s : ℕ) : Finset ℕ :=
  (Ioo n (n + (12*s+7))).filter (fun k => k % 12 = phase n)

private theorem means24_card (n s : ℕ) : (means24 n s).card ≤ s := by
  apply le_trans _ (le_of_eq (Finset.card_range s))
  apply Finset.card_le_card_of_injOn (fun k => (k-(n+7))/12)
  · intro k hk
    change k ∈ (Ioo n (n + (12*s+7))).filter (fun k => k % 12 = phase n) at hk
    obtain ⟨hkk,hr⟩ := Finset.mem_filter.mp hk
    obtain ⟨_,_⟩ := Finset.mem_Ioo.mp hkk
    apply Finset.mem_range.mpr
    dsimp
    unfold phase at hr
    split at hr <;> omega
  · intro k hk j hj he
    change k ∈ (Ioo n (n + (12*s+7))).filter (fun k => k % 12 = phase n) at hk
    change j ∈ (Ioo n (n + (12*s+7))).filter (fun k => k % 12 = phase n) at hj
    obtain ⟨hkk,hr⟩ := Finset.mem_filter.mp hk
    obtain ⟨hjj,hs⟩ := Finset.mem_filter.mp hj
    obtain ⟨_,_⟩ := Finset.mem_Ioo.mp hkk
    obtain ⟨_,_⟩ := Finset.mem_Ioo.mp hjj
    dsimp at he
    unfold phase at hr hs
    split at hr <;> split at hs <;> omega

/-- Reduced candidates, using one of two fixed base classes modulo 24. -/
noncomputable def selection24 (n : ℕ) (P : Finset ℕ) (s : ℕ) : Finset ℕ :=
  selected P (means24 n s) (n^2) 24 (mark n)

/-- At least half the wheel labels exclude the first `12*s+6` possible
factor means. Every remaining test starts at prime 5 or later. -/
theorem many_short_tests24 (n : ℕ) (P : Finset ℕ) (s : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p) (hW : 12 * (∏ p ∈ P, p) ≤ n)
    (hs : 2*s ≤ 2^P.card) :
    choices P ≤ 2 * (selection24 n P s).card ∧
    ∀ m ∈ selection24 n P s,
      n^2 < m ∧ m < (n+1)^2 ∧ m % 2 = 1 ∧ ¬3 ∣ m ∧ (∀ p ∈ P, ¬p ∣ m) ∧
      Clear n (n+(12*s+7)) m (insert 24 P) ∧
      (m.Prime ↔ ∀ p : ℕ, p.Prime → 3 < p → p ∉ P →
        p ≤ uniformCutoff n (12*s+7) → ¬p ∣ m) := by
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p.Coprime 24 := by
    intro p h
    obtain ⟨hp', hgt⟩ := hp p h
    have h2 := (Nat.coprime_primes hp' Nat.prime_two).mpr (by omega)
    have h3 := (Nat.coprime_primes hp' Nat.prime_three).mpr (by omega)
    exact ⟨hp', by omega, ((h2.mul_right h2).mul_right h2).mul_right h3⟩
  have hpos : 0 < (∏ p ∈ P, p) := Finset.prod_pos (fun p h => (hp p h).1.pos)
  have hn : 1 ≤ n := by omega
  constructor
  · exact wheel_majority _ _ _ _ _ (by decide) hP
      ((Nat.mul_le_mul_left 2 (means24_card n s)).trans hs)
  intro m hm
  obtain ⟨hi, hmark, hcop, hclear⟩ := Finset.mem_filter.mp hm
  obtain ⟨lo, hw⟩ := Finset.mem_Ioc.mp hi
  have hu : m < (n+1)^2 := by nlinarith
  have ho : m % 2 = 1 ∧ ¬3 ∣ m := by
    unfold Nat.ModEq mark at hmark
    split at hmark <;> omega
  have hgap : Clear n (n+(12*s+7)) m (insert 24 P) := by
    intro k hk
    by_cases h : Fits 24 k m
    · obtain ⟨q,hq,hbad⟩ := hclear k (mem_filter.mpr ⟨hk,slot24 hmark h⟩)
      exact ⟨q,mem_insert_of_mem hq,hbad⟩
    · exact ⟨24,mem_insert_self _ _,h⟩
  obtain ⟨hcut, hcn⟩ := cutoff_le_uniform (by omega : 0 < 12*s+7) hu
  refine ⟨lo, hu, ho.1, ho.2, hcop, hgap, ?_⟩
  constructor
  · intro hm' p hp' _ _ hle hd
    have := (Nat.prime_dvd_prime_iff_eq hp' hm').mp hd
    have := (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans_lt lo
    omega
  · intro h
    apply (prime_iff_cleared hn lo hu (by omega : n < n + (12*s+7)) hgap).mpr
    refine Or.inr ⟨ho.1, ?_⟩
    intro p hp' hle hd
    have hgt : 3 < p := by
      have := hp'.two_le
      have hne : p ≠ 2 := by
        intro he
        subst p
        have := Nat.mod_eq_zero_of_dvd hd
        omega
      have hne' : p ≠ 3 := by rintro rfl; exact ho.2 hd
      omega
    exact h p hp' hgt (fun hpin => hcop p hpin hd) (hle.trans hcut) hd

end Legendre.LocalCutoff
