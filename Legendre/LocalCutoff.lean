import Legendre.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# An exact, position-dependent sieve cutoff

For an odd composite `m = a*b` between consecutive squares, `a ≤ b`,
the mean `k = (a+b)/2` is an integer. It is at least `n+1`. Every
additional excluded mean lowers the upper bound on the smaller factor.
The quantity `1 + sqrt (B^2 - m - 1)` is the integer ceiling of the square
root of `B^2 - m` here, since the argument before subtracting one is positive.
-/

namespace Legendre.LocalCutoff
open Finset Nat

/-- Sieve cutoff after excluding all possible factor means below `B`. -/
def cutoff (B m : ℕ) : ℕ := B - (Nat.sqrt (B^2 - m - 1) + 1)

/-- A modular check at a single slot. The natural-number expression avoids
subtracting residues, which would otherwise require signed arithmetic. -/
def Fits (p k m : ℕ) : Prop := ∃ d : ℕ, k^2 ≡ m + d^2 [MOD p]

/-- Every mean strictly between `n` and `B` fails at some chosen modulus. -/
def Clear (n B m : ℕ) (P : Finset ℕ) : Prop :=
  ∀ k ∈ Ioo n B, ∃ p ∈ P, ¬ Fits p k m

/-- Bound the least factor of every odd composite in the window. -/
theorem minFac_le_cutoff {n B m : ℕ} {P : Finset ℕ}
    (hn : 1 ≤ n) (lo : n^2 < m) (hi : m < (n+1)^2)
    (odd : m % 2 = 1) (comp : ¬ m.Prime) (hB : n < B)
    (clear : Clear n B m P) :
    m.minFac ≤ cutoff B m := by
  let a := m.minFac
  have hm : 1 < m := (hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)).trans_lt lo
  have ha : 0 < a := (Nat.minFac_prime hm.ne').pos
  have hasq : a^2 ≤ m := Nat.minFac_sq_le_self (by omega) comp
  have han : a ≤ n := Nat.le_of_lt_succ (by
    by_contra ht
    exact hi.not_ge ((Nat.pow_le_pow_left (Nat.le_of_not_gt ht) 2).trans hasq))
  obtain ⟨b, hb⟩ : a ∣ m := Nat.minFac_dvd m
  have hab : a ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ ha
    simpa only [Nat.pow_two, hb] using hasq
  have hpar : a % 2 = 1 ∧ b % 2 = 1 := by
    rw [hb, Nat.mul_mod] at odd
    constructor
    · by_contra h
      rw [show a % 2 = 0 by omega, zero_mul] at odd
      omega
    · by_contra h
      rw [show b % 2 = 0 by omega, mul_zero] at odd
      omega
  obtain ⟨d, hd⟩ : ∃ d, b = a + 2*d := ⟨(b-a)/2, by omega⟩
  have heq : (a + d)^2 = m + d^2 := by rw [hb, hd]; ring
  have hk : n < a + d := by
    by_contra h
    have := Nat.pow_le_pow_left (Nat.le_of_not_gt h) 2
    omega
  have hkB : B ≤ a + d := by
    by_contra h
    obtain ⟨p, _, hp⟩ := clear _ (Finset.mem_Ioo.mpr ⟨hk, by omega⟩)
    exact hp ⟨d, by rw [heq]⟩
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (han.trans hB.le)
  have he' : e ≤ d := by omega
  have hsq : B^2 ≤ m + e^2 := by
    rw [he]
    nlinarith [Nat.mul_le_mul_left a he']
  have htop : m < B^2 := hi.trans_le (Nat.pow_le_pow_left hB 2)
  have hs : Nat.sqrt (B^2 - m - 1) < e := Nat.sqrt_lt'.mpr (by omega)
  change a ≤ B - (Nat.sqrt (B^2 - m - 1) + 1)
  omega

/-- Even after skipping means the new cutoff never exceeds the old one. -/
theorem cutoff_le {n B m : ℕ} (hi : m < (n+1)^2) (hB : n < B) :
    cutoff B m ≤ n := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hB
  have hsq : e^2 ≤ B^2 - m - 1 := by
    have hh : m + 1 + e^2 ≤ B^2 := by rw [he]; nlinarith
    omega
  unfold cutoff
  have := Nat.le_sqrt'.mpr hsq
  omega

/-- After local exclusions, testing only up to the displayed cutoff is exact.
The exceptional prime 2 remains explicit. -/
theorem prime_iff_cleared {n B m : ℕ} {P : Finset ℕ}
    (hn : 1 ≤ n) (lo : n^2 < m) (hi : m < (n+1)^2)
    (hB : n < B) (clear : Clear n B m P) :
    m.Prime ↔ m = 2 ∨ (m % 2 = 1 ∧
      ∀ p : ℕ, p.Prime → p ≤ cutoff B m → ¬ p ∣ m) := by
  have hm : n < m := (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans_lt lo
  constructor
  · intro hp
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inl h
    refine Or.inr ⟨h, ?_⟩
    intro p hpr hle hd
    have hpn := hle.trans (cutoff_le hi hB)
    have := (Nat.prime_dvd_prime_iff_eq hpr hp).mp hd
    omega
  · rintro (rfl | ⟨odd, h⟩)
    · exact Nat.prime_two
    by_contra hc
    exact h _ (Nat.minFac_prime (by omega))
      (minFac_le_cutoff hn lo hi odd hc hB clear) (Nat.minFac_dvd m)

/-- With no modular hypotheses, the first possible mean already sharpens
the cutoff for every positive square window. -/
theorem prime_iff_cutoff {n m : ℕ} (hn : 1 ≤ n) (lo : n^2 < m) (hi : m < (n+1)^2) :
    m.Prime ↔ m = 2 ∨ (m % 2 = 1 ∧
      ∀ p : ℕ, p.Prime → p ≤ cutoff (n+1) m → ¬ p ∣ m) := by
  apply prime_iff_cleared (P := ∅) hn lo hi (by omega)
  intro k hk
  obtain ⟨_, _⟩ := Finset.mem_Ioo.mp hk
  omega

private theorem half_square (p x : ℕ) (hp : 0 < p) :
    ∃ d : ℕ, d ≤ p/2 ∧ d^2 ≡ x^2 [MOD p] := by
  let r := x % p
  have hr : r < p := Nat.mod_lt _ hp
  have hm : r^2 ≡ x^2 [MOD p] := (Nat.mod_modEq x p).pow 2
  by_cases h : r ≤ p / 2
  · exact ⟨r, h, hm⟩
  let s := p - r
  have he : s + r = p := by unfold s; omega
  have hz : s + r ≡ 0 [MOD p] := by rw [he]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have h₁ := hz.mul_left s
  have h₂ := hz.mul_left r
  rw [Nat.mul_add, Nat.mul_zero, ← Nat.pow_two] at h₁
  rw [Nat.mul_add, Nat.mul_zero, Nat.mul_comm r s, ← Nat.pow_two, Nat.add_comm] at h₂
  have heq : s^2 ≡ r^2 [MOD p] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (h₁.trans h₂.symm)
  exact ⟨s, by omega, heq.trans hm⟩

private def residue (p k d : ℕ) := (k^2 + p - d^2 % p) % p

private theorem residue_eq {p k m d : ℕ} (hp : 0 < p) (hm : m < p)
    (he : k^2 ≡ m + d^2 [MOD p]) : residue p k d = m := by
  have hmod : residue p k d + d^2 ≡ k^2 [MOD p] := by
    refine ((Nat.mod_modEq _ p).add (Nat.mod_modEq (d^2) p).symm).trans ?_
    have hle : d^2 % p ≤ k^2 + p := by have := Nat.mod_lt (d^2) hp; omega
    rw [Nat.sub_add_cancel hle]
    exact Nat.add_mod_right _ _
  have hx : residue p k d ≡ m [MOD p] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hmod.trans he)
  exact hx.eq_of_lt_of_lt (Nat.mod_lt _ hp) hm

open scoped Classical in
/-- Each slot accepts at most half the nonzero residues, uniformly in the
mean. Pair opposite square roots, and remove the always-available residue 0. -/
theorem local_half (p k : ℕ) (hp : 0 < p) :
    ((Ico 1 p).filter (Fits p k)).card ≤ p/2 := by
  let D := range (p/2+1)
  let A := D.image (residue p k)
  have hzero : 0 ∈ A := by
    obtain ⟨d,hd,hm⟩ := half_square p k hp
    exact Finset.mem_image.mpr ⟨d, mem_range.mpr (by omega),
      residue_eq hp hp (by rw [zero_add]; exact hm.symm)⟩
  have hsub : (Ico 1 p).filter (Fits p k) ⊆ A.erase 0 := by
    intro m hm
    obtain ⟨hmem, ⟨d,hd⟩⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmi,hmp⟩ := Finset.mem_Ico.mp hmem
    obtain ⟨r,hr,hmod⟩ := half_square p d hp
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_image.mpr
      ⟨r, mem_range.mpr (by omega), residue_eq hp hmp (hd.trans (hmod.symm.add_left m))⟩⟩
  have hbound : A.card ≤ p/2 + 1 := Finset.card_image_le.trans (le_of_eq (card_range _))
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hzero] at this
  omega

open scoped Classical in
/-- Choose one nonzero local residue which halves a *common* set of means. -/
theorem halve_means (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (K : Finset ℕ) :
    ∃ b ∈ Ico 1 p, 2 * (K.filter (fun k => Fits p k b)).card ≤ K.card := by
  let A := Ico 1 p
  have hpos : A.Nonempty := ⟨1, mem_Ico.mpr ⟨le_rfl, hp.one_lt⟩⟩
  apply Finset.exists_le_of_sum_le hpos
  have he : (∑ b ∈ A, (K.filter (fun k => Fits p k b)).card) =
      ∑ k ∈ K, (A.filter (Fits p k)).card := by
    calc
      _ = ∑ b ∈ A, ∑ k ∈ K, if Fits p k b then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        simp only [Finset.sum_boole, Nat.cast_id]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Finset.sum_boole, Nat.cast_id]
  rw [← Finset.mul_sum, he, Finset.mul_sum]
  calc
    _ ≤ ∑ _k ∈ K, A.card := by
      apply Finset.sum_le_sum
      intro k _
      have h := local_half p k hp.pos
      have hh := hp.eq_two_or_odd.resolve_left hp2
      unfold A
      rw [Nat.card_Ico]
      omega
    _ = _ := by simp [Nat.mul_comm]


/-- Each new, coprime odd-prime slot halves the *remaining* means. The
initial residue class is retained, allowing additional independent filters. -/
theorem wheel_residue (P K : Finset ℕ) (M a : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p.Coprime M) (hK : K.card < 2 ^ P.card) :
    ∃ r : ℕ, ∀ m : ℕ, m ≡ r [MOD M * ∏ p ∈ P, p] →
      m ≡ a [MOD M] ∧ (∀ p ∈ P, ¬p ∣ m) ∧ (∀ k ∈ K, ∃ p ∈ P, ¬ Fits p k m) := by
  classical
  induction P using Finset.induction_on generalizing K with
  | empty =>
    have hke : K = ∅ := by
      simp only [Finset.card_empty, pow_zero] at hK
      exact Finset.card_eq_zero.mp (by omega)
    exact ⟨a, fun m hm => by simpa [hke] using hm⟩
  | @insert p P hpin ih =>
    obtain ⟨hprime, hodd, hcop⟩ := hp p (mem_insert_self _ _)
    have hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q.Coprime M :=
      fun q hq => hp q (mem_insert_of_mem hq)
    obtain ⟨b, hb, hhalf⟩ := halve_means p hprime hodd K
    let K' := K.filter (fun k => Fits p k b)
    have hK' : K'.card < 2 ^ P.card := by
      rw [Finset.card_insert_of_notMem hpin, pow_succ] at hK
      unfold K'
      omega
    obtain ⟨r, hr⟩ := ih K' hP hK'
    have hprod : p.Coprime (∏ q ∈ P, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hprime (hP q hq).1).mpr (by rintro rfl; contradiction)
    obtain ⟨t, htb, htr⟩ := Nat.chineseRemainder (hcop.mul_right hprod) b r
    refine ⟨t, ?_⟩
    intro m hm
    rw [Finset.prod_insert hpin, mul_left_comm M p] at hm
    have hmb := (Nat.ModEq.of_dvd (dvd_mul_right p _) hm).trans htb
    have hmr := (Nat.ModEq.of_dvd (dvd_mul_left _ p) hm).trans htr
    obtain ⟨hbase, hnz, hskip⟩ := hr m hmr
    refine ⟨hbase, ?_, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · intro hd
        obtain ⟨h₁, h₂⟩ := mem_Ico.mp hb
        have hzero := (hmb.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)).eq_of_lt_of_lt
          h₂ hprime.pos
        omega
      · exact hnz q hq
    · intro k hk
      by_cases h : Fits p k b
      · obtain ⟨q, hq, hn⟩ := hskip k (mem_filter.mpr ⟨hk, h⟩)
        exact ⟨q, mem_insert_of_mem hq, hn⟩
      · refine ⟨p, mem_insert_self _ _, ?_⟩
        rintro ⟨d,hd⟩
        exact h ⟨d, hd.trans (hmb.add_right _)⟩

private theorem next_congruent (N r M : ℕ) (hM : 0 < M) :
    ∃ m : ℕ, N < m ∧ m ≤ N + M ∧ m ≡ r [MOD M] := by
  let d := (r + M - (N+1) % M) % M
  have hd : d < M := Nat.mod_lt _ hM
  refine ⟨N+1+d, by omega, by omega, ?_⟩
  refine ((Nat.mod_modEq (N+1) M).symm.add (Nat.mod_modEq _ M)).trans ?_
  have hle : (N+1) % M ≤ r + M := by have := Nat.mod_lt (N+1) hM; omega
  rw [Nat.add_sub_of_le hle]
  exact Nat.add_mod_right _ _

/-- Unconditional local selection in *every* block of one wheel period. -/
theorem wheel_block (P K : Finset ℕ) (N M a : ℕ) (hM : 0 < M)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p.Coprime M) (hK : K.card < 2 ^ P.card) :
    ∃ m : ℕ, N < m ∧ m ≤ N + M * ∏ p ∈ P, p ∧
      m ≡ a [MOD M] ∧ (∀ p ∈ P, ¬p ∣ m) ∧ (∀ k ∈ K, ∃ p ∈ P, ¬ Fits p k m) := by
  obtain ⟨r, hr⟩ := wheel_residue P K M a hp hK
  obtain ⟨m, hlo, hhi, hm⟩ := next_congruent N r (M * ∏ p ∈ P, p)
    (Nat.mul_pos hM (Finset.prod_pos (fun p h => (hp p h).1.pos)))
  exact ⟨m, hlo, hhi, hr m hm⟩

/-- A direct application to the square window. A set of `r` odd primes
with product at most `n` selects an odd integer in the window, free of those
primes, for which the first `2^r-1` possible means can all be skipped. -/
theorem wheel_window (n : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hW : (∏ p ∈ P, p) ≤ n) :
    ∃ m : ℕ, n^2 < m ∧ m ≤ n^2 + 2 * ∏ p ∈ P, p ∧
      m < (n+1)^2 ∧ m % 2 = 1 ∧ (∀ p ∈ P, ¬p ∣ m) ∧
      Clear n (n + 2^P.card) m P ∧
      (m.Prime ↔ ∀ p : ℕ, p.Prime → p ≤ cutoff (n + 2^P.card) m → ¬ p ∣ m) := by
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p.Coprime 2 := by
    intro p h
    obtain ⟨hp', hne⟩ := hp p h
    exact ⟨hp', hne, (Nat.coprime_primes hp' Nat.prime_two).mpr hne⟩
  have hn : 1 ≤ n := (Finset.prod_pos (fun p h => (hp p h).1.pos)).trans_le hW
  have hpow : 0 < 2 ^ P.card := pow_pos (by decide : (0 : ℕ) < 2) _
  have hK : (Ioo n (n + 2 ^ P.card)).card < 2 ^ P.card := by
    rw [Nat.card_Ioo]
    omega
  obtain ⟨m, lo, hw, hmod, hcop, hclear⟩ := wheel_block _ _ (n^2) 2 1 (by decide) hP hK
  have hi : m < (n+1)^2 := by nlinarith
  have hodd : m % 2 = 1 := hmod
  refine ⟨m, lo, hw, hi, hodd, hcop, hclear, ?_⟩
  rw [prime_iff_cleared hn lo hi (by omega : n < n + 2 ^ P.card) hclear]
  have hne : m ≠ 2 := by omega
  simp [hne, hodd]

end Legendre.LocalCutoff
