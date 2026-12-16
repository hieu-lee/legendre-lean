import Legendre.Chebyshev

/-!
# A uniform count of prime-rich windows

The Chebyshev factorial ratio bounds the total prime mass of the block.
The quadratic sieve bounds what a single label can contribute, and small
primorial wheels cover the transition range. Low-mass labels are charged
only when they occur; high-mass labels do not also pay this baseline cost.
-/

namespace Legendre.Density

open Finset Nat

private lemma wheel {n a : ℕ} (ha : 0 < a) (han : a ≤ n ^ 2) :
    (windowPrimes n).card ≤ a.totient * (2 * n / a + 1) := by
  refine (card_le_card ?_).trans (Nat.Ico_filter_coprime_le (n ^ 2 + 1) (2 * n) ha.ne')
  intro p hp
  obtain ⟨hp', hpr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hp'
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
  · have he : (n + 1) ^ 2 = n ^ 2 + 1 + 2 * n := by ring
    omega
  · exact (hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha (han.trans_lt hl))).symm

private lemma wheel6 {x n : ℕ} (hx : 25 ≤ x) (hn : n ∈ Ico x (2 * x)) :
    3 * (windowPrimes n).card ≤ 4 * (x + 1) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hw := wheel (n := n) (by decide : 0 < 6) (by nlinarith)
  rw [show (6 : ℕ).totient = 2 by decide] at hw
  omega

private lemma wheel30 {x n : ℕ} (hx : 128 ≤ x) (hn : n ∈ Ico x (2 * x)) :
    15 * (windowPrimes n).card ≤ 16 * x + 120 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hw := wheel (n := n) (by decide : 0 < 30) (by nlinarith)
  rw [show (30 : ℕ).totient = 8 by decide] at hw
  omega

private lemma wheel210 {x n : ℕ} (hx : 512 ≤ x) (hn : n ∈ Ico x (2 * x)) :
    35 * (windowPrimes n).card ≤ 32 * x + 1680 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hw := wheel (n := n) (by decide : 0 < 210) (by nlinarith)
  have he : (210 : ℕ).totient = 48 := by
    rw [show (210 : ℕ) = 30 * 7 by decide, Nat.totient_mul (by decide : Nat.Coprime 30 7)]
    decide
  rw [he] at hw
  omega

private lemma aggregate_exact {x v : ℕ}
    (hu : ∀ n ∈ Ico x (2 * x),
      12 * (Nat.log 2 x + 2) * (windowPrimes n).card ≤ (v + 3) * x) :
    12 * (Nat.log 2 x + 2) * (bandPrimes x).card ≤
      3 * x ^ 2 + v * x * (richWindows x).card := by
  rw [band_card_eq_sum, mul_sum]
  calc
    _ ≤ ∑ n ∈ Ico x (2 * x), (3 * x +
        if x ≤ 4 * (Nat.log 2 x + 2) * (windowPrimes n).card then v * x else 0) := by
      refine sum_le_sum fun n hn => ?_
      split
      · nlinarith only [hu n hn]
      · rename_i h
        nlinarith only [h]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ico,
        show 2 * x - x = x by omega, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul]
      unfold richWindows
      ring

private lemma from_band {x r v : ℕ} (hx : 2 ≤ x) (hr : Nat.log 2 x + 2 ≤ r)
    (hcost : v * x ^ 2 + 216 * r * (x + 1) ≤ 162 * x ^ 2)
    (hw : ∀ n ∈ Ico x (2 * x), 12 * r * (windowPrimes n).card ≤ (v + 3) * x) :
    x < 18 * (richWindows x).card := by
  have h := band_lower_bound hx
    (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x))
  change x ^ 2 < (Nat.log 2 x + 2) * (1 + x + (bandPrimes x).card) at h
  have hh := Nat.mul_le_mul_right (1 + x) hr
  have hc := aggregate_exact (v := v) (x := x) (fun n hn =>
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 hr)).trans (hw n hn))
  by_contra hb
  have hbad := Nat.mul_le_mul_left (v * x) (le_of_not_gt hb)
  nlinarith only [hbad, hcost, hh, hc, h]

private lemma small_rich {x : ℕ} (hx : 25 ≤ x) (hs : x < 4096) :
    x < 18 * (richWindows x).card := by
  by_cases h : x < 32
  · have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) (by omega : x < 2 ^ 5)
    refine from_band (v := 97) (r := 6) (by omega) (by omega) (by nlinarith) ?_
    intro n hn
    have := wheel6 hx hn
    omega
  by_cases h' : x < 64
  · have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) (by omega : x < 2 ^ 6)
    refine from_band (v := 113) (r := 7) (by omega) (by omega) (by nlinarith) ?_
    intro n hn
    have := wheel6 hx hn
    omega
  by_cases h'' : x < 128
  · have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) (by omega : x < 2 ^ 7)
    refine from_band (v := 129) (r := 8) (by omega) (by omega) (by nlinarith) ?_
    intro n hn
    have := wheel6 hx hn
    omega
  by_cases h''' : x < 512
  · have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) (by omega : x < 2 ^ 9)
    refine from_band (v := 133) (r := 10) (by omega) (by omega) (by nlinarith) ?_
    intro n hn
    have := wheel30 (by omega) hn
    omega
  have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) (by omega : x < 2 ^ 12)
  refine from_band (v := 156) (r := 13) (by omega) (by omega) (by nlinarith) ?_
  intro n hn
  have := wheel210 (by omega) hn
  omega

private lemma uniform_cap {x n : ℕ} (hx : 4096 ≤ x) (hn : n ∈ Ico x (2 * x)) :
    12 * (Nat.log 2 x + 2) * (windowPrimes n).card ≤ (321 + 3) * x := by
  by_cases hs : x < 4 ^ 12
  · have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) (by omega : x < 2 ^ 24)
    have hw := wheel210 (by omega) hn
    have hu := Nat.mul_le_mul_right (windowPrimes n).card (by omega : Nat.log 2 x + 2 ≤ 25)
    nlinarith only [hw,hu,hx]
  let k := Nat.log 4 x
  have hk : 12 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hpow : 4 ^ k ≤ x := Nat.pow_log_le_self _ (by omega)
  have hlt : x < 2 ^ (2 * (k + 1)) := by
    rw [Nat.pow_mul]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 4) x
  have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) hlt
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hbase : 2 ^ k ≤ n ^ 2 := (Nat.pow_le_pow_left (by decide : 2 ≤ 4) k).trans
    (hpow.trans (hl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)))
  have hwidth : 4 ^ (k + 1) ≤ 4 * x := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left _ hpow
  have hsub : windowPrimes n ⊆ {p ∈ Ioc (n ^ 2) (n ^ 2 + 4 * x) | Nat.Prime p} := by
    intro p hp
    obtain ⟨hp',hpr⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ioo.mp hp'
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,by nlinarith⟩,hpr⟩
  have hw := (Nat.mul_le_mul_left k (card_le_card hsub)).trans
    (short_interval_upper (by omega) hbase hwidth)
  have hc := Nat.mul_le_mul_right (windowPrimes n).card
    (by omega : 4 * (Nat.log 2 x + 2) ≤ 9 * k)
  nlinarith only [hw,hc]

private lemma large_rich {x : ℕ} (hx : 4096 ≤ x) :
    x < 18 * (richWindows x).card := by
  have hu := aggregate_exact (v := 321) (x := x) (fun _ hn => uniform_cap hx hn)
  have hl := Legendre.Chebyshev.square_block_mass hx (le_refl (2 * x))
  change 5 * (2 * x) ^ 2 ≤ 6 * x ^ 2 + 30 * x +
    8 * (Nat.log 2 x + 2) * (bandPrimes x).card at hl
  by_contra hb
  have hh := Nat.mul_le_mul_left x (le_of_not_gt hb)
  nlinarith only [hu,hl,hh,Nat.mul_le_mul_left x hx,hx]

private lemma tiny_label (n p : ℕ)
    (h : 1 ≤ n ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.gcd n.factorial = 1) : HoldsAt n := by
  obtain ⟨hn,hl,hu,hg⟩ := h
  exact ⟨p,(prime_iff_gcd_factorial_eq_one hn hl hu).mpr hg,hl,hu⟩

private lemma tiny_rich {x : ℕ} (hx : x < 25) :
    x ≤ 18 * (richWindows x).card := by
  by_cases hz : x = 0
  · omega
  have ht : x ≤ 4 * (Nat.log 2 x + 2) := by
    by_cases h : x < 9
    · omega
    by_cases h' : x < 16
    · have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 3 ≤ x)
      omega
    have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 4 ≤ x)
    omega
  have member (m : ℕ) (hl : x ≤ m) (hu : m < 2 * x) (hp : HoldsAt m) : m ∈ richWindows x :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu⟩, ht.trans (Nat.le_mul_of_pos_right _
      (card_pos.mpr (holdsAt_iff_windowPrimes_nonempty.mp hp)))⟩
  by_cases h : 18 < x
  · have ha := member 24 (by omega) (by omega) (tiny_label 24 577 (by decide))
    have hb := member 25 (by omega) (by omega) (tiny_label 25 631 (by decide))
    have hs : ({24,25} : Finset ℕ) ⊆ richWindows x := by
      intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl <;> assumption
    have hcard := card_le_card hs
    rw [show ({24,25} : Finset ℕ).card = 2 by decide] at hcard
    omega
  have hpos : (richWindows x).Nonempty := by
    by_cases h1 : x = 1
    · exact ⟨1, member 1 (by omega) (by omega) ⟨2, Nat.prime_two, by decide, by decide⟩⟩
    by_cases h3 : x ≤ 3
    · exact ⟨3, member 3 (by omega) (by omega) (tiny_label 3 11 (by decide))⟩
    by_cases h7 : x ≤ 7
    · exact ⟨7, member 7 (by omega) (by omega) (tiny_label 7 53 (by decide))⟩
    by_cases h15 : x ≤ 15
    · exact ⟨15, member 15 (by omega) (by omega) (tiny_label 15 227 (by decide))⟩
    exact ⟨24, member 24 (by omega) (by omega) (tiny_label 24 577 (by decide))⟩
  have := card_pos.mpr hpos
  omega

/-- At every scale, at least one eighteenth of the windows indexed by
`x ≤ n < 2x` contain at least `x/(4(⌊log₂ x⌋ + 2))` distinct primes. -/
theorem one_eighteenth_prime_rich (x : ℕ) : x ≤ 18 * (richWindows x).card := by
  by_cases hl : 4096 ≤ x
  · exact (large_rich hl).le
  by_cases hs : 25 ≤ x
  · exact (small_rich hs (by omega)).le
  exact tiny_rich (by omega)

/-- The matching pointwise estimate, valid even in the transition range. -/
theorem band_pointwise_cap {x n : ℕ} (hn : n ∈ Ico x (2 * x)) :
    (Nat.log 2 x + 2) * (windowPrimes n).card ≤ 27 * x := by
  by_cases hx : 4096 ≤ x
  · have := uniform_cap hx hn
    nlinarith only [this]
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  by_cases ht : x = 1
  · have he : n = 1 := by omega
    subst n
    subst x
    have hc : (windowPrimes 1).card ≤ 2 :=
      (card_filter_le _ _).trans (by rw [Nat.card_Ioo]; decide)
    simp
    omega
  have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) (by omega : x < 2 ^ 12)
  have hw := wheel (n := n) (by decide : 0 < 2) (by nlinarith [show 2 ≤ n by omega])
  rw [Nat.totient_two] at hw
  exact (Nat.mul_le_mul (by omega : Nat.log 2 x + 2 ≤ 13)
    (by omega : (windowPrimes n).card ≤ 2 * x)).trans (by omega)

end Legendre.Density
