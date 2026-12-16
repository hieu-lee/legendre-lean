import Legendre.Selberg
import Legendre.Research

/-!
# Upper bounds for individual square windows

A small wheel handles scales below the optimized Selberg cutoff. Above
it we take `k = ⌊(2L−2)/5⌋`, where `L = ⌊log₂ x⌋ + 2`. The two terms in
the Selberg estimate are balanced before rounding.
-/

namespace Legendre.Density

open Finset

/-- A wheel of modulus `a ≤ n²` cannot discard any prime in the window. -/
theorem window_wheel {n a : ℕ} (ha : 0 < a) (han : a ≤ n ^ 2) :
    (windowPrimes n).card ≤ a.totient * (2 * n / a + 1) := by
  refine (card_le_card ?_).trans (Nat.Ico_filter_coprime_le (n ^ 2 + 1) (2 * n) ha.ne')
  intro p hp
  obtain ⟨hp', hpr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hp'
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
  · have he : (n + 1) ^ 2 = n ^ 2 + 1 + 2 * n := by ring
    omega
  · exact (hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha (han.trans_lt hl))).symm

private lemma small_cap {x n : ℕ} (hx : x < 2 ^ 17) (hn : n ∈ Ico x (2*x)) :
    (Nat.log 2 x + 2) * (windowPrimes n).card ≤ 17 * x := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  by_cases ht : x = 1
  · have he : n = 1 := by omega
    subst n
    subst x
    have hc : (windowPrimes 1).card ≤ 2 :=
      (card_filter_le _ _).trans (by rw [Nat.card_Ioo]; decide)
    simp
    omega
  by_cases ht' : x < 16
  · have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) (by omega : x < 2 ^ 4)
    have hw := window_wheel (n := n) (by decide : 0 < 2) (by nlinarith [show 2 ≤ n by omega])
    rw [Nat.totient_two] at hw
    exact (Nat.mul_le_mul_right (windowPrimes n).card
      (by omega : Nat.log 2 x + 2 ≤ 5)).trans (by omega)
  by_cases ht'' : x < 2048
  · have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) (by omega : x < 2 ^ 11)
    have hw := window_wheel (n := n) (by decide : 0 < 6) (by nlinarith)
    rw [show (6:ℕ).totient = 2 by decide] at hw
    exact (Nat.mul_le_mul_right (windowPrimes n).card
      (by omega : Nat.log 2 x + 2 ≤ 12)).trans (by omega)
  have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) hx
  have hw := window_wheel (n := n) (by decide : 0 < 210) (by nlinarith)
  have he : (210 : ℕ).totient = 48 := by
    rw [show (210 : ℕ) = 30 * 7 by decide, Nat.totient_mul (by decide : Nat.Coprime 30 7)]
    decide
  rw [he] at hw
  exact (Nat.mul_le_mul_right (windowPrimes n).card
    (by omega : Nat.log 2 x + 2 ≤ 18)).trans (by omega)

private lemma window_selberg {n k : ℕ} (hk : 4 ≤ k) (hb : 2^k ≤ n^2) :
    (windowPrimes n).card * (693*k+500) ≤ 2000*n + 4^k * (693*k+500) := by
  have hsub : windowPrimes n ⊆ Rough.sift (Rough.through (2^k)) (n^2) (n^2 + 2*n) := by
    intro p hp
    obtain ⟨hp',hpr⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ioo.mp hp'
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,by nlinarith⟩,fun q hq hdiv => ?_⟩
    obtain ⟨hq,hqr⟩ := mem_filter.mp hq
    have hlt := ((mem_Ioc.mp hq).2.trans hb).trans_lt hlo
    exact hqr.ne_one (((Nat.dvd_prime hpr).mp hdiv).resolve_right hlt.ne)
  have hs : (Rough.sift (Rough.through (2^k)) (n^2) (n^2 + 2*n)).card * (693*k+500) ≤
      1000*(2*n) + 4^k * (693*k+500) := by
    exact_mod_cast selberg_bound (n^2) (2*n) hk le_rfl
  rw [show 1000*(2*n) = 2000*n by ring] at hs
  exact (Nat.mul_le_mul_right _ (card_le_card hsub)).trans hs

private lemma width_budget {r : ℕ} (hr : 24 ≤ r) : 690000*r ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ]
    omega

/-- At sufficiently large scales the cap retains the width `2n` of the
individual window, rather than charging the maximum width of the band. -/
theorem band_width_cap {x n : ℕ} (hx : 4096 ≤ Nat.log 2 x + 2)
    (hn : n ∈ Ico x (2*x)) :
    100 * (Nat.log 2 x + 2) * (windowPrimes n).card ≤ 581*n := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  let L := Nat.log 2 x + 2
  let k := 509*L/1024
  let r := L-2*k
  change 4096 ≤ L at hx
  have hk : 4 ≤ k := by unfold k; omega
  have hkl : 2*k ≤ L := by unfold k; omega
  have hr : 24 ≤ r := by unfold r k; omega
  have hb : 2^k ≤ n^2 := by
    have hc : k ≤ Nat.log 2 x := by unfold k L; omega
    exact (Nat.pow_le_pow_right (by decide) hc).trans ((Nat.pow_log_le_self _ (by omega)).trans
      (hl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)))
  have he : 1000*L*4^k ≤ n := by
    have hc : 4000*L ≤ 2^r := by
      have hh := width_budget hr
      have : 3*L ≤ 512*r := by unfold r k; omega
      omega
    have hp : 2^L ≤ 4*n := by
      dsimp [L]
      rw [Nat.pow_add, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ ((Nat.pow_log_le_self _ (by omega)).trans hl)
    have hh := Nat.mul_le_mul_right (4^k) hc
    rw [show (4:ℕ) = 2^2 by decide, ← Nat.pow_mul, ← Nat.pow_add,
      show r+2*k = L from Nat.sub_add_cancel hkl] at hh
    rw [show (4:ℕ)^k = 2^(2*k) by rw [Nat.pow_mul]]
    nlinarith only [hh,hp]
  have hm : 2000000*L ≤ 5809*(693*k+500) := by unfold k; omega
  change 100*L*(windowPrimes n).card ≤ 581*n
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 693*k+500 by omega)
  nlinarith only [Nat.mul_le_mul_right n hm, Nat.mul_le_mul_right (693*k+500) he,
    Nat.mul_le_mul_left (1000*L) (window_selberg hk hb)]

private lemma cap_balance {x L k W : ℕ} (hp : 2 ^ L ≤ 4 * x) (hk : 2 * k ≤ L)
    (hu : W * (693*k+500) ≤ 4000*x + 4^k * (693*k+500))
    {p : ℕ} (hm : 16000*L + p*(693*k+500) ≤ 68*(693*k+500))
    (he : 16*L ≤ p*2^(L-2*k)) : L*W ≤ 17*x := by
  have he' : 4*L*4^k ≤ p*x := by
    have hh := Nat.mul_le_mul_right (4^k) he
    rw [Nat.mul_assoc p, show (4:ℕ) = 2^2 by decide, ← Nat.pow_mul, ← Nat.pow_add,
      Nat.sub_add_cancel hk] at hh
    rw [show (4:ℕ)^k = 2^(2*k) by rw [Nat.pow_mul]]
    nlinarith only [hh,Nat.mul_le_mul_left p hp]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 693*k+500 by omega)
  nlinarith only [Nat.mul_le_mul_right x hm, Nat.mul_le_mul_right (693*k+500) he',
    Nat.mul_le_mul_left (4*L) hu]

private lemma tail_cost {r : ℕ} (hr : 7 ≤ r) : 20*r ≤ 2^r + 16 := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ]
    omega

/-- A uniform cap on the contribution of any one window to a dyadic block. -/
theorem band_pointwise_cap {x n : ℕ} (hn : n ∈ Ico x (2 * x)) :
    (Nat.log 2 x + 2) * (windowPrimes n).card ≤ 17 * x := by
  by_cases hx : x < 2^17
  · exact small_cap hx hn
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  let L := Nat.log 2 x + 2
  let k := (2*L-2)/5
  have hL : 19 ≤ L := Nat.add_le_add_right
    (Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_not_gt hx)) 2
  have hp : 2^L ≤ 4*x := by
    dsimp [L]
    rw [Nat.pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hk : 2*k ≤ L := by unfold k; omega
  have hb : 2^k ≤ n^2 := by
    have hc : k ≤ Nat.log 2 x := by unfold k L; omega
    exact (Nat.pow_le_pow_right (by decide) hc).trans ((Nat.pow_log_le_self _ (by omega)).trans
      (hl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)))
  have hw := (window_selberg (by unfold k; omega : 4 ≤ k) hb).trans
    (Nat.add_le_add_right (by omega : 2000*n ≤ 4000*x) _)
  by_cases h : L-2*k = 5
  · refine cap_balance (L := L) (p := 11) hp hk hw ?_ ?_
    · unfold k at *; omega
    · rw [h]; unfold k at *; omega
  by_cases h' : L-2*k = 6
  · refine cap_balance (L := L) (p := 8) hp hk hw ?_ ?_
    · unfold k at *; omega
    · rw [h']; unfold k at *; omega
  have ht := tail_cost (r := L-2*k) (by unfold k at *; omega)
  exact cap_balance (L := L) (p := 4) hp hk hw (by unfold k at *; omega) (by unfold k at *; omega)

/-- The nonempty prime windows counted below satisfy a quantitative
lower bound, rather than merely containing one prime. -/
def richWindows (x : ℕ) : Finset ℕ :=
  {n ∈ Ico x (2 * x) | x ≤ 4 * (Nat.log 2 x + 2) * (windowPrimes n).card}

theorem holdsAt_of_mem_richWindows {x n : ℕ} (h : n ∈ richWindows x) : HoldsAt n := by
  obtain ⟨hmem, hcard⟩ := mem_filter.mp h
  have hn := mem_Ico.mp hmem
  apply holdsAt_iff_windowPrimes_nonempty.mpr
  apply card_pos.mp
  by_contra hc
  rw [show (windowPrimes n).card = 0 by omega, Nat.mul_zero] at hcard
  omega

end Legendre.Density
