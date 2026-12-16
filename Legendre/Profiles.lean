import Legendre.Chebyshev

/-!
# Simultaneous valuation profiles for a shorter prime interval

At each prime use the first layer of the factorial-ratio profile at nine
different scales. All nine share the same prime label and hence the same
two integer quotients. Comparing the profiles *before* bounding their sizes
saves more than estimating each primorial separately.

The comparison uses four numerator scales, five denominator scales, and
four residual cuts. The integer table certifying the comparison is small
enough for direct kernel reduction. The search for these coefficients
does not enter the proof.
-/

namespace Legendre.Profiles

open Nat Finset Chebyshev

private def gain (k q : ℕ) :=
  weight q + weight (q / 8) + weight (q / 12) + weight (k / 13)

private def loss (k q : ℕ) :=
  weight k + weight (k / 10) + weight (k / 12) + weight (k / 15) + weight (q / 7) +
  ((if k = 0 ∧ 0 < q then 1 else 0) +
    ((if 60 ≤ k then 1 else 0) + (if 96 ≤ k then 1 else 0) +
      (if 186 ≤ k then 1 else 0) + (if 480 ≤ k then 1 else 0)))

set_option maxHeartbeats 1500000 in
private theorem table : ∀ a : Fin 480, ∀ b : Fin 3,
    7 * (8 * a.val / 7 + b.val) < 8 * (a.val + 1) →
    gain a.val (8 * a.val / 7 + b.val) ≤ loss a.val (8 * a.val / 7 + b.val) := by
  decide +kernel

/-- The two indices are `k=⌊X/p⌋` and `q=⌊(8X/7)/p⌋`. After the
last cut, four units pay for all four numerator terms. -/
private theorem local_bound {k q : ℕ} (h₁ : 7 * q < 8 * (k + 1))
    (h₂ : 8 * k < 7 * (q + 1)) : gain k q ≤ loss k q := by
  by_cases hk : k < 480
  · have hb : q - 8 * k / 7 < 3 := by omega
    have h := table ⟨k, hk⟩ ⟨q - 8 * k / 7, hb⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 8 * k / 7 ≤ q)] at h
    exact h h₁
  · unfold gain loss
    rw [if_pos (by omega : 60 ≤ k), if_pos (by omega : 96 ≤ k),
      if_pos (by omega : 186 ≤ k), if_pos (by omega : 480 ≤ k)]
    have hq := (weight_spec q).2
    have h8 := (weight_spec (q / 8)).2
    have h12 := (weight_spec (q / 12)).2
    have h13 := (weight_spec (k / 13)).2
    omega

private def profile (S : Finset ℕ) (n : ℕ) :=
  ∏ p ∈ S, p ^ weight (30 * n / p)

private def cut (S : Finset ℕ) (u j : ℕ) :=
  ∏ p ∈ S, p ^ (if j ≤ u / p then 1 else 0)

private def gap (S : Finset ℕ) (u v : ℕ) :=
  ∏ p ∈ S, p ^ (if u / p = 0 ∧ 0 < v / p then 1 else 0)

private theorem profile_eq (S : Finset ℕ) (n : ℕ) :
    profile S n = ∏ p ∈ S with weight (30 * n / p) = 1, p := by
  rw [profile, prod_filter]
  refine prod_congr rfl fun p _ => ?_
  have h := (weight_spec (30 * n / p)).2
  split
  · rename_i he
    rw [he, pow_one]
  · rw [show weight (30 * n / p) = 0 by omega, pow_zero]

private theorem profile_upper {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    profile S n ≤ C ^ n := by
  apply le_trans _ (Q_le_C n)
  rw [profile_eq]
  apply Nat.le_of_dvd (Q_pos n)
  refine prod_primes_dvd _ (fun p h => (hs p (mem_filter.mp h).1).prime) ?_
  intro p h
  obtain ⟨hp, hw⟩ := mem_filter.mp h
  have hp' := hs p hp
  have hpn : p ≤ 30 * n := by
    by_contra hlo
    rw [Nat.div_eq_of_lt (by omega : 30 * n < p)] at hw
    exact (by decide : weight 0 ≠ 1) hw
  have hlog : 1 ≤ Nat.log p (30 * n) :=
    Nat.le_log_of_pow_le hp'.one_lt (by simpa using hpn)
  rw [hp'.dvd_iff_one_le_factorization (Q_pos n).ne', val_Q hp']
  have hz := single_le_sum (f := fun i : ℕ => weight (30 * n / p ^ i))
    (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_iff.mpr hlog⟩)
  simpa only [pow_one, hw] using hz

private theorem radical_profile {S : Finset ℕ} {n x : ℕ}
    (hn : 1 ≤ n) (hw : 30 * n ≤ (2 * x) ^ 2)
    (hs : ∀ p : ℕ, Nat.Prime p → p ≤ 30 * n → p ∈ S) :
    radical (Q n) ≤ 2 ^ (4 * x) * profile S n := by
  let T := (Q n).primeFactors
  have hsmall : T.filter (· ≤ 2 * x) ⊆ (range (2 * x + 1)).filter Nat.Prime := by
    intro p h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp h).2),
      (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1⟩
  have hbig : T.filter (fun p => ¬ p ≤ 2 * x) ⊆ S.filter (fun p => weight (30 * n / p) = 1) := by
    intro p h
    obtain ⟨hp, hu⟩ := mem_filter.mp h
    obtain ⟨hp', hd, hne⟩ := Nat.mem_primeFactors.mp hp
    have hv := (hp'.dvd_iff_one_le_factorization hne).mp hd
    rw [val_Q hp'] at hv
    have hlog : Nat.log p (30 * n) < 2 := Nat.log_lt_of_lt_pow (by omega)
      (hw.trans_lt (Nat.pow_lt_pow_left (lt_of_not_ge hu) (by decide)))
    have he : Nat.log p (30 * n) = 1 := by
      by_contra he
      rw [show Nat.log p (30 * n) = 0 by omega] at hv
      simp at hv
    have hpn : p ≤ 30 * n := by
      have hh := Nat.pow_log_le_self p (by omega : 30 * n ≠ 0)
      rwa [he, pow_one] at hh
    refine mem_filter.mpr ⟨hs p hp' hpn, ?_⟩
    rw [he] at hv
    have hlow : 1 ≤ weight (30 * n / p) := by simpa using hv
    exact le_antisymm (weight_spec _).2 hlow
  change (∏ p ∈ T, p) ≤ _
  rw [← prod_filter_mul_prod_filter_not T (· ≤ 2 * x), profile_eq]
  apply Nat.mul_le_mul
  · apply le_trans (b := primorial (2 * x))
    · exact prod_le_prod_of_subset_of_one_le' hsmall fun _ h _ => (mem_filter.mp h).2.pos
    · have h := primorial_le_4_pow (2 * x)
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← Nat.mul_assoc] at h
      exact h
  · refine prod_le_prod_of_subset_of_one_le' hbig ?_
    intro p h _
    have hw' := (mem_filter.mp h).2
    by_contra h0
    rw [show p = 0 by omega, Nat.div_zero] at hw'
    exact (by decide : weight 0 ≠ 1) hw'

private theorem profile_lower {S : Finset ℕ} {n x r : ℕ}
    (hx : 4096 ≤ x) (hn : 1 ≤ n) (hw : 30 * n ≤ (2 * x) ^ 2)
    (hr : n ≤ 2 ^ r) (hs : ∀ p : ℕ, Nat.Prime p → p ≤ 30 * n → p ∈ S) :
    C ^ n ≤ 2 ^ (40 + 8 * r + 10 * x) * profile S n := by
  have hq := (Q_height_radical hx hw).trans
    (Nat.mul_le_mul_left _ (radical_profile hn hw hs))
  calc
    _ ≤ C * (n ^ 8 * Q n) := C_le_Q hn
    _ ≤ 2 ^ 40 * ((2 ^ r) ^ 8 * (2 ^ (6 * x) * (2 ^ (4 * x) * profile S n))) :=
      Nat.mul_le_mul (by decide) (Nat.mul_le_mul (Nat.pow_le_pow_left hr _) hq)
    _ = _ := by
      rw [show 10 * x = 6 * x + 4 * x by omega, Nat.mul_comm 8 r, pow_add, pow_add,
        pow_add, pow_mul _ r 8]
      ring

private def posSide (S : Finset ℕ) (t : ℕ) :=
  profile S (43680 * t) * profile S (5460 * t) *
  profile S (3640 * t) * profile S (2940 * t)

private def negSide (S : Finset ℕ) (t : ℕ) :=
  profile S (38220 * t) * profile S (3822 * t) *
  profile S (3185 * t) * profile S (2548 * t) * profile S (6240 * t)

private def tails (S : Finset ℕ) (u : ℕ) :=
  cut S u 60 * cut S u 96 * cut S u 186 * cut S u 480

private theorem scale_shift (t p a j c : ℕ) (hj : 0 < j) (ha : a = j * (30 * c)) :
    a * t / p / j = 30 * (c * t) / p := by
  rw [ha, Nat.mul_assoc, Nat.mul_assoc 30 c t, Nat.div_div_eq_div_mul,
    Nat.mul_comm p j, Nat.mul_div_mul_left _ _ hj]

private theorem quotient_pair {p : ℕ} (hp : 0 < p) (t : ℕ) :
    7 * (1310400 * t / p) < 8 * (1146600 * t / p + 1) ∧
    8 * (1146600 * t / p) < 7 * (1310400 * t / p + 1) := by
  have h (m : ℕ) : m / p * p ≤ m ∧ m < (m / p + 1) * p :=
    ⟨Nat.div_mul_le_self m p, (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)⟩
  obtain ⟨ha, hb⟩ := h (1146600 * t)
  obtain ⟨hc, hd⟩ := h (1310400 * t)
  constructor <;> apply Nat.lt_of_mul_lt_mul_right (a := p) <;>
    nlinarith only [ha, hb, hc, hd]

private theorem simultaneous {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (t : ℕ) :
    posSide S t ≤ negSide S t * (gap S (1146600 * t) (1310400 * t) * tails S (1146600 * t)) := by
  simp only [posSide, negSide, tails, profile, cut, gap, ← prod_mul_distrib]
  refine prod_le_prod' fun p hp => ?_
  simp only [← pow_add]
  apply Nat.pow_le_pow_right (hs p hp).pos
  have h := quotient_pair (hs p hp).pos t
  have h' := local_bound h.1 h.2
  unfold gain loss at h'
  rw [scale_shift t p 1310400 8 5460 (by decide) (by decide),
      scale_shift t p 1310400 12 3640 (by decide) (by decide),
      scale_shift t p 1146600 13 2940 (by decide) (by decide),
      scale_shift t p 1146600 10 3822 (by decide) (by decide),
      scale_shift t p 1146600 12 3185 (by decide) (by decide),
      scale_shift t p 1146600 15 2548 (by decide) (by decide),
      scale_shift t p 1310400 7 6240 (by decide) (by decide)] at h'
  rw [← Nat.mul_assoc 30 43680 t, ← Nat.mul_assoc 30 38220 t]
  exact h'

private theorem cut_upper {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {u j r : ℕ} (hj : 0 < j) (hr : u + 1 ≤ 2 ^ r) :
    (cut S u j) ^ 5 ≤ 2 ^ (8 * (u / j) + 200 * r + 432) := by
  have hsub : S.filter (fun p => j ≤ u / p) ⊆ (range (u / j + 1)).filter Nat.Prime := by
    intro p h
    obtain ⟨hS, hle⟩ := mem_filter.mp h
    have hu := (Nat.le_div_iff_mul_le (hs p hS).pos).mp hle
    rw [Nat.mul_comm] at hu
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hj).mpr hu)),
      hs p hS⟩
  have hcut : cut S u j ≤ primorial (u / j) := by
    unfold cut
    simp only [pow_ite, pow_one, pow_zero, ← prod_filter]
    exact prod_le_prod_of_subset_of_one_le' hsub fun _ h _ => (mem_filter.mp h).2.pos
  have hlog : Nat.log 2 (u / j + 1) ≤ r := by
    have h := Nat.log_mono_right (b := 2)
      ((Nat.succ_le_succ (Nat.div_le_self u j)).trans hr)
    rwa [Nat.log_pow (by decide)] at h
  exact ((Nat.pow_le_pow_left hcut _).trans (primorial_power_bound _)).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem tails_upper {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {t r : ℕ} (hr : 1146600 * t + 1 ≤ 2 ^ r) :
    (tails S (1146600 * t)) ^ 5 ≤ 2 ^ (316857 * t + 800 * r + 1728) := by
  unfold tails
  simp only [mul_pow]
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (cut_upper hs (by decide : 0 < 60) hr) (cut_upper hs (by decide : 0 < 96) hr))
    (cut_upper hs (by decide : 0 < 186) hr)) (cut_upper hs (by decide : 0 < 480) hr)
  apply h.trans
  rw [← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem gap_upper {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {x y u v r : ℕ} (hx : x ^ 2 ≤ u) (hy : v ≤ y ^ 2) (hr : v ≤ 2 ^ r) :
    gap S u v ≤ (2 ^ r) ^ (blockPrimes x y).card := by
  let T := S.filter fun p => u / p = 0 ∧ 0 < v / p
  have hmem (p : ℕ) (h : p ∈ T) : u < p ∧ p ≤ v ∧ Nat.Prime p := by
    obtain ⟨hS, h₁, h₂⟩ := mem_filter.mp h
    have hp := hs p hS
    exact ⟨lt_of_not_ge fun hge => (by
      have := (Nat.one_le_div_iff hp.pos).mpr hge; omega), (Nat.one_le_div_iff hp.pos).mp h₂, hp⟩
  have hsub : T ⊆ blockPrimes x y := by
    intro p hp
    obtain ⟨hlo, hhi, hpr⟩ := hmem p hp
    have hne : p ≠ y ^ 2 := by
      intro he
      rw [he] at hpr
      exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) hpr
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, hpr⟩
  unfold gap
  simp only [pow_ite, pow_one, pow_zero, ← prod_filter]
  calc
    _ ≤ ∏ _p ∈ T, 2 ^ r := prod_le_prod' fun p hp => (hmem p hp).2.1.trans hr
    _ = (2 ^ r) ^ T.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (card_le_card hsub)

private theorem pos_lower {S : Finset ℕ} {x t r : ℕ}
    (hx : 4096 ≤ x) (ht : 1 ≤ t) (hw : 1310400 * t ≤ (2 * x) ^ 2)
    (hr : 1310400 * t ≤ 2 ^ r)
    (hs : ∀ p : ℕ, Nat.Prime p → p ≤ 1310400 * t → p ∈ S) :
    C ^ (55720 * t) ≤ 2 ^ (4 * (40 + 8 * r + 10 * x)) * posSide S t := by
  have h (n : ℕ) (hn : 1 ≤ n) (hu : 30 * n ≤ 1310400 * t) :=
    profile_lower hx hn (hu.trans hw) (show n ≤ 2 ^ r by omega)
      (fun p hp hpn => hs p hp (hpn.trans hu))
  have hpos := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (h (43680 * t) (by omega) (by omega)) (h (5460 * t) (by omega) (by omega)))
    (h (3640 * t) (by omega) (by omega))) (h (2940 * t) (by omega) (by omega))
  rw [← pow_add, ← pow_add, ← pow_add,
    show 43680 * t + 5460 * t + 3640 * t + 2940 * t = 55720 * t by omega] at hpos
  apply hpos.trans_eq
  unfold posSide
  rw [Nat.mul_comm 4 (40 + 8 * r + 10 * x), pow_mul]
  ring

private theorem neg_upper {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (t : ℕ) :
    negSide S t ≤ C ^ (54015 * t) := by
  unfold negSide
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (profile_upper hs _) (profile_upper hs _)) (profile_upper hs _)) (profile_upper hs _))
    (profile_upper hs _))
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem valuation_margin {x y t r : ℕ} (hx : 4096 ≤ x) (ht : 1 ≤ t)
    (hlo : x ^ 2 ≤ 1146600 * t) (hhi : 1310400 * t ≤ y ^ 2)
    (hw : 1310400 * t ≤ (2 * x) ^ 2) (hr : 1310400 * t ≤ 2 ^ r) :
    22438 * t ≤ 200 * x + 960 * r + 2528 + 5 * r * (blockPrimes x y).card := by
  let S := (range (1310400 * t + 1)).filter Nat.Prime
  let d := (blockPrimes x y).card
  let a := 40 + 8 * r + 10 * x
  let R := tails S (1146600 * t)
  have hs : ∀ p ∈ S, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hpos : C ^ (55720 * t) ≤ 2 ^ (4 * a) * posSide S t :=
    pos_lower hx ht hw hr fun _ hp hu => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hu), hp⟩
  have hneg : negSide S t ≤ C ^ (54015 * t) := neg_upper hs t
  have hgap := gap_upper hs hlo hhi hr
  have htail : R ^ 5 ≤ 2 ^ (316857 * t + 800 * r + 1728) :=
    tails_upper hs (by omega : 1146600 * t + 1 ≤ 2 ^ r)
  have hcancel : C ^ (1705 * t) ≤ 2 ^ (4 * a + r * d) * R := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < C) (n := 54015 * t))
    calc
      _ = C ^ (55720 * t) := by
        rw [← pow_add, show 54015 * t + 1705 * t = 55720 * t by omega]
      _ ≤ 2 ^ (4 * a) * posSide S t := hpos
      _ ≤ 2 ^ (4 * a) * (C ^ (54015 * t) * ((2 ^ r) ^ d * R)) :=
        Nat.mul_le_mul_left _ ((simultaneous hs t).trans
          (Nat.mul_le_mul hneg (Nat.mul_le_mul_right _ hgap)))
      _ = _ := by rw [pow_add, pow_mul _ r d]; ring
  have he : 2 ^ (199 * (1705 * t)) ≤
      2 ^ ((4 * a + r * d) * 5 + (316857 * t + 800 * r + 1728)) := by
    calc
      _ = (2 ^ 199) ^ (1705 * t) := Nat.pow_mul _ _ _
      _ ≤ (C ^ 5) ^ (1705 * t) := Nat.pow_le_pow_left (by decide) _
      _ = (C ^ (1705 * t)) ^ 5 := by rw [← pow_mul, Nat.mul_comm 5 _, pow_mul]
      _ ≤ (2 ^ (4 * a + r * d) * R) ^ 5 := Nat.pow_le_pow_left hcancel _
      _ ≤ _ := by
        rw [mul_pow, pow_add _ ((4 * a + r * d) * 5), pow_mul _ (4 * a + r * d) 5]
        exact Nat.mul_le_mul_left _ htail
  rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at he
  change _ ≤ _ + 5 * r * d
  dsimp [a] at he
  nlinarith only [he]

/-- A direct lower bound for the mass of primes between two squares.
The right endpoint need only satisfy `7y² ≥ 8x² + 9172792`. -/
theorem square_mass {x y : ℕ} (hx : 65536 ≤ x)
    (hy : 8 * (x ^ 2 + 1146599) ≤ 7 * y ^ 2) :
    x * (x + 13) < 630 * (Nat.log 2 x + 2) * (blockPrimes x y).card := by
  let t := (x ^ 2 + 1146599) / 1146600
  let L := Nat.log 2 x + 2
  have hx2 := Nat.pow_le_pow_left hx 2
  have h2x : (2 * x) ^ 2 = 4 * x ^ 2 := by ring
  have ht : 1 ≤ t := by dsimp [t]; omega
  have htlo : x ^ 2 ≤ 1146600 * t := by dsimp [t]; omega
  have hthi : 1146600 * t ≤ x ^ 2 + 1146599 := by dsimp [t]; omega
  have hw : 1310400 * t ≤ (2 * x) ^ 2 := by omega
  have ht' : 1310400 * t ≤ y ^ 2 := by omega
  have hr : 1310400 * t ≤ 2 ^ (2 * L) := hw.trans (scale_bound x)
  have hc : 1000 * L ≤ x := by
    have hl : 16 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hx
    have cost (l : ℕ) (h : 16 ≤ l) : 1000 * (l + 2) ≤ 2 ^ l := by
      induction l, h using Nat.le_induction with
      | base => decide
      | succ l hl ih =>
        rw [pow_succ (2 : ℕ) l]
        omega
    exact (cost _ hl).trans (Nat.pow_log_le_self _ (by omega))
  have hm := valuation_margin (by omega : 4096 ≤ x) ht htlo ht' hw hr
  change _ < 630 * L * (blockPrimes x y).card
  nlinarith only [hm, htlo, hx, Nat.mul_le_mul_right x hx, hc]

/-- Every fourteenth-width block has enough prime mass to force a
single window with more than `x/(45(⌊log₂ x⌋ + 2))` distinct primes. -/
theorem fourteenth_mass {x : ℕ} (hx : 65536 ≤ x) :
    x * (x + 13) < 630 * (Nat.log 2 x + 2) *
      (blockPrimes x ((15 * x + 13) / 14)).card := by
  let y := (15 * x + 13) / 14
  have h : 15 * x ≤ 14 * y := by dsimp [y]; omega
  apply square_mass hx
  change _ ≤ 7 * y ^ 2
  nlinarith only [Nat.pow_le_pow_left h 2, Nat.pow_le_pow_left hx 2]

/-- An explicit prime-rich window near every sufficiently large index. -/
theorem prime_rich_fourteenth {x : ℕ} (hx : 65536 ≤ x) :
    ∃ n : ℕ, x ≤ n ∧ 14 * n < 15 * x ∧
      x < 45 * (Nat.log 2 x + 2) * (windowPrimes n).card := by
  let y := (15 * x + 13) / 14
  let L := Nat.log 2 x + 2
  by_contra hc
  have hcap : 630 * L * (blockPrimes x y).card ≤ (y - x) * (14 * x) := by
    rw [block_card_eq_sum, mul_sum]
    calc
      _ ≤ ∑ _n ∈ Ico x y, 14 * x := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hl, hu⟩ := mem_Ico.mp hn
        have hnlo : 45 * L * (windowPrimes n).card ≤ x :=
          le_of_not_gt fun h => hc ⟨n, hl, by dsimp [y] at hu; omega, h⟩
        nlinarith only [hnlo]
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, Nat.card_Ico]
  have hy : 14 * (y - x) ≤ x + 13 := by dsimp [y]; omega
  have hm : x * (x + 13) < 630 * L * (blockPrimes x y).card := fourteenth_mass hx
  nlinarith only [hm, hcap, Nat.mul_le_mul_right x hy]

/-- Indices carrying the stated lower bound in the fourteenth-width block. -/
def richFourteenth (x : ℕ) : Finset ℕ :=
  (Ico x ((15 * x + 13) / 14)).filter fun n =>
    x ≤ 90 * (Nat.log 2 x + 2) * (windowPrimes n).card

/-- At least `x/55440` indices `x ≤ n < 15x/14` have at least
`x/(90(⌊log₂ x⌋+2))` distinct primes between their consecutive squares. -/
theorem rich_fourteenth_density {x : ℕ} (hx : 65536 ≤ x) :
    x < 55440 * (richFourteenth x).card := by
  let y := (15 * x + 13) / 14
  let L := Nat.log 2 x + 2
  have hy : y ≤ 2 * x := by dsimp [y]; omega
  have hy' : 14 * (y - x) ≤ x + 13 := by dsimp [y]; omega
  have hcap : 90 * L * (blockPrimes x y).card ≤
      (y - x) * x + (richFourteenth x).card * (3960 * x) := by
    rw [block_card_eq_sum, mul_sum]
    calc
      _ ≤ ∑ n ∈ Ico x y, (x + if x ≤ 90 * L * (windowPrimes n).card then 3960 * x else 0) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hl, hu⟩ := mem_Ico.mp hn
        have hnup : L * (windowPrimes n).card ≤ 44 * x :=
          Density.window_upper_in_band (mem_Ico.mpr ⟨hl, hu.trans_le hy⟩)
        split
        · rw [Nat.mul_assoc]; omega
        · omega
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ico,
          Nat.nsmul_eq_mul, Nat.nsmul_eq_mul]
        rfl
  have hm : x * (x + 13) < 630 * L * (blockPrimes x y).card := fourteenth_mass hx
  apply Nat.lt_of_mul_lt_mul_right (a := x)
  nlinarith only [hm, hcap, Nat.mul_le_mul_right x hy', hx]


end Legendre.Profiles
