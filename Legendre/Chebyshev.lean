import Legendre.Density
import Legendre.Finite

/-!
# An explicit short-block bound from a factorial ratio

For an index scale `x` the aim is to find prime-rich windows close to
`x`. We use the integer ratio
`Q(n) = (30n)! n! / ((15n)! (10n)! (6n)!)`. Its exponent at a prime
`p` is a sum, over powers `d = p^i`, of the zero-one weights
`q + ⌊q/30⌋ - ⌊q/2⌋ - ⌊q/3⌋ - ⌊q/5⌋`, where `q = ⌊30n/d⌋`.
Every prime in `(5n,30n]` divides the ratio. Its growth can be
bounded by integer recurrences, without real logarithms or asymptotics.

The local-to-global comparison is motivated by the distinction between
height and truncated contact in the OpenAI math family 383 abc development
and the scalar product formula in *Simultaneous adelic comparison and
arithmetic tensor geometry*. We use no theorem from those sources. The
valuation bounds, radical comparison and their application to prime counts
are all proved here.
-/

namespace Legendre.Chebyshev

open Nat Finset

private def top (n : ℕ) := (30 * n)! * n !
private def bot (n : ℕ) := (15 * n)! * (10 * n)! * (6 * n)!
/-- Chebyshev's integral factorial ratio `(30n)! n! / ((15n)!(10n)!(6n)!)`. -/
def Q (n : ℕ) := top n / bot n

/-- Distinct-prime contact, with the same convention as the integer
radical in `openai/math`, family 383. -/
def radical (m : ℕ) : ℕ := m.primeFactors.prod id

/-- Truncated contribution at the place of power `d` when `k = ⌊30n/d⌋`. -/
def weight (k : ℕ) := k + k / 30 - (k / 2 + k / 3 + k / 5)

private theorem top_pos (n : ℕ) : 0 < top n :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

private theorem bot_pos (n : ℕ) : 0 < bot n :=
  Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)

theorem weight_spec (k : ℕ) :
    k + k / 30 = k / 2 + k / 3 + k / 5 + weight k ∧ weight k ≤ 1 := by
  have hr : ∀ r : Fin 30, r.val / 2 + r.val / 3 + r.val / 5 ≤ r.val ∧
      r.val ≤ r.val / 2 + r.val / 3 + r.val / 5 + 1 := by decide
  have h := hr ⟨k % 30, Nat.mod_lt k (by decide)⟩
  dsimp [weight] at h ⊢
  omega

private theorem scale_div (m d a : ℕ) (ha : 0 < a) :
    (a * m / d) / a = m / d := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm d a, Nat.mul_div_mul_left _ _ ha]

private theorem quotient_split (n d : ℕ) :
    30 * n / d + n / d = 15 * n / d + 10 * n / d + 6 * n / d + weight (30 * n / d) := by
  have h := (weight_spec (30 * n / d)).1
  have h2 := scale_div (15 * n) d 2 (by decide)
  have h3 := scale_div (10 * n) d 3 (by decide)
  have h5 := scale_div (6 * n) d 5 (by decide)
  rw [← Nat.mul_assoc] at h2 h3 h5
  rw [scale_div n d 30 (by decide), h2, h3, h5] at h
  exact h

private theorem val_split {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    (top n).factorization p = (bot n).factorization p +
      ∑ i ∈ Ico 1 (Nat.log p (30 * n) + 1), weight (30 * n / p ^ i) := by
  have h (m : ℕ) (hm : m ≤ 30 * n) :=
    Nat.factorization_factorial hp ((Nat.log_mono_right hm).trans_lt (Nat.lt_succ_self _))
  simp only [top, bot, Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _), Finsupp.coe_add, Pi.add_apply]
  rw [h (30 * n) le_rfl, h n (by omega), h (15 * n) (by omega),
    h (10 * n) (by omega), h (6 * n) (by omega)]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => quotient_split _ _

private theorem bot_dvd_top (n : ℕ) : bot n ∣ top n := by
  refine (Nat.factorization_prime_le_iff_dvd (bot_pos n).ne' (top_pos n).ne').mp ?_
  intro p hp
  rw [val_split hp]
  exact Nat.le_add_right _ _

private theorem Q_mul (n : ℕ) : Q n * bot n = top n :=
  Nat.div_mul_cancel (bot_dvd_top n)

theorem Q_pos (n : ℕ) : 0 < Q n := by
  have h := top_pos n
  rw [← Q_mul] at h
  exact Nat.pos_of_mul_pos_right h

theorem val_Q {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    (Q n).factorization p =
      ∑ i ∈ Ico 1 (Nat.log p (30 * n) + 1), weight (30 * n / p ^ i) := by
  have h := val_split hp n
  rw [← Q_mul, Nat.factorization_mul (Q_pos n).ne' (bot_pos n).ne',
    Finsupp.coe_add, Pi.add_apply] at h
  omega

private theorem val_Q_le_log {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    (Q n).factorization p ≤ Nat.log p (30 * n) := by
  rw [val_Q hp]
  calc
    _ ≤ ∑ _i ∈ Ico 1 (Nat.log p (30 * n) + 1), 1 :=
      sum_le_sum fun _ _ => (weight_spec _).2
    _ = _ := by simp

private theorem prime_dvd_Q {p n : ℕ} (hp : Nat.Prime p)
    (hlo : 5 * n < p) (hhi : p ≤ 30 * n) : p ∣ Q n := by
  rw [hp.dvd_iff_one_le_factorization (Q_pos n).ne', val_Q hp]
  have hlog : 1 ≤ Nat.log p (30 * n) := Nat.le_log_of_pow_le hp.one_lt (by simpa using hhi)
  have h := single_le_sum (f := fun i : ℕ => weight (30 * n / p ^ i))
    (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_iff.mpr hlog⟩)
  simp only [pow_one] at h
  apply le_trans _ h
  have h₁ : 1 ≤ 30 * n / p := (Nat.one_le_div_iff hp.pos).mpr hhi
  have h₂ : 30 * n / p < 6 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  dsimp [weight]
  omega

private theorem primorial_step (n : ℕ) :
    primorial (30 * n) ≤ primorial (5 * n) * Q n := by
  rw [show 30 * n = 5 * n + 25 * n by omega, primorial_add]
  apply Nat.mul_le_mul_left _
  apply Nat.le_of_dvd (Q_pos n)
  refine prod_primes_dvd _ (fun _ h => (mem_filter.mp h).2.prime) ?_
  intro p h
  obtain ⟨hi, hp⟩ := mem_filter.mp h
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hi
  exact prime_dvd_Q hp (by omega) (by omega)

private theorem primorial_mono {u v : ℕ} (h : u ≤ v) : primorial u ≤ primorial v := by
  apply prod_le_prod_of_subset_of_one_le _ (fun _ hp _ => (mem_filter.mp hp).2.pos)
  exact filter_subset_filter _ (range_mono (Nat.succ_le_succ h))

/-! ### Counting each finite place only once

This is a scalar, integer comparison. Unlike a general height inequality,
here the local depths are bounded directly by factorial valuations. Primes
above `2x` occur only once, and those above `2⌊x/L⌋` at most twice. Only
the remaining primes are charged the full height of a prime power.
-/

private theorem log_cube (l : ℕ) (hl : 12 ≤ l) : (l + 2) ^ 3 ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ (2 : ℕ) l]
    have h := Nat.pow_le_pow_left (show 5 * (l + 1 + 2) ≤ 6 * (l + 2) by omega) 3
    rw [mul_pow, mul_pow] at h
    omega

theorem scale_bound (x : ℕ) :
    (2 * x) ^ 2 ≤ 2 ^ (2 * (Nat.log 2 x + 2)) := by
  let l := Nat.log 2 x
  have h : x < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  change _ ≤ 2 ^ (2 * (l + 2))
  rw [Nat.mul_comm 2 (l + 2), Nat.pow_mul, pow_succ' (2 : ℕ) (l + 1)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h.le) _

private theorem small_scale {x : ℕ} (hx : 4096 ≤ x) :
    (2 * x) ^ 2 ≤ (2 * (x / (Nat.log 2 x + 2))) ^ 3 := by
  let L := Nat.log 2 x + 2
  let s := x / L
  have hl : 12 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hx
  have hL : 14 ≤ L := by dsimp [L]; omega
  have hc : L ^ 3 ≤ x :=
    (log_cube _ hl).trans (Nat.pow_log_le_self 2 (by omega : x ≠ 0))
  have hs : L ^ 2 ≤ s := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr (by
    rw [← pow_succ]; exact hc)
  have hs' : 3 ≤ s := by nlinarith only [hL, hs]
  have hxs : x < (s + 1) * L :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < L)).mp (Nat.lt_succ_self s)
  calc
    _ ≤ (2 * ((s + 1) * L)) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hxs.le) 2
    _ = 4 * ((s + 1) ^ 2 * L ^ 2) := by rw [mul_pow, mul_pow]; rfl
    _ ≤ 4 * (2 * s ^ 2 * s) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by nlinarith only [hs']) hs)
    _ = (2 * s) ^ 3 := by ring

/-- Integer height versus its radical under a local prime-power cap.
Only a single factor of each prime is retained in the radical. -/
private theorem height_vs_radical {x m : ℕ} (hx : 4096 ≤ x) (hm : m ≠ 0)
    (hval : ∀ p ∈ m.primeFactors, p ^ m.factorization p ≤ (2 * x) ^ 2) :
    m ≤ 2 ^ (6 * x) * radical m := by
  let L := Nat.log 2 x + 2
  let s := x / L
  let S := m.primeFactors
  have hp (p : ℕ) (h : p ∈ S) : Nat.Prime p := (Nat.mem_primeFactors.mp h).1
  let deep (p : ℕ) := if p ≤ 2 * s then 2 ^ (2 * L) else 1
  let second (p : ℕ) := if p ≤ 2 * x then p else 1
  have hlocal (p : ℕ) (h : p ∈ S) :
      p ^ m.factorization p ≤ deep p * second p * id p := by
    have hpp := (hp p h).pos
    dsimp [deep, second, id]
    by_cases hsmall : p ≤ 2 * s
    · rw [ite_eq_left hsmall]
      apply ((hval p h).trans (scale_bound x)).trans
      apply le_trans _ (Nat.le_mul_of_pos_right _ hpp)
      exact Nat.le_mul_of_pos_right _ (by split <;> omega)
    rw [ite_eq_right hsmall, one_mul]
    by_cases hmid : p ≤ 2 * x
    · rw [ite_eq_left hmid, ← pow_two]
      have hcap : p ^ m.factorization p < p ^ 3 :=
        ((hval p h).trans (small_scale hx)).trans_lt
          (Nat.pow_lt_pow_left (lt_of_not_ge hsmall) (by decide))
      exact Nat.pow_le_pow_right hpp
        (Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (hp p h).one_lt).mp hcap))
    · rw [ite_eq_right hmid, one_mul]
      have hcap : p ^ m.factorization p < p ^ 2 :=
        (hval p h).trans_lt (Nat.pow_lt_pow_left (lt_of_not_ge hmid) (by decide))
      exact (Nat.pow_le_pow_right hpp
        (Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (hp p h).one_lt).mp hcap))).trans_eq
        (pow_one p)
  have hdeep : ∏ p ∈ S, deep p ≤ 2 ^ (2 * x) := by
    dsimp [deep]
    rw [← prod_filter, prod_const, ← pow_mul]
    have hcnt : (S.filter (· ≤ 2 * s)).card ≤ s := by
      apply small_prime_card
      intro p h
      exact ⟨hp p (mem_filter.mp h).1, (mem_filter.mp h).2⟩
    rw [Nat.mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2
      ((Nat.mul_le_mul_left L hcnt).trans (Nat.mul_div_le x L)))
  have hsecond : ∏ p ∈ S, second p ≤ 2 ^ (4 * x) := by
    dsimp [second]
    rw [← prod_filter]
    have sub : S.filter (· ≤ 2 * x) ⊆ (range (2 * x + 1)).filter Nat.Prime := by
      intro p h
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp h).2),
        hp p (mem_filter.mp h).1⟩
    apply le_trans (b := primorial (2 * x))
    · exact prod_le_prod_of_subset_of_one_le sub fun _ h _ => (mem_filter.mp h).2.pos
    · have h := primorial_le_four_pow (2 * x)
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← Nat.mul_assoc] at h
      exact h
  have he : (∏ p ∈ S, p ^ m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm
  calc
    _ = ∏ p ∈ S, p ^ m.factorization p := he.symm
    _ ≤ ∏ p ∈ S, deep p * second p * id p := prod_le_prod hlocal
    _ = (∏ p ∈ S, deep p) * (∏ p ∈ S, second p) * radical m := by
      rw [prod_mul_distrib, prod_mul_distrib]; rfl
    _ ≤ (2 ^ (2 * x) * 2 ^ (4 * x)) * radical m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hdeep hsecond)
    _ = _ := by rw [← pow_add, show 2 * x + 4 * x = 6 * x by omega]

/-- Every binomial coefficient with top index at most `4x²` differs
from its distinct-prime radical by at most a factor `2^(6x)`. -/
theorem binomial_height_radical {x m k : ℕ} (hx : 4096 ≤ x) (hw : m ≤ (2 * x) ^ 2) :
    m.choose k ≤ 2 ^ (6 * x) * radical (m.choose k) := by
  by_cases hm : m.choose k = 0
  · rw [hm]; exact Nat.zero_le _
  by_cases hm0 : m = 0
  · subst m
    by_cases hk : k = 0
    · subst k
      simp only [Nat.choose_zero_right, radical, Nat.primeFactors_one, prod_empty, mul_one]
      exact Nat.one_le_pow _ _ (by decide)
    exact (hm (Nat.choose_eq_zero_of_lt (by omega))).elim
  apply height_vs_radical hx hm
  exact fun _ _ => (Nat.pow_factorization_choose_le (Nat.pos_of_ne_zero hm0)).trans hw

/-- A radical comparison for the integral factorial ratio. -/
theorem Q_height_radical {x n : ℕ} (hx : 4096 ≤ x) (hw : 30 * n ≤ (2 * x) ^ 2) :
    Q n ≤ 2 ^ (6 * x) * radical (Q n) := by
  apply height_vs_radical hx (Q_pos n).ne'
  intro p h
  have hp := (Nat.mem_primeFactors.mp h).1
  apply Nat.pow_le_of_le_log (by nlinarith : (2 * x) ^ 2 ≠ 0)
  exact (val_Q_le_log hp n).trans (Nat.log_mono_right hw)

private theorem radical_Q_le (n : ℕ) : radical (Q n) ≤ primorial (30 * n) := by
  have sub : (Q n).primeFactors ⊆ (range (30 * n + 1)).filter Nat.Prime := by
    intro p h
    obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp h
    have hle : 1 ≤ Nat.log p (30 * n) :=
      ((hp.dvd_iff_one_le_factorization hn).mp hd).trans (val_Q_le_log hp n)
    have hbound := Nat.pow_le_of_le_log (by
      intro he
      rw [he, Nat.log_zero_right] at hle
      omega : 30 * n ≠ 0) hle
    rw [pow_one] at hbound
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hbound), hp⟩
  exact prod_le_prod_of_subset_of_one_le sub fun _ h _ => (mem_filter.mp h).2.pos

private def A (n : ℕ) := (30 * n + 1) * (30 * n + 7) * (30 * n + 11) * (30 * n + 13) *
    (30 * n + 17) * (30 * n + 19) * (30 * n + 23) * (30 * n + 29)

private def B (n : ℕ) := (30 * n + 6) * (30 * n + 10) * (30 * n + 12) * (30 * n + 15) *
    (30 * n + 18) * (30 * n + 20) * (30 * n + 24) * (30 * n + 30)

/-- Exponential growth base of the factorial ratio. -/
def C : ℕ := 1007769600000

set_option maxHeartbeats 2600000 in
private theorem ratio_step (n : ℕ) : Q (n + 1) * B n = C * Q n * A n := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (bot_pos (n + 1)) (bot_pos n))
  calc
    _ = top (n + 1) * bot n * B n := by rw [← Q_mul]; ring
    _ = C * top n * bot (n + 1) * A n := by
      unfold top bot A B C
      simp only [Nat.mul_add, Nat.mul_one, Nat.factorial_succ]
      ring
    _ = _ := by rw [← Q_mul]; ring

private theorem B_pos (n : ℕ) : 0 < B n := by
  unfold B
  repeat' first | apply Nat.mul_pos | omega

private theorem A_le_B (n : ℕ) : A n ≤ B n := by
  unfold A B
  repeat' first | apply Nat.mul_le_mul | omega

private theorem weighted_B_le_A (n : ℕ) : n ^ 8 * B n ≤ (n + 1) ^ 8 * A n := by
  have ha : (30 * n) ^ 8 ≤ A n := by
    unfold A
    simp only [pow_succ, pow_zero, one_mul]
    repeat' first | apply Nat.mul_le_mul | omega
  have hb : B n ≤ (30 * (n + 1)) ^ 8 := by
    unfold B
    simp only [pow_succ, pow_zero, one_mul]
    repeat' first | apply Nat.mul_le_mul | omega
  calc
    _ ≤ n ^ 8 * (30 * (n + 1)) ^ 8 := Nat.mul_le_mul_left _ hb
    _ = (n + 1) ^ 8 * (30 * n) ^ 8 := by rw [← mul_pow, ← mul_pow]; congr 1; ring
    _ ≤ _ := Nat.mul_le_mul_left _ ha

theorem Q_le_C (n : ℕ) : Q n ≤ C ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_right _ (B_pos n)
    rw [ratio_step, pow_succ']
    exact Nat.mul_le_mul (Nat.mul_le_mul_left C ih) (A_le_B n)

theorem C_le_Q {n : ℕ} (hn : 1 ≤ n) : C ^ n ≤ C * (n ^ 8 * Q n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [pow_one, one_pow, one_mul]
    exact Nat.le_mul_of_pos_right _ (Q_pos _)
  | succ n hn ih =>
    have hg : C * (n ^ 8 * Q n) ≤ (n + 1) ^ 8 * Q (n + 1) := by
      apply Nat.le_of_mul_le_mul_right _ (B_pos n)
      calc
        _ = n ^ 8 * B n * (C * Q n) := by ring
        _ ≤ (n + 1) ^ 8 * A n * (C * Q n) :=
          Nat.mul_le_mul_right _ (weighted_B_le_A n)
        _ = (n + 1) ^ 8 * (Q (n + 1) * B n) := by rw [ratio_step]; ring
        _ = _ := by rw [mul_assoc]
    rw [pow_succ']
    exact Nat.mul_le_mul_left C (ih.trans hg)

private theorem primorial_Q_bound (n : ℕ) :
    primorial (30 * n) ^ 5 ≤ C ^ (6 * n + 5 * (Nat.log 2 n + 1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 1
    · apply (Nat.pow_le_pow_left (primorial_le_four_pow _) 5).trans
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> decide
    let m := (n + 5) / 6
    have hm : 0 < m := by dsimp [m]; omega
    have hmn : m * 2 ≤ n := by dsimp [m]; omega
    have hmlog : Nat.log 2 m + 1 ≤ Nat.log 2 n := by
      rw [← Nat.log_mul_base (by decide : 1 < 2) hm.ne']
      exact Nat.log_mono_right hmn
    have hsmall' : 5 * n ≤ 30 * m := by dsimp [m]; omega
    calc
      _ ≤ (primorial (5 * n) * Q n) ^ 5 := Nat.pow_le_pow_left (primorial_step n) _
      _ ≤ C ^ (6 * m + 5 * (Nat.log 2 m + 1)) * (C ^ n) ^ 5 := by
        rw [mul_pow]
        exact Nat.mul_le_mul ((Nat.pow_le_pow_left (primorial_mono hsmall') _).trans
          (ih m (by omega))) (Nat.pow_le_pow_left (Q_le_C n) _)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        have : 6 * m ≤ n + 5 := by dsimp [m]; omega
        exact Nat.pow_le_pow_right (by decide) (by omega)

/-- An elementary upper bound for the product of primes through `m`.
Taking the fifth power keeps the exponent integral. -/
theorem primorial_power_bound (m : ℕ) :
    primorial m ^ 5 ≤ 2 ^ (8 * m + 200 * Nat.log 2 (m + 1) + 432) := by
  let a := (m + 29) / 30
  have ha : m ≤ 30 * a := by dsimp [a]; omega
  have ha' : 30 * a ≤ m + 29 := by dsimp [a]; omega
  have hal : Nat.log 2 a ≤ Nat.log 2 (m + 1) := Nat.log_mono_right (by omega)
  calc
    _ ≤ primorial (30 * a) ^ 5 := Nat.pow_le_pow_left (primorial_mono ha) _
    _ ≤ C ^ (6 * a + 5 * (Nat.log 2 a + 1)) := primorial_Q_bound a
    _ ≤ (2 ^ 40) ^ (6 * a + 5 * (Nat.log 2 a + 1)) :=
      Nat.pow_le_pow_left (by decide : C ≤ 2 ^ 40) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

set_option exponentiation.threshold 279 in
private theorem exponent_compare {a b e : ℕ}
    (h : C ^ a ≤ C ^ b * 2 ^ e) : 279 * a ≤ 279 * b + 7 * e := by
  by_cases hab : a ≤ b
  · omega
  have hc : C ^ (a - b) ≤ 2 ^ e := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < C) (n := b))
    rw [← pow_add, Nat.add_sub_of_le (by omega : b ≤ a)]
    exact h
  have he : 2 ^ (279 * (a-b)) ≤ 2 ^ (7*e) := by
    calc
      _ = (2^279)^(a-b) := Nat.pow_mul _ _ _
      _ ≤ (C^7)^(a-b) := Nat.pow_le_pow_left (by decide) _
      _ = (C^(a-b))^7 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      _ ≤ (2^e)^7 := Nat.pow_le_pow_left hc _
      _ = _ := by rw [← Nat.pow_mul, Nat.mul_comm e 7]
  rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at he
  omega

private theorem primorial_block {x y m r : ℕ}
    (hx : x ≤ y) (hm : m ≤ y ^ 2) (hr : y ^ 2 ≤ 2 ^ r) :
    primorial m ≤ primorial (x ^ 2) * (2 ^ r) ^ (blockPrimes x y).card := by
  have hxy := Nat.pow_le_pow_left hx 2
  apply (primorial_mono hm).trans
  have h := primorial_add (x ^ 2) (y ^ 2 - x ^ 2)
  rw [Nat.add_sub_of_le hxy] at h
  rw [h]
  apply Nat.mul_le_mul_left _
  let T := (Ico (x ^ 2 + 1) (y ^ 2 + 1)).filter Nat.Prime
  have hT : T ⊆ blockPrimes x y := by
    intro p hp
    obtain ⟨hp', hpr⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hp'
    have hne : p ≠ y ^ 2 := by
      intro he
      rw [he] at hpr
      exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) hpr
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, hpr⟩
  calc
    _ ≤ ∏ _p ∈ T, 2 ^ r := by
      apply prod_le_prod
      intro p hp
      exact (Nat.lt_succ_iff.mp (mem_Ico.mp (mem_filter.mp hp).1).2).trans hr
    _ = (2 ^ r) ^ T.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (card_le_card hT)

private theorem weighted_block {x y z a b r : ℕ}
    (hz : 4096 ≤ z) (hxy : x ≤ y) (hy : y ≤ 2 * z) (ha : x ^ 2 ≤ 30 * a)
    (hb : 1 ≤ b) (hb' : 30 * b ≤ y ^ 2) (hr : y ^ 2 ≤ 2 ^ r) :
    279 * (5 * b) ≤ 279 * (5 + (6 * a + 5 * (Nat.log 2 a + 1))) +
      7 * (30 * z + 40 * r + 5 * r * (blockPrimes x y).card) := by
  let d := (blockPrimes x y).card
  let P := primorial (30 * a)
  have hw : 30 * b ≤ (2 * z) ^ 2 := hb'.trans (Nat.pow_le_pow_left hy _)
  have hrad : radical (Q b) ≤ P * (2 ^ r) ^ d :=
    (radical_Q_le b).trans ((primorial_block hxy hb' hr).trans
      (Nat.mul_le_mul_right _ (primorial_mono ha)))
  have hQ : Q b ≤ 2 ^ (6 * z) * (P * (2 ^ r) ^ d) :=
    (Q_height_radical hz hw).trans (Nat.mul_le_mul_left _ hrad)
  have hb2 : b ≤ 2 ^ r := (show b ≤ y ^ 2 by omega).trans hr
  have hc : C ^ b ≤ C * P * 2 ^ (6 * z + r * 8 + r * d) := by
    calc
      _ ≤ C * (b ^ 8 * Q b) := C_le_Q hb
      _ ≤ C * ((2 ^ r) ^ 8 * (2 ^ (6 * z) * (P * (2 ^ r) ^ d))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hb2 _) hQ)
      _ = _ := by
        rw [pow_add, pow_add, pow_mul _ r 8, pow_mul _ r d]
        ring
  apply exponent_compare
  calc
    _ = (C ^ b) ^ 5 := by rw [← pow_mul, Nat.mul_comm b 5]
    _ ≤ (C * P * 2 ^ (6 * z + r * 8 + r * d)) ^ 5 := Nat.pow_le_pow_left hc _
    _ = C ^ 5 * P ^ 5 * 2 ^ (30 * z + 40 * r + 5 * r * d) := by
      rw [mul_pow, mul_pow, ← pow_mul, show (6 * z + r * 8 + r * d) * 5 =
        30 * z + 40 * r + 5 * r * d by ring]
    _ ≤ _ := by
      rw [pow_add C 5]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (primorial_Q_bound a))

/-- Count a block of windows on an independent upper scale `z`, so
the width of the block need not be bounded by its starting index. -/
theorem scale_block_mass {x y z : ℕ} (hx : 4096 ≤ x) (hxz : x ≤ z) (hy : y ≤ 2 * z) :
    465 * y ^ 2 ≤ 558 * x ^ 2 + 2300 * z +
      700 * (Nat.log 2 z + 2) * (blockPrimes x y).card := by
  have hz := hx.trans hxz
  rcases le_total x y with hxy | hyx
  · let a := (x ^ 2 + 29) / 30
    let b := y ^ 2 / 30
    let L := Nat.log 2 z + 2
    let r := 2 * L
    have hs := Nat.pow_le_pow_left hx 2
    have hxy2 := Nat.pow_le_pow_left hxy 2
    have ha : x ^ 2 ≤ 30 * a := by dsimp [a]; omega
    have ha' : 30 * a ≤ x ^ 2 + 29 := by dsimp [a]; omega
    have hb : 1 ≤ b := by dsimp [b]; omega
    have hb' : 30 * b ≤ y ^ 2 := by dsimp [b]; omega
    have hb'' : y ^ 2 ≤ 30 * b + 29 := by dsimp [b]; omega
    have hr : y ^ 2 ≤ 2 ^ r := (Nat.pow_le_pow_left hy 2).trans (scale_bound _)
    have hla : Nat.log 2 a ≤ r := by
      have har : a ≤ 2 ^ r := (show a ≤ y ^ 2 by omega).trans hr
      have h := Nat.log_mono_right (b := 2) har
      rwa [Nat.log_pow (by decide : 1 < 2)] at h
    have hl := weighted_block hz hxy hy ha hb hb' hr
    have hlx : 196 * L ≤ z := by
      have hl' : 12 ≤ Nat.log 2 z := Nat.le_log_of_pow_le (by decide) hz
      have hc : L ^ 3 ≤ z :=
        (log_cube _ hl').trans (Nat.pow_log_le_self 2 (by omega : z ≠ 0))
      rw [pow_succ] at hc
      exact (Nat.mul_le_mul_right L (Nat.pow_le_pow_left (by dsimp [L]; omega : 14 ≤ L) 2)).trans hc
    change _ ≤ _ + 700 * L * (blockPrimes x y).card
    dsimp [r] at hl hla
    nlinarith only [ha', hb'', hla, hl, hlx, hz, Nat.zero_le (L * (blockPrimes x y).card)]
  · have := Nat.pow_le_pow_left hyx 2
    omega

/-- Uniform prime-count inequality for nearby squares. In particular
the cost of discarding all repeated prime contacts is only linear in `x`,
not of order `x log x`. Retain the factor `C⁷ ≥ 2²⁷⁹` before aggregation. -/
theorem square_block_mass {x y : ℕ} (hx : 4096 ≤ x) (hy : y ≤ 2 * x) :
    465 * y ^ 2 ≤ 558 * x ^ 2 + 2300 * x +
      700 * (Nat.log 2 x + 2) * (blockPrimes x y).card :=
  scale_block_mass hx le_rfl hy

/-- Transfer a block count to one prime-rich window.  Here `d` is the
reciprocal relative width, including the one-sided rounding allowance. -/
theorem some_rich_of_mass {x y d k : ℕ}
    (hy : d * (y - x) ≤ x + (d - 1))
    (hm : x * (x + (d - 1)) < d * k * (Nat.log 2 x + 2) * (blockPrimes x y).card) :
    ∃ n ∈ Ico x y, x < k * (Nat.log 2 x + 2) * (windowPrimes n).card := by
  by_contra hc
  have hcap : d * k * (Nat.log 2 x + 2) * (blockPrimes x y).card ≤ (y - x) * (d * x) := by
    rw [block_card_eq_sum, mul_sum]
    calc
      _ ≤ ∑ _n ∈ Ico x y, d * x := by
        refine sum_le_sum fun n hn => ?_
        rw [Nat.mul_assoc d k, Nat.mul_assoc d]
        exact Nat.mul_le_mul_left d (le_of_not_gt fun h => hc ⟨n, hn, h⟩)
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, Nat.card_Ico]
  nlinarith only [hm, hcap, Nat.mul_le_mul_right x hy]

/-- Indices whose windows meet the density threshold `x/(k(⌊log₂ x⌋+2))`. -/
def richBlock (x y k : ℕ) : Finset ℕ :=
  (Ico x y).filter fun n => x ≤ k * (Nat.log 2 x + 2) * (windowPrimes n).card

/-- A pointwise sieve cap spreads block mass across distinct windows. -/
theorem rich_density_of_mass {x y d k : ℕ} (hy : y ≤ 2 * x)
    (hw : d * (y - x) ≤ x + (d - 1))
    (hm : x * (x + (d - 1)) < d * k * (Nat.log 2 x + 2) * (blockPrimes x y).card) :
    x < d * (2 * k * 17) * (richBlock x y (2 * k)).card := by
  let L := Nat.log 2 x + 2
  have hcap : 2 * k * L * (blockPrimes x y).card ≤
      (y - x) * x + (richBlock x y (2 * k)).card * (2 * k * 17 * x) := by
    rw [block_card_eq_sum, mul_sum]
    calc
      _ ≤ ∑ n ∈ Ico x y, (x + if x ≤ 2 * k * L * (windowPrimes n).card then
          2 * k * 17 * x else 0) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hl, hu⟩ := mem_Ico.mp hn
        have hnup : L * (windowPrimes n).card ≤ 17 * x :=
          Density.band_pointwise_cap (mem_Ico.mpr ⟨hl, hu.trans_le hy⟩)
        split
        · rw [Nat.mul_assoc (2 * k), Nat.mul_assoc (2 * k)]
          exact (Nat.mul_le_mul_left _ hnup).trans (Nat.le_add_left _ _)
        · omega
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ico,
          Nat.nsmul_eq_mul, Nat.nsmul_eq_mul]
        rfl
  change _ < d * k * L * (blockPrimes x y).card at hm
  apply Nat.lt_of_mul_lt_mul_right (a := x)
  nlinarith only [hm, Nat.mul_le_mul_left d hcap, Nat.mul_le_mul_right x hw,
    Nat.zero_le (x * (d - 1))]

/-- For every `x ≥ 4096`, a window with more than
`x/(4(⌊log₂ x⌋+2))` distinct primes lies within `x/8` of that index. -/
theorem prime_rich_eighth_block {x : ℕ} (hx : 4096 ≤ x) :
    ∃ n : ℕ, x ≤ n ∧ 8 * n < 9 * x ∧
      x < 4 * (Nat.log 2 x + 2) * (windowPrimes n).card := by
  let y := (9 * x + 7) / 8
  have hy : y ≤ 2 * x := by dsimp [y]; omega
  have hs : 9 * x ≤ 8 * y := by dsimp [y]; omega
  have hm : x * (x + 7) < 32 * (Nat.log 2 x + 2) * (blockPrimes x y).card := by
    nlinarith only [square_block_mass hx hy, Nat.pow_le_pow_left hs 2,
      Nat.mul_le_mul_right x hx, hx]
  obtain ⟨n, hn, hc⟩ := some_rich_of_mass (x := x) (y := y) (d := 8) (k := 4)
    (by dsimp [y]; omega) hm
  obtain ⟨hl, hu⟩ := mem_Ico.mp hn
  exact ⟨n, hl, by dsimp [y] at hu; omega, hc⟩

/-- Prime mass in the block `x ≤ n < 11x/10`. -/
theorem tenth_block_mass {x : ℕ} (hx : 4096 ≤ x) :
    x * (x + 9) < 200 * (Nat.log 2 x + 2) * (blockPrimes x ((11 * x + 9) / 10)).card := by
  let y := (11 * x + 9) / 10
  have hy : y ≤ 2 * x := by dsimp [y]; omega
  have hs : 11 * x ≤ 10 * y := by dsimp [y]; omega
  change _ < 200 * (Nat.log 2 x + 2) * (blockPrimes x y).card
  nlinarith only [square_block_mass hx hy, Nat.pow_le_pow_left hs 2,
    Nat.mul_le_mul_right x hx, hx]

/-- At least one of the indices `x ≤ n < 11x/10` has more than
`x/(20(⌊log₂ x⌋+2))` distinct primes between its consecutive squares. -/
theorem prime_rich_tenth_block {x : ℕ} (hx : 4096 ≤ x) :
    ∃ n : ℕ, x ≤ n ∧ 10 * n < 11 * x ∧
      x < 20 * (Nat.log 2 x + 2) * (windowPrimes n).card := by
  obtain ⟨n, hn, hc⟩ := some_rich_of_mass (x := x) (y := (11 * x + 9) / 10)
    (d := 10) (k := 20) (by omega) (tenth_block_mass hx)
  obtain ⟨hl, hu⟩ := mem_Ico.mp hn
  exact ⟨n, hl, by omega, hc⟩

/-- Indices in a tenth-width block whose windows have at least
`x/(40(⌊log₂ x⌋+2))` distinct primes. -/
def richTenth (x : ℕ) : Finset ℕ := richBlock x ((11 * x + 9) / 10) 40

/-- A positive fraction of the windows in each tenth-width block are prime-rich. -/
theorem rich_tenth_density {x : ℕ} (hx : 4096 ≤ x) :
    x < 6800 * (richTenth x).card :=
  rich_density_of_mass (x := x) (y := (11 * x + 9) / 10) (d := 10) (k := 20)
    (by omega) (by omega) (tenth_block_mass hx)

/-- **All scales.** At least `x/6800` indices `x ≤ n < 11x/10` have
a prime in their open square window, including below the analytic cutoff. -/
theorem occupied_tenth_density (x : ℕ) :
    x ≤ 6800 * ((Ico x ((11 * x + 9) / 10)).filter
      (fun n => (windowPrimes n).Nonempty)).card := by
  by_cases hx : 4096 ≤ x
  · apply (rich_tenth_density hx).le.trans
    apply Nat.mul_le_mul_left _
    apply card_le_card
    intro n hn
    obtain ⟨hi, hrich⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hi, card_pos.mp ?_⟩
    by_contra hzero
    rw [show (windowPrimes n).card = 0 by omega, mul_zero] at hrich
    omega
  by_cases hp : 1 ≤ x
  · have hh := (holdsWithin_up_to_65536 x hp (by omega)).holdsAt
    have hmem : x ∈ (Ico x ((11 * x + 9) / 10)).filter
        (fun n => (windowPrimes n).Nonempty) :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, holdsAt_iff_windowPrimes_nonempty.mp hh⟩
    have := Finset.card_pos.mpr ⟨x, hmem⟩
    omega
  omega

end Legendre.Chebyshev
