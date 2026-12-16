import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An elementary lower sieve with a finite relative error

For every interval of length x and every set S of primes at most 2^k,
the number of survivors differs from x times the product density by
a relative error at most 2^(-s), provided x ≥ 2^(k (24+s)).

The argument uses the one-prime decomposition of the sieve tree (compare
OpenAI, *A quadratic bound for Jacobsthal's function*, § "The decreasing-prime tree").
We bound an entire top shell at a time. The sum of the reciprocal primes in
each such shell is at most 1/6 by the central binomial coefficient bound,
with the bottom shells checked directly by a small factorial wheel.
In the top shell the child loses one unit of precision; dropping the entire
shell gains one. The two bounds close by the inequality 5 V(low) ≤ 6 V(S).

All comparisons are over the rationals. No asymptotic result is assumed.
-/

open Finset
namespace Legendre.Rough

/-- Numbers in the half-open interval (a,b] avoiding every prime from S. -/
def sift (S : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  (Ioc a b).filter (fun m => ∀ p ∈ S, ¬p ∣ m)

/-- The density of the surviving residue classes. -/
def density (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 - 1 / (p : ℚ))

private def primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

private theorem density_pos {S : Finset ℕ} (hS : primes S) : 0 < density S := by
  refine prod_pos fun p hp => sub_pos.mpr ?_
  have h : (1 : ℚ) < p := by exact_mod_cast (hS p hp).one_lt
  exact ((div_lt_iff₀ (zero_lt_one.trans h)).mpr (by simpa using h))

private theorem density_le_one {S : Finset ℕ} (hS : primes S) : density S ≤ 1 := by
  apply prod_le_one
  · intro p hp
    have h : (1 : ℚ) < p := by exact_mod_cast (hS p hp).one_lt
    exact (sub_pos.mpr ((div_lt_iff₀ (zero_lt_one.trans h)).mpr (by simpa using h))).le
  · intro p _
    apply sub_le_self
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)

private theorem density_insert {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) :
    density (insert p S) = (1 - 1 / (p : ℚ)) * density S := by
  simp only [density, prod_insert hp]

private theorem density_lower {S : Finset ℕ} (hS : primes S) :
    1 ≤ 2 ^ S.card * density S := by
  induction S using Finset.induction_on with
  | empty => simp [density]
  | @insert p S hp ih =>
    have h : (2 : ℚ) ≤ p := by exact_mod_cast (hS p (mem_insert_self _ _)).two_le
    have hS' : primes S := fun q hq => hS q (mem_insert_of_mem hq)
    have h1 : (1 : ℚ) ≤ 2 * (1 - 1 / (p : ℚ)) := by
      have hh : (1 : ℚ) / p ≤ 1 / 2 := by gcongr
      linarith
    rw [card_insert_of_notMem hp, pow_succ, density_insert hp]
    have h2 := mul_le_mul (ih hS') h1 (by norm_num) (le_trans zero_le_one (ih hS'))
    linarith

private theorem sift_mono {S T : Finset ℕ} (h : T ⊆ S) (a b : ℕ) :
    (sift S a b).card ≤ (sift T a b).card := by
  apply card_le_card
  intro m hm
  obtain ⟨h1,h2⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨h1, fun p hp => h2 p (h hp)⟩

private theorem sift_insert {S : Finset ℕ} {p : ℕ} (hS : primes S)
    (hpp : Nat.Prime p) (hp : p ∉ S) (a b : ℕ) :
    (sift (insert p S) a b).card + (sift S (a / p) (b / p)).card = (sift S a b).card := by
  have E : sift (insert p S) a b = (sift S a b).filter (fun m => ¬p ∣ m) := by
    ext m
    simp only [sift, mem_filter, forall_mem_insert]
    exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩, fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
  have D : (sift S (a / p) (b / p)).card = ((sift S a b).filter (p ∣ ·)).card := by
    refine card_bij (fun k _ => k * p) ?_ ?_ ?_
    · intro k hk
      obtain ⟨⟨lo,hi⟩,h⟩ : (a / p < k ∧ k ≤ b / p) ∧ ∀ q ∈ S, ¬q ∣ k := by
        simpa only [sift, mem_filter, mem_Ioc] using hk
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hpp.pos).mp lo,
        (Nat.le_div_iff_mul_le hpp.pos).mp hi⟩, ?_⟩, dvd_mul_left _ _⟩
      intro q hq hdiv
      rcases (hS q hq).dvd_mul.mp hdiv with h1|h1
      · exact h q hq h1
      · exact hp ((Nat.prime_dvd_prime_iff_eq (hS q hq) hpp).mp h1 ▸ hq)
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hpp.pos he
    · intro m hm
      obtain ⟨⟨hm,havoid⟩,hd⟩ : (m ∈ Ioc a b ∧ ∀ q ∈ S, ¬q ∣ m) ∧ p ∣ m := by
        simpa only [sift, mem_filter] using hm
      obtain ⟨k,rfl⟩ := hd
      rw [mul_comm] at hm havoid ⊢
      refine ⟨k, mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hpp.pos).mpr (mem_Ioc.mp hm).1,
        (Nat.le_div_iff_mul_le hpp.pos).mpr (mem_Ioc.mp hm).2⟩,
        fun q hq hd => havoid q hq (dvd_mul_of_dvd_left hd p)⟩, rfl⟩
  rw [E, D, add_comm]
  exact card_filter_add_card_filter_not _

/-- A reference width within one of the interval length. This formulation
allows exact scaling under division by a sieve prime. -/
private def aligned (a b : ℕ) (x : ℚ) : Prop := a ≤ b ∧ |(b : ℚ) - a - x| ≤ 1

private theorem aligned_div {a b p : ℕ} {x : ℚ} (h : aligned a b x) (hp : 0 < p) :
    aligned (a / p) (b / p) (x / p) := by
  refine ⟨Nat.div_le_div_right h.1, ?_⟩
  have h1 : (a / p : ℕ) * (p : ℚ) ≤ a := by exact_mod_cast Nat.div_mul_le_self a p
  have h2 : (b / p : ℕ) * (p : ℚ) ≤ b := by exact_mod_cast Nat.div_mul_le_self b p
  have h3 : (a : ℚ) + 1 ≤ (a / p : ℕ) * (p : ℚ) + p := by exact_mod_cast Nat.lt_div_mul_add hp
  have h4 : (b : ℚ) + 1 ≤ (b / p : ℕ) * (p : ℚ) + p := by exact_mod_cast Nat.lt_div_mul_add hp
  have h5 : (0 : ℚ) < p := by exact_mod_cast hp
  have h6 := abs_le.mp h.2
  rw [abs_le]
  constructor <;> field_simp <;> linarith

private def error (S : Finset ℕ) (a b : ℕ) (x : ℚ) : ℚ :=
  |((sift S a b).card : ℚ) - x * density S|

private theorem error_insert {S : Finset ℕ} {p : ℕ} (hS : primes S)
    (hpp : Nat.Prime p) (hp : p ∉ S) (a b : ℕ) (x : ℚ) :
    error (insert p S) a b x ≤ error S a b x + error S (a / p) (b / p) (x / p) := by
  unfold error
  rw [density_insert hp]
  have h : ((sift (insert p S) a b).card : ℚ) + (sift S (a / p) (b / p)).card =
      (sift S a b).card := by exact_mod_cast sift_insert hS hpp hp a b
  rw [← h]
  refine le_trans (le_of_eq ?_) (abs_sub _ _)
  congr 1
  ring

private theorem error_crude {S : Finset ℕ} (hS : primes S)
    {a b : ℕ} {x : ℚ} (h : aligned a b x) : error S a b x ≤ 2 ^ S.card := by
  induction S using Finset.induction_on generalizing a b x with
  | empty =>
    simpa only [error, sift, density, notMem_empty, false_implies, implies_true, filter_true,
      Nat.card_Ioc, Nat.cast_sub h.1, prod_empty, mul_one, card_empty, pow_zero] using h.2
  | @insert p S hp ih =>
    have hS' : primes S := fun q hq => hS q (mem_insert_of_mem hq)
    have hpp := hS p (mem_insert_self _ _)
    rw [card_insert_of_notMem hp, pow_succ]
    exact (error_insert hS' hpp hp a b x).trans (by
      linarith [ih hS' h, ih hS' (aligned_div h hpp.pos)])

/-- Recursive wheel used only for the finitely many bottom shells.
A prime above r is coprime to r!. -/
private def wheel : ℕ → ℕ
  | 0 => 0
  | n + 1 => wheel n + if n + 1 ≤ 8 ∨
      (n + 1 ≤ 64 ∧ Nat.gcd (n+1) (Nat.factorial 8) = 1) ∨
      Nat.gcd (n+1) (Nat.factorial 64) = 1 then 1 else 0

private theorem wheel_step (n : ℕ) :
    wheel n + (if Nat.Prime (n+1) then 1 else 0) ≤ wheel (n+1) := by
  rw [wheel]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    apply h2
    by_cases h : n+1 ≤ 8
    · exact Or.inl h
    by_cases h' : n+1 ≤ 64
    · exact Or.inr (Or.inl ⟨h', (Nat.coprime_factorial_iff h1.ne_one).mpr
        (by rw [h1.minFac_eq]; omega)⟩)
    exact Or.inr (Or.inr ((Nat.coprime_factorial_iff h1.ne_one).mpr
        (by rw [h1.minFac_eq]; omega)))
  · omega
  · omega

private theorem wheel_upper {a b : ℕ} (h : a ≤ b) :
    ((Ioc a b).filter Nat.Prime).card + wheel a ≤ wheel b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have e : Ioc a (b+1) = insert (b+1) (Ioc a b) := by
      ext p
      simp only [mem_Ioc, mem_insert]
      omega
    rw [e, filter_insert]
    have w := wheel_step b
    have ne : b+1 ∉ (Ioc a b).filter Nat.Prime := by simp
    split_ifs at w ⊢ with hp
    · rw [card_insert_of_notMem ne]
      omega
    · omega

set_option maxRecDepth 8192 in
private theorem small_wheel {k : ℕ} (hk : k ≤ 9) :
    wheel (2 ^ k) ≤ 12 * k + if k = 0 then 1 else 0 := by
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem shell_wheel {j : ℕ} (hj : 9 ≤ j) (hu : j ≤ 11) :
    6 * (wheel (2 ^ (j+1)) - wheel (2 ^ j)) ≤ 2 ^ j := by
  have : j=9 ∨ j=10 ∨ j=11 := by omega
  rcases this with rfl|rfl|rfl <;> decide +kernel

private theorem small_card {S : Finset ℕ} (hS : primes S)
    {k : ℕ} (hk : 0 < k) (hu : k ≤ 9) (hb : ∀ p ∈ S, p ≤ 2 ^ k) :
    S.card ≤ 12 * k := by
  have h : S ⊆ (Ioc 0 (2 ^ k)).filter Nat.Prime := fun p hp =>
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hS _ hp).pos, hb _ hp⟩, hS _ hp⟩
  have u := small_wheel hu
  rw [if_neg hk.ne'] at u
  have h2 := wheel_upper (Nat.zero_le (2 ^ k))
  exact (card_le_card h).trans (by omega)

private theorem shell_card {S : Finset ℕ} (hS : primes S) {j : ℕ}
    (hb : ∀ p ∈ S, 2 ^ j < p ∧ p ≤ 2 ^ (j+1)) : j * S.card ≤ 2 * 2 ^ j := by
  let y := 2 ^ j
  have h1 : y ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← prod_const]
    exact prod_le_prod (fun p _ => Nat.zero_le _) (fun p hp => (hb p hp).1.le)
  have h2 : (∏ p ∈ S, p) ∣ (y+y).choose y := by
    apply prod_primes_dvd _ (fun p hp => (hS p hp).prime)
    intro p hp
    obtain ⟨lo,hi⟩ := hb p hp
    apply (hS p hp).dvd_choose_add lo lo
    simpa only [y, pow_succ, mul_two] using hi
  have h3 := h1.trans ((Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right y y)) h2).trans
    (Nat.choose_le_two_pow (y+y) y))
  rw [← pow_mul] at h3
  rw [two_mul]
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp h3

private theorem shell_sum {S : Finset ℕ} (hS : primes S)
    {l j : ℕ} (hl : 0 < l) (hj : l ≤ j)
    (hb : ∀ p ∈ S, 2 ^ j < p ∧ p ≤ 2 ^ (j+1)) :
    (∑ p ∈ S, 1 / (p : ℚ)) ≤ 2 / l := by
  have hh : l * S.card ≤ 2 * 2 ^ j := (Nat.mul_le_mul_right _ hj).trans (shell_card hS hb)
  calc
    _ ≤ ∑ _p ∈ S, 1 / ((2:ℚ) ^ j) := by
      refine sum_le_sum fun p hp => ?_
      gcongr
      exact_mod_cast (hb p hp).1.le
    _ = (S.card : ℚ) / 2^j := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ 2 / l := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm]
      exact_mod_cast hh

private theorem range_sum {l k : ℕ} (hl : 0 < l) (hk : l ≤ k)
    {S : Finset ℕ} (hS : primes S) (hb : ∀ p ∈ S, 2 ^ l < p ∧ p ≤ 2 ^ k) :
    (∑ p ∈ S, 1 / (p : ℚ)) ≤ (k-l : ℕ) * (2 / (l : ℚ)) := by
  induction k, hk using Nat.le_induction generalizing S with
  | base =>
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (hb p hp).1.not_ge (hb p hp).2
    simp [e]
  | succ k hk ih =>
    rw [← sum_filter_add_sum_filter_not S (· ≤ 2^k)]
    have h1 := ih (S := S.filter (· ≤ 2^k)) (fun p hp => hS p (mem_filter.mp hp).1)
      (fun p hp => ⟨(hb p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
    have h2 := shell_sum (S := S.filter (fun p => ¬ p ≤ 2^k))
      (fun p hp => hS p (mem_filter.mp hp).1) hl hk
      (fun p hp => ⟨lt_of_not_ge (mem_filter.mp hp).2, (hb p (mem_filter.mp hp).1).2⟩)
    rw [show k+1-l = k-l+1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add h1 h2

private def lower (k : ℕ) := k - max 1 (k / 13)

private theorem lower_props {k : ℕ} (hk : 10 ≤ k) :
    0 < lower k ∧ lower k < k ∧ lower k ≤ 24 * (k - lower k) := by
  unfold lower
  omega

private theorem top_sum {k : ℕ} (hk : 10 ≤ k)
    {S : Finset ℕ} (hS : primes S) (hb : ∀ p ∈ S, 2 ^ lower k < p ∧ p ≤ 2 ^ k) :
    (∑ p ∈ S, 1 / (p : ℚ)) ≤ 1 / 6 := by
  obtain ⟨h1,h2,_⟩ := lower_props hk
  by_cases hu : k ≤ 12
  · have he : k = lower k + 1 := by unfold lower; omega
    have h3 := shell_wheel (j := lower k) (by omega) (by omega)
    rw [← he] at h3
    have h4 : S ⊆ (Ioc (2 ^ lower k) (2 ^ k)).filter Nat.Prime :=
      fun p hp => mem_filter.mpr ⟨mem_Ioc.mpr (hb _ hp), hS _ hp⟩
    have h5 := wheel_upper (Nat.pow_le_pow_right (by decide : 0 < 2) h2.le)
    have h6 : S.card * 6 ≤ 2 ^ lower k := by have := card_le_card h4; omega
    calc
      _ ≤ ∑ _p ∈ S, 1 / ((2:ℚ) ^ lower k) := by
        refine sum_le_sum fun p hp => ?_
        gcongr
        exact_mod_cast (hb p hp).1.le
      _ = (S.card : ℚ) / 2^lower k := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      _ ≤ 1 / 6 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast h6
  · refine (range_sum h1 h2.le hS hb).trans ?_
    have h3 : (k-lower k) * 2 * 6 ≤ lower k := by unfold lower; omega
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast h3

private theorem union_bound {S : Finset ℕ} (hS : primes S) :
    1 - (∑ p ∈ S, 1 / (p : ℚ)) ≤ density S := by
  induction S using Finset.induction_on with
  | empty => simp [density]
  | @insert p S hp ih =>
    have hS' : primes S := fun q hq => hS q (mem_insert_of_mem hq)
    rw [sum_insert hp, density_insert hp]
    have h1 := mul_le_mul_of_nonneg_left (density_le_one hS')
      (div_nonneg (by norm_num : (0:ℚ) ≤ 1) (Nat.cast_nonneg p))
    linarith [ih hS']

private def small (k : ℕ) (S : Finset ℕ) := S.filter (· ≤ 2 ^ lower k)

private theorem small_primes {k : ℕ} {S : Finset ℕ} (hS : primes S) :
    primes (small k S) := fun _ hp => hS _ (mem_filter.mp hp).1

private theorem density_compare {k : ℕ} (hk : 10 ≤ k)
    {S : Finset ℕ} (hS : primes S) (hb : ∀ p ∈ S, p ≤ 2 ^ k) :
    5 * density (small k S) ≤ 6 * density S := by
  let T := S.filter fun p => ¬p ≤ 2 ^ lower k
  have ht : primes T := fun p hp => hS p (mem_filter.mp hp).1
  have hu := top_sum hk ht (fun p hp => ⟨lt_of_not_ge (mem_filter.mp hp).2,
    hb p (mem_filter.mp hp).1⟩)
  have he : density (small k S) * density T = density S :=
    prod_filter_mul_prod_filter_not S (· ≤ 2 ^ lower k) _
  have hv : 5 ≤ 6 * density T := by linarith [union_bound ht]
  rw [← he]
  linarith [mul_le_mul_of_nonneg_left hv (density_pos (small_primes (k := k) hS)).le]

/-- Prime divisors excluded through a given threshold. -/
def through (z : ℕ) := (Ioc 0 z).filter Nat.Prime

private theorem through_primes (z : ℕ) : primes (through z) :=
  fun _ hp => (mem_filter.mp hp).2

private theorem through_step (z : ℕ) :
    through (z+1) = if Nat.Prime (z+1) then insert (z+1) (through z) else through z := by
  have he : Ioc 0 (z+1) = insert (z+1) (Ioc 0 z) := by
    ext p
    simp only [mem_Ioc, mem_insert]
    omega
  unfold through
  rw [he, filter_insert]

private theorem density_four {z : ℕ} (hz : 32 ≤ z) :
    4 ≤ (z:ℚ) * density (through z) := by
  induction z, hz using Nat.le_induction with
  | base => decide +kernel
  | succ z hz ih =>
    rw [through_step, Nat.cast_add, Nat.cast_one]
    split_ifs with hp
    · have hne : z+1 ∉ through z := by simp [through]
      rw [density_insert hne, Nat.cast_add, Nat.cast_one, ← mul_assoc]
      have h : ((z:ℚ)+1) * (1 - 1 / ((z:ℚ)+1)) = z := by field_simp; ring
      rw [h]
      exact ih
    · linarith [density_pos (through_primes z)]


private theorem density_antitone {S T : Finset ℕ} (ht : primes T) (h : S ⊆ T) :
    density T ≤ density S := by
  have he : density (T \ S) * density S = density T := prod_sdiff h
  have h1 : primes (T \ S) := fun p hp => ht p (mem_sdiff.mp hp).1
  have h2 : primes S := fun p hp => ht p (h hp)
  rw [← he]
  exact mul_le_of_le_one_left (density_pos h2).le (density_le_one h1)

/-- Width in binary digits used by the zero-precision estimate.  Below 26
the top shell has a single dyadic band, so its widths add in an arithmetic
progression; the short transition to linear growth allows two-band steps. -/
private def width (k : ℕ) :=
  if k ≤ 4 then 24*k
  else if k ≤ 9 then 12*k
  else if k ≤ 25 then 108+(k-9)*(k+8)/2
  else 16*k - 17 - min 8 (2*(38-k))

private theorem width_bounds (k : ℕ) :
    width k ≤ 24*k ∧ (5 ≤ k → width k + k ≤ 17*(k-1)) := by
  by_cases h : k < 40
  · have hh : ∀ j : Fin 40, width j ≤ 24*j.val ∧
        (5 ≤ j.val → width j + j.val ≤ 17*(j.val-1)) := by decide +kernel
    exact hh ⟨k,h⟩
  · unfold width
    split_ifs <;> omega

private theorem width_step {k : ℕ} (hk : 10 ≤ k) :
    width (lower k) + lower k ≤ width k := by
  by_cases h : k < 40
  · have hh : ∀ j : Fin 40, 10 ≤ j.val →
        width (lower j) + lower j ≤ width j := by decide +kernel
    exact hh ⟨k,h⟩ hk
  · unfold lower width
    split_ifs <;> omega

set_option maxRecDepth 8192 in
private theorem small_wheel' {k : ℕ} (hk : 5 ≤ k) (hu : k ≤ 9) :
    wheel (2 ^ k) ≤ 11*k+2 := by
  have : k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem bottom_mass {k : ℕ} (hk : 0 < k) (hu : k ≤ 9)
    {S : Finset ℕ} (hS : primes S) (hb : ∀ p ∈ S, p ≤ 2 ^ k) :
    (2:ℚ) ^ S.card ≤ 2 ^ width k * density S := by
  by_cases h : k ≤ 4
  · have hr := small_card hS hk hu hb
    have hc : S.card + S.card ≤ width k := by rw [width, if_pos h]; omega
    calc
      _ ≤ (2:ℚ)^S.card * (2^S.card * density S) :=
        le_mul_of_one_le_right (by positivity) (density_lower hS)
      _ = 2 ^ (S.card+S.card) * density S := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hc) (density_pos hS).le
  have hs : S ⊆ through (2^k) := fun p hp =>
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hS _ hp).pos, hb _ hp⟩, hS _ hp⟩
  have hm : 4 ≤ (2:ℚ) ^ k * density S := by
    have hz : 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k)
    have h1 := density_four hz
    push_cast at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (density_antitone (through_primes _) hs)
      (by positivity))
  have hc : S.card + k ≤ width k + 2 := by
    have h1 := card_le_card hs
    unfold through at h1
    have h2 := wheel_upper (Nat.zero_le (2^k))
    have h3 := small_wheel' (by omega : 5 ≤ k) hu
    rw [width, if_neg h, if_pos hu]
    omega
  have h1 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hc
  rw [pow_add, pow_add] at h1
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℚ)^k)
  linarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2:ℚ)^width k)]

private def accuracy (k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ (s a b : ℕ) (x : ℚ), aligned a b x → 2 ^ (width k + k*s) ≤ x →
    2 ^ s * error S a b x ≤ x * density S

/-- Strengthening that charges only losses in the top shell. -/
private def refined (k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ (s a b : ℕ) (x : ℚ), aligned a b x → 2 ^ (width k + k*s) ≤ x → 0 < s →
    2 * 2 ^ s * error S a b x ≤ x * (5 * density (small k S) - 4 * density S)

private theorem bottom {k : ℕ} (hk : 0 < k) (hu : k ≤ 9)
    {S : Finset ℕ} (hS : primes S) (hb : ∀ p ∈ S, p ≤ 2 ^ k) : accuracy k S := by
  intro s a b x h hx
  have h1 := bottom_mass hk hu hS hb
  calc
    _ ≤ 2 ^ s * (2 ^ width k * density S) :=
      mul_le_mul_of_nonneg_left ((error_crude hS h).trans h1) (by positivity)
    _ = 2 ^ (width k + s) * density S := by rw [pow_add]; ring
    _ ≤ x * density S := mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left
        (Nat.le_mul_of_pos_left s hk) (width k))).trans hx) (density_pos hS).le

private theorem fits_lower {k s : ℕ} (hk : 10 ≤ k) :
    width (lower k) + lower k * (s+1) ≤ width k + k*s := by
  have h1 := Nat.mul_le_mul_right s (lower_props hk).2.1.le
  nlinarith [width_step hk]

private theorem fits_child {k s p : ℕ} {x : ℚ}
    (hp : Nat.Prime p) (hb : p ≤ 2 ^ k) (hx : 2 ^ (width k + k*(s+1)) ≤ x) :
    2 ^ (width k + k*s) ≤ x / p := by
  have hpos : (0:ℚ) < p := by exact_mod_cast hp.pos
  have hu : (p:ℚ) ≤ 2 ^ k := by exact_mod_cast hb
  rw [le_div_iff₀ hpos]
  calc
    _ ≤ 2 ^ (width k + k*s) * (2:ℚ) ^ k := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 2 ^ (width k + k*(s+1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ x := hx

private theorem step {k : ℕ} (hk : 10 ≤ k)
    (ih : ∀ T, primes T → (∀ p ∈ T, p ≤ 2 ^ lower k) → accuracy (lower k) T)
    {S : Finset ℕ} (hS : primes S) (hb : ∀ p ∈ S, p ≤ 2 ^ k) :
    accuracy k S ∧ refined k S := by
  induction S using Finset.strongInductionOn with
  | _ S sub =>
    have base (s a b : ℕ) (x : ℚ) (h : aligned a b x) (hx : 2 ^ (width k + k*s) ≤ x) :
        2 ^ (s+1) * error (small k S) a b x ≤ x * density (small k S) :=
      ih (small k S) (small_primes hS) (fun _ hp => (mem_filter.mp hp).2) (s+1) a b x h
        ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (fits_lower hk)).trans hx)
    have strong : refined k S := by
      intro s a b x h hx hs
      by_cases hall : ∀ p ∈ S, p ≤ 2 ^ lower k
      · have he : small k S = S := filter_eq_self.mpr hall
        have h1 := base s a b x h hx
        rw [he, pow_succ] at h1
        rw [he]
        linarith
      push Not at hall
      obtain ⟨p,hp,hbig⟩ := hall
      let T := S.erase p
      have ht : primes T := fun q hq => hS q (mem_erase.mp hq).2
      have ht' : ∀ q ∈ T, q ≤ 2 ^ k := fun q hq => hb q (mem_erase.mp hq).2
      have hpp := hS p hp
      have hne : p ∉ T := notMem_erase _ _
      have e : insert p T = S := insert_erase hp
      have es : small k S = small k T := by
        unfold small
        rw [← e, filter_insert, if_neg (not_le.mpr hbig)]
      have ed : density S = (1 - 1 / (p : ℚ)) * density T := e ▸ density_insert hne
      obtain ⟨h0,h1⟩ := sub T (erase_ssubset hp) ht ht'
      have h2 := h1 s a b x h hx hs
      obtain _|s := s
      · omega
      have h3 := h0 s (a/p) (b/p) (x/p) (aligned_div h hpp.pos)
        (fits_child hpp (hb p hp) hx)
      have h4 := error_insert ht hpp hne a b x
      rw [e] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * (2:ℚ) ^ (s+1))
      rw [es, ed, pow_succ]
      rw [pow_succ] at h2 h5
      simp only [div_eq_mul_inv] at h3 h5 ⊢
      linarith
    refine ⟨?_, strong⟩
    intro s a b x h hx
    have xpos : 0 ≤ x := le_trans (by positivity) hx
    have h1 := mul_le_mul_of_nonneg_left (density_compare hk hS hb) xpos
    by_cases hs : 0 < s
    · linarith [strong s a b x h hx hs]
    have he : s = 0 := by omega
    subst s
    have h2 := base 0 a b x h hx
    rw [zero_add, pow_one] at h2
    have h3 : ((sift S a b).card : ℚ) ≤ (sift (small k S) a b).card := by
      exact_mod_cast sift_mono (filter_subset _ _) a b
    have h4 : 0 ≤ ((sift S a b).card : ℚ) := Nat.cast_nonneg _
    have h5 : 0 ≤ x * density S := mul_nonneg xpos (density_pos hS).le
    unfold error at h2 ⊢
    rw [pow_zero, one_mul, abs_le]
    constructor
    · linarith
    · linarith [le_abs_self (((sift (small k S) a b).card : ℚ) - x * density (small k S))]

private theorem all_stages {k : ℕ} (hk : 0 < k)
    {S : Finset ℕ} (hS : primes S) (hb : ∀ p ∈ S, p ≤ 2 ^ k) : accuracy k S := by
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hu : k ≤ 9
    · exact bottom hk hu hS hb
    have h : 10 ≤ k := by omega
    obtain ⟨h1,h2,_⟩ := lower_props h
    exact (step h (fun T => ih _ h2 h1 (S := T)) hS hb).1

/-- Two-sided finite sieve estimate, with an explicit relative error at every
positive dyadic scale. The interval location is unrestricted. -/
theorem sift_estimate {k : ℕ} (hk : 0 < k) (s a x : ℕ) (hx : 2 ^ (k * (24+s)) ≤ x)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ 2 ^ k) :
    2 ^ s * |((sift S a (a+x)).card : ℚ) - x * density S| ≤ x * density S := by
  have he : aligned a (a+x) x := by
    refine ⟨Nat.le_add_right _ _, ?_⟩
    push_cast
    ring_nf
    norm_num
  exact all_stages hk (fun p hp => (hS p hp).1) (fun p hp => (hS p hp).2) s a (a+x) x he
    (by
      have hw : width k + k*s ≤ k * (24+s) := by nlinarith [(width_bounds k).1]
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hw).trans hx)

/-- A lower bound in the square window at the adaptive threshold.
The separate bottom case lets one start at 32 long before the general
dyadic recursion is needed. -/
theorem square_lower_adaptive {n k : ℕ} (hn : 32768 ≤ n) (hk : 5 ≤ k)
    (ht : k = 5 ∨ 2 ^ (17 * (k-1)) ≤ 2 * n) :
    4 * n ≤ 2 ^ k * (sift (through (2 ^ k)) (n^2) (n^2 + 2*n)).card := by
  let S := through (2 ^ k)
  have hz : 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hv : 4 ≤ (2:ℚ) ^ k * density S := by
    simpa only [S, Nat.cast_pow, Nat.cast_ofNat] using density_four hz
  have hd : (n:ℚ) * density S ≤ (sift S (n^2) (n^2 + 2*n)).card := by
    rcases ht with e|ht
    · have he : aligned (n^2) (n^2 + 2*n) (2 * (n:ℚ)) := by
        refine ⟨Nat.le_add_right _ _, ?_⟩
        push_cast
        ring_nf
        norm_num
      have h1 := error_crude (through_primes (2^k)) he
      have h2 : (through (2^k)).card = 11 := by rw [e]; decide +kernel
      rw [h2, error, abs_le] at h1
      change -(2:ℚ)^11 ≤ ((sift S (n^2) (n^2 + 2*n)).card : ℚ) - 2 * n * density S ∧ _ at h1
      have h3 : 32768 ≤ (n:ℚ) := by exact_mod_cast hn
      have h4 : 1/8 ≤ density S := by rw [e] at hv; norm_num at hv; linarith
      linarith [mul_le_mul h3 h4 (by norm_num) (Nat.cast_nonneg _)]
    · have hw : width k + k*1 ≤ 17 * (k-1) := by simpa using (width_bounds k).2 hk
      have ha : aligned (n^2) (n^2 + 2*n) (2 * (n:ℚ)) := by
        refine ⟨Nat.le_add_right _ _, ?_⟩
        push_cast
        ring_nf
        norm_num
      have h1 := all_stages (by omega : 0 < k) (through_primes (2^k)) (fun p hp =>
        (mem_Ioc.mp (mem_filter.mp hp).1).2) 1 _ _ _ ha
        (by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hw).trans ht)
      change 2 ^ 1 * |((sift S (n^2) (n^2 + 2*n)).card : ℚ) - 2 * n * density S| ≤
        2 * n * density S at h1
      linarith [neg_le_abs (((sift S (n^2) (n^2 + 2*n)).card:ℚ) - 2 * n * density S)]
  have h : 4 * (n:ℚ) ≤ (2:ℚ)^k * (sift S (n^2) (n^2 + 2*n)).card := by
    linarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2:ℚ)^k)]
  exact_mod_cast h

/-- A simpler homogeneous variant of the adaptive lower bound. -/
theorem square_lower {n k : ℕ} (hn : 32768 ≤ n) (hk : 5 ≤ k)
    (ht : k = 5 ∨ 2 ^ (k * 25) ≤ 2 * n) :
    4 * n ≤ 2 ^ k * (sift (through (2 ^ k)) (n^2) (n^2 + 2*n)).card := by
  exact square_lower_adaptive hn hk (ht.imp_right fun h =>
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 17*(k-1) ≤ k*25 by omega)).trans h)

end Legendre.Rough
