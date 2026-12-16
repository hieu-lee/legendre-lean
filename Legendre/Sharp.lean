import Legendre.Rough
import Mathlib.Algebra.Order.Ring.Pow

/-!
# A finite sieve with continuous precision

Each dyadic band is charged once. In deleting a prime the width falls
by at most k binary digits, so the precision cost is at most (1+1/k)^k.
The smaller scale gains the difference in width budgets. The individual
shell costs are bounded by a two-part binomial estimate; the seven
bottom bands use a rational chord bound and a small factorial wheel.
No analytic distribution theorem is assumed.
-/

open Finset Legendre.Rough
namespace Legendre.Sharp

/-- Weights of prime candidates in a bottom dyadic shell. -/
private def weight (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => weight y n +
      if y < n+1 ∧ Nat.gcd (n+1) (Nat.factorial (if n+1 ≤ 64 then 8 else 64)) = 1
      then 3*y - (n+1) else 0

private theorem weight_upper {S : Finset ℕ} (hS : primes S)
    {y b : ℕ} (hy : 32 ≤ y) (hb : ∀ p ∈ S, y < p ∧ p ≤ b) :
    (∑ p ∈ S, (3*y - p)) ≤ weight y b := by
  induction b generalizing S with
  | zero =>
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      have := hb p hp
      omega
    simp [he]
  | succ b ih =>
    rw [weight]
    by_cases h : b+1 ∈ S
    · have h1 := hb _ h
      have hp := hS _ h
      have h2 : Nat.gcd (b+1) (Nat.factorial (if b+1 ≤ 64 then 8 else 64)) = 1 :=
        (Nat.coprime_factorial_iff hp.ne_one).mpr (by rw [hp.minFac_eq]; split <;> omega)
      rw [if_pos ⟨h1.1,h2⟩, ← sum_erase_add _ _ h]
      refine Nat.add_le_add_right (ih (S := S.erase (b+1))
        (fun p hp => hS p (mem_erase.mp hp).2) ?_) _
      intro p hp
      obtain ⟨hne,hm⟩ := mem_erase.mp hp
      have := hb p hm
      omega
    · refine (ih hS ?_).trans (Nat.le_add_right _ _)
      intro p hp
      have hne : p ≠ b+1 := by rintro rfl; contradiction
      have := hb p hp
      omega

def limit (j : ℕ) : ℚ :=
  if j = 5 then 162/1000
  else if j = 6 then 156/1000
  else if j = 7 then 137/1000
  else if j = 8 then 127/1000
  else if j = 9 then 110/1000
  else if j = 10 then 102/1000
  else if j = 11 then 94/1000
  else 11 / (6 * (j:ℚ))

set_option maxRecDepth 8192 in
private theorem small_weight {j : ℕ} (hj : 5 ≤ j) (hu : j ≤ 11) :
    (weight (2^j) (2^(j+1)) : ℚ) ≤ limit j * (2 * ((2:ℚ)^j)^2) := by
  have : j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- On y < p ≤ 2y the reciprocal graph lies under its endpoint chord. -/
private theorem short_mass {j : ℕ} (hj : 5 ≤ j) (hu : j ≤ 11)
    {S : Finset ℕ} (hS : primes S) (hb : ∀ p ∈ S, 2^j < p ∧ p ≤ 2^(j+1)) :
    (∑ p ∈ S, 1 / (p:ℚ)) ≤ limit j := by
  have hy : 32 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have h1 := weight_upper hS hy hb
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2 * ((2:ℚ)^j)^2)).mp
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ S, ((3 * 2^j - p : ℕ) : ℚ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨lo,hi⟩ := hb p hp
      rw [pow_succ] at hi
      have hp0 : 0 < (p:ℚ) := by exact_mod_cast (hS p hp).pos
      have hlo : (2:ℚ)^j ≤ p := by exact_mod_cast lo.le
      have hhi : (p:ℚ) ≤ (2:ℚ)^j * 2 := by exact_mod_cast hi
      rw [Nat.cast_sub (by omega : p ≤ 3 * 2^j)]
      push_cast
      rw [div_mul_eq_mul_div, div_le_iff₀ hp0]
      nlinarith
    _ ≤ (weight (2^j) (2^(j+1)) : ℚ) := by exact_mod_cast h1
    _ ≤ _ := small_weight hj hu

private theorem segment_card {S : Finset ℕ} (hS : primes S) {j b : ℕ}
    (hb : b ≤ 2^j) (hs : ∀ p ∈ S, 2^j < p ∧ p ≤ 2^j + b) :
    j * S.card ≤ 2^j + b := by
  have h1 : (2^j)^S.card ≤ ∏ p ∈ S, p := by
    rw [← prod_const]
    exact prod_le_prod (fun p _ => Nat.zero_le _) (fun p hp => (hs p hp).1.le)
  have h2 : (∏ p ∈ S, p) ∣ (2^j+b).choose (2^j) := by
    apply prod_primes_dvd _ (fun p hp => (hS p hp).prime)
    intro p hp
    obtain ⟨lo,hi⟩ := hs p hp
    exact (hS p hp).dvd_choose_add lo (hb.trans_lt lo) hi
  have h3 := h1.trans ((Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right _ _)) h2).trans
    (Nat.choose_le_two_pow _ _))
  rw [← pow_mul] at h3
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp h3

theorem shell_mass {j : ℕ} (hj : 5 ≤ j)
    {S : Finset ℕ} (hS : primes S) (hb : ∀ p ∈ S, 2^j < p ∧ p ≤ 2^(j+1)) :
    (∑ p ∈ S, 1 / (p:ℚ)) ≤ limit j := by
  by_cases hu : j ≤ 11
  · exact short_mass hj hu hS hb
  have he : limit j = 11 / (6 * (j:ℚ)) := by unfold limit; split_ifs <;> first | rfl | omega
  rw [he]
  let y := 2 ^ j
  let T := S.filter fun p => 2*p ≤ 3*y
  have h1 := segment_card hS (le_refl (2^j)) (fun p hp =>
    ⟨(hb p hp).1, by simpa only [pow_succ, mul_two] using (hb p hp).2⟩)
  have h2 := segment_card (S := T) (fun p hp => hS p (mem_filter.mp hp).1)
    (j := j) (b := y/2) (Nat.div_le_self _ 2) (by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      refine ⟨(hb p h).1, ?_⟩
      change p ≤ y + y/2
      omega)
  have h3 : 6*j*(2*S.card + T.card) ≤ 11*(3*y) := by
    change j * S.card ≤ y+y at h1
    change j * T.card ≤ y+y/2 at h2
    nlinarith [Nat.mul_div_le y 2]
  have hy : (0:ℚ) < y := by unfold y; positivity
  have p0 : (0:ℚ) < j := by exact_mod_cast (by omega : 0 < j)
  calc
    _ ≤ ∑ p ∈ S, (2 / (3*(y:ℚ)) + if 2*p ≤ 3*y then 1 / (3*(y:ℚ)) else 0) := by
      refine sum_le_sum fun p hp => ?_
      have hp0 : (0:ℚ) < p := by exact_mod_cast (hS _ hp).pos
      split_ifs with h
      · have : (y:ℚ) ≤ p := by exact_mod_cast (hb p hp).1.le
        field_simp
        linarith
      · have : 3*(y:ℚ) ≤ 2*p := by exact_mod_cast (by omega : 3*y ≤ 2*p)
        field_simp
        linarith
    _ = (2*S.card + (T.card : ℚ)) / (3*y) := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      change _ + (T.card:ℚ) * _ = _
      ring
    _ ≤ 11 / (6*(j:ℚ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm]
      exact_mod_cast h3

private def q (k : ℕ) : ℚ := 1 + 1 / (k:ℚ)

private theorem q_one (k : ℕ) : 1 ≤ q k :=
  le_add_of_nonneg_right (div_nonneg zero_le_one (Nat.cast_nonneg k))

private theorem q_pos (k : ℕ) : 0 < q k := zero_lt_one.trans_le (q_one k)

private theorem q_two (k : ℕ) (hk : 0 < k) : q k ≤ 2 := by
  have h : (1:ℚ) ≤ k := by exact_mod_cast hk
  unfold q
  have h1 : (1:ℚ) / k ≤ 1 / 1 := by gcongr
  linarith

private theorem q_mono {k : ℕ} (hk : 0 < k) : q (k+1) ≤ q k := by
  unfold q
  gcongr
  omega

private theorem q_scale {k : ℕ} (hk : 0 < k) :
    q (k+1) ^ (k+1) * q (k+1) ≤ q k ^ (k+1) := by
  have h0 := q_pos (k+1)
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have ratio : q k / q (k+1) = 1 + 1 / ((k:ℚ) * (k+2)) := by
    unfold q
    push_cast
    field_simp
    ring
  have h1 : q (k+1) ≤ (q k / q (k+1)) ^ (k+1) := by
    rw [ratio]
    refine le_trans ?_ (one_add_mul_le_pow (by
      have h : (0:ℚ) ≤ 1 / ((k:ℚ)*(k+2)) := div_nonneg zero_le_one (by positivity)
      linarith) (k+1))
    unfold q
    push_cast
    field_simp
    nlinarith
  rw [div_pow, le_div_iff₀ (pow_pos h0 _), mul_comm] at h1
  exact h1

/-- The precision gain from one unit of relative width increases with the cutoff. -/
theorem pow_rise {k : ℕ} (hk : 0 < k) :
    (1 + 1/(k:ℚ))^k ≤ (1 + 1/((k+1:ℕ):ℚ))^(k+1) := by
  change q k ^ k ≤ q (k+1) ^ (k+1)
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have ratio : q (k+1) / q k = 1 + (-1 / ((k:ℚ)+1)^2) := by
    unfold q
    push_cast
    field_simp
    ring
  have h1 : 1 / q k ≤ (q (k+1) / q k) ^ (k+1) := by
    rw [ratio]
    refine le_trans ?_ (one_add_mul_le_pow (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith) (k+1))
    unfold q
    push_cast
    field_simp
    nlinarith
  rw [div_pow, le_div_iff₀ (pow_pos (q_pos k) _), pow_succ (q k) k] at h1
  have he : 1 / q k * (q k ^ k * q k) = q k ^ k := by
    have := q_pos k
    field_simp
  rwa [he] at h1

private theorem q_bound (k : ℕ) : q k ^ k ≤ 11/4 := by
  by_cases hk : k < 43
  · have hh : ∀ j : Fin 43, q j ^ j.val ≤ 11/4 := by decide +kernel
    exact hh ⟨k,hk⟩
  have h : q k ^ (k+1) ≤ q 43 ^ 44 := by
    have h0 : 43 ≤ k := by omega
    clear hk
    induction k,h0 using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih =>
      rw [pow_succ _ (k+1)]
      exact (q_scale (by omega)).trans ih
  exact (pow_le_pow_right₀ (q_one k) (Nat.le_succ k)).trans (h.trans (by decide +kernel))

private def budget (k : ℕ) :=
  if k ≤ 12 then 5*k-12
  else if k ≤ 14 then 10*k-72
  else if k ≤ 18 then 9*k-58
  else if k ≤ 30 then 8*k-40
  else 7*k-10

private def extra (j : ℕ) := budget (j+1) - budget j

private theorem budget_step {j : ℕ} (hj : 5 ≤ j) :
    budget j + extra j = budget (j+1) := by
  unfold extra
  apply Nat.add_sub_of_le
  unfold budget
  split_ifs <;> omega

private theorem cost {j : ℕ} (hj : 5 ≤ j) :
    1 ≤ q j ^ extra j * (1 - 2 * limit j) ∧
    1 ≤ q j ^ extra j * q (j+1) * (1 - (15/4) * limit j) := by
  by_cases hu : j < 30
  · have hh : ∀ i : Fin 30, 5 ≤ i.val →
        1 ≤ q i ^ extra i * (1 - 2 * limit i) ∧
        1 ≤ q i ^ extra i * q (i.val+1) * (1 - (15/4) * limit i) := by decide +kernel
    exact hh ⟨j,hu⟩ hj
  have he : limit j = 11 / (6 * (j:ℚ)) := by unfold limit; split_ifs <;> first | rfl | omega
  have hd : extra j = 7 := by unfold extra budget; split_ifs <;> omega
  rw [he, hd]
  unfold q
  push_cast
  let t : ℚ := (j:ℚ) - 30
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast not_lt.mp hu)
  have he' : (j:ℚ) = t + 30 := by unfold t; ring
  rw [he']
  constructor <;> field_simp <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

private theorem scale_gain {j s : ℕ} (hj : 5 ≤ j) :
    q (j+1)^s ≤ q j ^ (extra j + s) * (1 - 2 * limit j) := by
  have h1 := (cost hj).1
  have h2 := pow_le_pow_left₀ (q_pos (j+1)).le (q_mono (by omega)) s
  rw [pow_add]
  linarith [mul_le_mul_of_nonneg_right h1 (pow_pos (q_pos j) s).le]

private theorem scale_gain' {j s : ℕ} (hj : 5 ≤ j) (hs : j+1 ≤ s) :
    q (j+1)^s ≤ q j ^ (extra j + s) * (1 - 15/4 * limit j) := by
  have h1 := (cost hj).2
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  have h2 := pow_le_pow_left₀ (q_pos (j+1)).le (q_mono (by omega)) t
  have h3 := q_scale (by omega : 0 < j)
  have h4 : 0 ≤ 1 - 15/4 * limit j := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg (mul_pos (pow_pos (q_pos j) (extra j))
      (q_pos (j+1))) h]
  have h5 := mul_le_mul h3 h2 (pow_pos (q_pos _) _).le (pow_pos (q_pos _) _).le
  rw [pow_add (q (j+1)) (j+1) t, pow_add (q j) (extra j), pow_add (q j) (j+1) t]
  have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (pow_pos (q_pos j) (extra j)).le h4)
  have h7 := mul_le_mul_of_nonneg_right h1
    (mul_pos (pow_pos (q_pos (j+1)) (j+1)) (pow_pos (q_pos (j+1)) t)).le
  linarith only [h6,h7]


private def accurate (k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ (s a b : ℕ) (x : ℚ), aligned a b x → 2 ^ (budget k+s) ≤ x →
    q k ^ s * error S a b x ≤ (11/4) * x * density S

private def small (j : ℕ) (S : Finset ℕ) := S.filter (· ≤ 2 ^ j)

private def strong (j : ℕ) (S : Finset ℕ) : Prop :=
  ∀ (s a b : ℕ) (x : ℚ), aligned a b x → 2 ^ (budget (j+1)+s) ≤ x → j+1 ≤ s →
    q (j+1) ^ s * error S a b x ≤ (11/4) * x *
      ((1 - 15/4 * limit j) * density (small j S) + 11/4 * (density (small j S) - density S))

private theorem small_primes {j : ℕ} {S : Finset ℕ} (hS : primes S) :
    primes (small j S) := fun _ hp => hS _ (mem_filter.mp hp).1

private theorem compare {j : ℕ} (hj : 5 ≤ j)
    {S : Finset ℕ} (hS : primes S) (hb : ∀ p ∈ S, p ≤ 2 ^ (j+1)) :
    (1 - limit j) * density (small j S) ≤ density S := by
  let T := S.filter fun p => ¬p ≤ 2 ^ j
  have ht : primes T := fun p hp => hS p (mem_filter.mp hp).1
  have hu := shell_mass hj ht (fun p hp => ⟨lt_of_not_ge (mem_filter.mp hp).2,
    hb p (mem_filter.mp hp).1⟩)
  have he : density (small j S) * density T = density S :=
    prod_filter_mul_prod_filter_not S (· ≤ 2 ^ j) _
  have hv : 1 - limit j ≤ density T := by linarith [union_bound ht]
  rw [← he, mul_comm]
  exact mul_le_mul_of_nonneg_left hv (density_pos (small_primes hS)).le

private theorem base {S : Finset ℕ} (hS : primes S)
    (hb : ∀ p ∈ S, p ≤ 2 ^ 5) : accurate 5 S := by
  have hs : S ⊆ through 32 := fun p hp =>
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hS _ hp).pos,hb _ hp⟩, hS _ hp⟩
  have hc : S.card ≤ 11 := (card_le_card hs).trans (by decide +kernel)
  have hv : 1/8 ≤ density S := by
    have ht : primes (through 32) := fun _ hp => (mem_filter.mp hp).2
    exact (by decide +kernel : (1:ℚ)/8 ≤ density (through 32)).trans (density_subset ht hs)
  intro s a b x ha hx
  have hx' : (2:ℚ) ^ 13 * 2 ^ s ≤ x := by rw [← pow_add]; exact hx
  have he := (error_crude hS ha).trans (pow_le_pow_right₀ (by norm_num) hc)
  have hq := pow_le_pow_left₀ (q_pos 5).le (q_two 5 (by decide)) s
  have hn : 0 ≤ error S a b x := abs_nonneg _
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have h1 := mul_le_mul hq he hn (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hv hx0
  linarith only [h1,h2,hx',hx0]

private theorem pay {j s a b : ℕ} {x g : ℚ} {S : Finset ℕ} (hj : 5 ≤ j)
    (hs : q (j+1)^s ≤ q j ^ (extra j + s) * g) (ih : accurate j S)
    (h : aligned a b x) (hx : 2 ^ (budget (j+1) + s) ≤ x) :
    q (j+1)^s * error S a b x ≤ (11/4) * x * (g * density S) := by
  have hg : 0 ≤ g := by
    by_contra! h
    linarith [pow_pos (q_pos (j+1)) s,
      mul_neg_of_pos_of_neg (pow_pos (q_pos j) (extra j+s)) h]
  have hw : 2 ^ (budget j + (extra j + s)) ≤ x := by
    rw [← add_assoc, budget_step hj]
    exact hx
  have h1 := mul_le_mul_of_nonneg_right hs (show 0 ≤ error S a b x from abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right (ih _ _ _ _ h hw) hg
  linarith only [h1,h2]

private theorem child {k s p a b : ℕ} {x : ℚ} {S : Finset ℕ} (hs : k ≤ s)
    (hp : Nat.Prime p) (hb : p ≤ 2^k) (ih : accurate k S)
    (h : aligned a b x) (hx : 2 ^ (budget k+s) ≤ x) :
    q k^s * error S (a/p) (b/p) (x/p) ≤ (11/4)^2 * (x/p) * density S := by
  have hw : 2 ^ (budget k + (s-k)) ≤ x / p := by
    have hpos : (0:ℚ) < p := by exact_mod_cast hp.pos
    have hu : (p:ℚ) ≤ 2^k := by exact_mod_cast hb
    rw [le_div_iff₀ hpos]
    refine le_trans (mul_le_mul_of_nonneg_left hu (by positivity)) ?_
    rw [← pow_add, add_assoc, Nat.sub_add_cancel hs]
    exact hx
  have h1 := ih _ _ _ _ (aligned_div h hp.pos) hw
  have h2 := mul_le_mul_of_nonneg_right (q_bound k)
    (show 0 ≤ q k^(s-k) * error S (a/p) (b/p) (x/p) from
      mul_nonneg (pow_pos (q_pos k) _).le (abs_nonneg _))
  have he : q k^s = q k^k * q k^(s-k) := by rw [← pow_add, Nat.add_sub_of_le hs]
  rw [he]
  linarith only [h1,h2]


private theorem step {j : ℕ} (hj : 5 ≤ j)
    (ih : ∀ T, primes T → (∀ p ∈ T, p ≤ 2 ^ j) → accurate j T)
    {S : Finset ℕ} (hS : primes S) (hb : ∀ p ∈ S, p ≤ 2 ^ (j+1)) :
    accurate (j+1) S ∧ strong j S := by
  induction S using Finset.strongInductionOn with
  | _ S sub =>
    have hbase := ih (small j S) (small_primes hS) (fun _ hp => (mem_filter.mp hp).2)
    have hstrong : strong j S := by
      intro s a b x h hx hs
      by_cases hall : ∀ p ∈ S, p ≤ 2 ^ j
      · have he : small j S = S := filter_eq_self.mpr hall
        have h1 := pay hj (scale_gain' hj hs) hbase h hx
        rw [he] at h1 ⊢
        simpa using h1
      push Not at hall
      obtain ⟨p,hp,hbig⟩ := hall
      let T := S.erase p
      have ht : primes T := fun q hq => hS q (mem_erase.mp hq).2
      have ht' : ∀ q ∈ T, q ≤ 2 ^ (j+1) := fun q hq => hb q (mem_erase.mp hq).2
      have hpp := hS p hp
      have hne : p ∉ T := notMem_erase _ _
      have e : insert p T = S := insert_erase hp
      have es : small j S = small j T := by
        unfold small
        rw [← e, filter_insert, if_neg (not_le.mpr hbig)]
      have ed : density S = (1 - 1 / (p : ℚ)) * density T := e ▸ density_insert hne
      obtain ⟨h0,h1⟩ := sub T (erase_ssubset hp) ht ht'
      have h2 := h1 s a b x h hx hs
      have h3 := child hs hpp (hb p hp) h0 h hx
      have h4 := error_insert ht hpp hne a b x
      rw [e] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 (pow_pos (q_pos (j+1)) s).le
      rw [es,ed]
      simp only [div_eq_mul_inv] at h2 h3 h5 ⊢
      linarith only [h2,h3,h5]
    refine ⟨?_, hstrong⟩
    intro s a b x h hx
    have xpos : 0 ≤ x := le_trans (by positivity) hx
    have h1 := mul_le_mul_of_nonneg_left (compare hj hS hb) xpos
    by_cases hs : j+1 ≤ s
    · linarith only [hstrong s a b x h hx hs, h1]
    have h2 := pay hj (scale_gain hj) hbase h hx
    have h3 : ((sift S a b).card : ℚ) ≤ (sift (small j S) a b).card := by
      exact_mod_cast sift_mono (filter_subset _ _) a b
    have h4 := (pow_le_pow_right₀ (q_one (j+1)) (le_of_not_ge hs)).trans (q_bound _)
    have h5 := pow_pos (q_pos (j+1)) s
    have h6 := mul_le_mul_of_nonneg_right h4 (mul_nonneg xpos (density_pos hS).le)
    have h7 := mul_le_mul_of_nonneg_right h4 (mul_nonneg xpos
      (sub_nonneg.mpr (density_subset hS (show small j S ⊆ S from filter_subset _ _))))
    have h8 := mul_le_mul_of_nonneg_left h3 h5.le
    have h9 := mul_le_mul_of_nonneg_left
      (le_abs_self (((sift (small j S) a b).card:ℚ) - x * density (small j S))) h5.le
    unfold error at h2 ⊢
    rw [← abs_of_pos h5, ← abs_mul, abs_le]
    constructor
    · linarith only [h6, mul_nonneg h5.le (Nat.cast_nonneg (α := ℚ) (sift S a b).card)]
    · linarith only [h1,h2,h7,h8,h9]

private theorem stages {k : ℕ} (hk : 5 ≤ k)
    {S : Finset ℕ} (hS : primes S) (hb : ∀ p ∈ S, p ≤ 2 ^ k) : accurate k S := by
  induction k,hk using Nat.le_induction generalizing S with
  | base => exact base hS hb
  | succ j hj ih => exact (step hj (fun T => ih (S := T)) hS hb).1

/-- Sieve with a continuous precision scale. The reference length may
be rational and vary by up to one from the interval length. -/
theorem sift_estimate {k : ℕ} (hk : 5 ≤ k) (s a b : ℕ) (x : ℚ)
    (ha : aligned a b x) (hx : 2 ^ (7*k-10+s) ≤ x)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ 2 ^ k) :
    (1 + 1/(k:ℚ)) ^ s * error S a b x ≤ (11/4) * x * density S := by
  have hw : budget k ≤ 7*k-10 := by unfold budget; split_ifs <;> omega
  exact stages hk (fun p hp => (hS p hp).1) (fun p hp => (hS p hp).2) s a b x ha
    ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (Nat.add_le_add_right hw s)).trans hx)

/-- In units of k binary digits the bound decreases at least geometrically. -/
theorem sift_geometric {k : ℕ} (hk : 5 ≤ k) (t a b : ℕ) (x : ℚ)
    (ha : aligned a b x) (hx : 2 ^ (7*k-10+k*t) ≤ x)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ 2 ^ k) :
    ((6:ℚ)/5) ^ (5*t) * error S a b x ≤ (11/4) * x * density S := by
  have h : q 5 ^ 5 ≤ q k ^ k := by
    clear hS hx
    induction k,hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih => exact ih.trans (pow_rise (by omega))
  refine le_trans ?_ (sift_estimate hk _ _ _ _ ha hx S hS)
  rw [pow_mul, pow_mul _ k, show (6:ℚ)/5 = q 5 by decide +kernel]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_pos (q_pos 5) _).le h _) (abs_nonneg _)


/-- A dyadic-precision specialization, including the four tiny cutoffs.
The threshold x ≥ 2^(k(9+s)) is uniform in the interval location. -/
theorem sift_dyadic {k : ℕ} (hk : 0 < k) (s a x : ℕ) (hx : 2 ^ (k * (9+s)) ≤ x)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ 2 ^ k) :
    2 ^ s * |((sift S a (a+x)).card : ℚ) - x * density S| ≤ x * density S := by
  have he : aligned a (a+x) x := by
    refine ⟨Nat.le_add_right _ _, ?_⟩
    push_cast
    ring_nf
    norm_num
  have hp : primes S := fun p h => (hS p h).1
  change 2 ^ s * error S a (a+x) x ≤ x * density S
  by_cases hu : 5 ≤ k
  · have hb : 7*k-10+k*(s+2) ≤ k*(9+s) := by
      rw [mul_add k s, mul_add k 9]
      omega
    have hh := sift_geometric hu (s+2) _ _ _ he
      (by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans hx) S hS
    have hq : (2:ℚ) ^ (s+2) ≤ (6/5:ℚ) ^ (5*(s+2)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hl := (mul_le_mul_of_nonneg_right hq
      (show 0 ≤ error S a (a+x) x from abs_nonneg _)).trans hh
    rw [pow_add] at hl
    linarith only [hl,mul_nonneg (Nat.cast_nonneg x) (density_pos hp).le]
  have hs : S ⊆ through (2^k) := fun p h =>
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hp p h).pos, (hS p h).2⟩,hp p h⟩
  have hcard : (through (2^k)).card ≤ 2*k := by
    have : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide +kernel
  have hwidth : s + S.card + S.card ≤ k * (9+s) := by
    nlinarith [card_le_card hs]
  have hw : (2:ℚ) ^ (s + S.card + S.card) ≤ x := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hwidth).trans hx
  calc
    _ ≤ 2^s * 2^S.card := mul_le_mul_of_nonneg_left (error_crude hp he) (by positivity)
    _ ≤ (2^s * 2^S.card) * (2^S.card * density S) :=
      le_mul_of_one_le_right (by positivity) (density_lower hp)
    _ = 2 ^ (s+S.card+S.card) * density S := by rw [pow_add,pow_add]; ring
    _ ≤ x * density S := mul_le_mul_of_nonneg_right hw (density_pos hp).le

end Legendre.Sharp
