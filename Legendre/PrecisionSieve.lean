import Legendre.FactorShell
import Legendre.Rough

/-!
# Fractional precision in the decreasing-prime sieve

The natural parameter s measures precision in steps of 15/14. Dividing by
one prime spends 20 steps; passing to the smaller shell earns one. The
prices of both operations are measured on the very same surviving labels.

At low precision a one-sided estimate, obtained by forgetting one shell,
is enough. At higher precision the full recursive discrepancy is used.
The switch gives a width exponent 79/20 < 4 at strictly positive density.
All error comparisons are rational. No analytic input is assumed.
-/

open Finset
namespace Legendre.PrecisionSieve
open Legendre.Rough

private def clock (H k s : ℕ) := H + k * (58 + s) / 20
private def weight : ℚ := 15/14
private def credit : ℚ := weight ^ 20

private theorem w_one : 1 ≤ weight := by norm_num [weight]
private theorem w_four : credit ≤ 4 := by norm_num [credit,weight]
private theorem c_one : 1 ≤ credit := one_le_pow₀ w_one
private theorem w_pos : 0 < weight := zero_lt_one.trans_le w_one
private theorem c_pos : 0 < credit := zero_lt_one.trans_le c_one

private def cost (k s : ℕ) : ℕ := if s < 20 then 40 * k / 41 else 78 * k / 79

private theorem cost_bounds {k : ℕ} (hk : 7000 < k) (s : ℕ) :
    20 ≤ cost k s ∧ cost k s < k ∧ cost k s ≤ (58 + s) * (k - cost k s) ∧
    (if s < 20 then 30 else 75) * (k - cost k s + 2) ≤ cost k s := by
  unfold cost
  by_cases hs : s < 20
  · rw [if_pos hs, if_pos hs]
    have hc := Nat.mul_le_mul_right (k - 40 * k / 41) (show 40 ≤ 58 + s by omega)
    omega
  · rw [if_neg hs, if_neg hs]
    have hc := Nat.mul_le_mul_right (k - 78 * k / 79) (show 78 ≤ 58 + s by omega)
    omega

private theorem gain {k : ℕ} (hk : 7000 < k) (H s : ℕ) :
    clock H (cost k s) (s+1) ≤ clock H k s := by
  have ⟨_,hlt,hle,_⟩ := cost_bounds hk s
  apply Nat.add_le_add_left
  apply Nat.div_le_div_right
  have hh : k - cost k s + cost k s = k := Nat.sub_add_cancel hlt.le
  have h := congrArg (fun t => (58 + s) * t) hh
  dsimp only at h
  linarith

private theorem lose (H k s : ℕ) : clock H k s + k = clock H k (s + 20) := by
  unfold clock
  rw [show k * (58 + (s + 20)) = k * (58 + s) + k * 20 by ring]
  omega

private theorem descend {H k s p : ℕ} {x : ℚ}
    (hp : p.Prime) (hb : p ≤ 2 ^ k) (hx : 2 ^ clock H k (s+20) ≤ x) :
    2 ^ clock H k s ≤ x / p := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hbp : (p : ℚ) ≤ 2 ^ k := by exact_mod_cast hb
  rw [le_div_iff₀ hpq]
  rw [← lose, pow_add] at hx
  exact (mul_le_mul_of_nonneg_left hbp (by positivity)).trans hx

private def trunk (P : Finset ℕ) (k s : ℕ) := P.filter (· ≤ 2 ^ cost k s)

private theorem compare {k : ℕ} (hk : 7000 < k) {P : Finset ℕ}
    (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) (s : ℕ) :
    let d : ℚ := if s < 20 then 30 else 75
    (d-1) * density (trunk P k s) ≤ d * density P := by
  let d : ℕ := if s < 20 then 30 else 75
  have hd : 0 < d := by unfold d; split <;> decide
  let T := P.filter fun p => ¬ p ≤ 2 ^ cost k s
  have hT : primes T := fun p h => hP p (mem_filter.mp h).1
  obtain ⟨hl,hu,_,hcost⟩ := cost_bounds hk s
  have hmass := FactorShell.reciprocal (l := cost k s) (k := k) (by omega) hu.le (P := T)
    (fun p h => ⟨hT p h, lt_of_not_ge (mem_filter.mp h).2, hb p (mem_filter.mp h).1⟩)
  have he : (∑ p ∈ T, (1:ℚ) / p) ≤ 1 / d := by
    refine hmass.trans ?_
    have hpos : (0 : ℚ) < cost k s := by exact_mod_cast (show 0 < cost k s by omega)
    rw [div_le_div_iff₀ hpos (by positivity), one_mul, mul_comm]
    exact_mod_cast hcost
  have hden : 1 - 1 / (d : ℚ) ≤ density T := by linarith only [union_bound hT, he]
  have hw : (d : ℚ) - 1 ≤ d * density T := by
    have hdp : (0 : ℚ) < d := by exact_mod_cast hd
    have hr := mul_le_mul_of_nonneg_left hden hdp.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hdp)] at hr
  have hp : primes (trunk P k s) := fun p h => hP p (mem_filter.mp h).1
  have hh : density (trunk P k s) * density T = density P :=
    prod_filter_mul_prod_filter_not P (· ≤ 2 ^ cost k s) _
  have final : ((d:ℚ)-1) * density (trunk P k s) ≤ d * density P := by
    rw [← hh]
    linarith only [mul_le_mul_of_nonneg_right hw (density_pos hp).le]
  simpa only [d, Nat.cast_ite, Nat.cast_ofNat] using final

private def Accurate (H k : ℕ) (P : Finset ℕ) : Prop :=
  ∀ (s a b : ℕ) (x : ℚ), aligned a b x → 2 ^ clock H k s ≤ x →
    weight ^ s * error P a b x ≤ credit * x * density P

private theorem seed {H k cap : ℕ} (hH : 2 * 2 ^ cap ≤ H) (hk : 20 ≤ k) (ht : k ≤ cap)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) :
    Accurate H k P := by
  intro s a b x hal hx
  have hsub : P ⊆ Ioc 0 (2 ^ k) := fun p h => mem_Ioc.mpr ⟨(hP p h).pos, hb p h⟩
  have hc : P.card + P.card ≤ H := by
    have h := card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at h
    rw [← two_mul]
    exact (Nat.mul_le_mul_left 2 (h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ht))).trans hH
  have htime : s + P.card + P.card ≤ clock H k s := by
    have hs : s ≤ k * (58 + s) / 20 := by
      rw [Nat.le_div_iff_mul_le (by decide), mul_comm s]
      exact Nat.mul_le_mul hk (Nat.le_add_left _ _)
    rw [Nat.add_assoc, Nat.add_comm, clock]
    exact Nat.add_le_add hc hs
  have hm := (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) htime).trans hx
  have he : 0 ≤ error P a b x := abs_nonneg _
  have hw := pow_le_pow_left₀ w_pos.le (show weight ≤ 2 by norm_num [weight]) s
  calc
    _ ≤ 2 ^ s * (2 : ℚ) ^ P.card :=
      mul_le_mul hw (error_crude hP hal) he (by positivity)
    _ ≤ (2 ^ s * (2 : ℚ) ^ P.card) * (2 ^ P.card * density P) :=
      le_mul_of_one_le_right (by positivity) (density_lower hP)
    _ = 2 ^ (s + P.card + P.card) * density P := by rw [pow_add, pow_add]; ring
    _ ≤ x * density P := mul_le_mul_of_nonneg_right hm (density_pos hP).le
    _ ≤ credit * x * density P := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg ((by positivity : 0 ≤ (2:ℚ)^clock H k s).trans hx)
        (density_pos hP).le) c_one

-- On the inexpensive side of the switch nonnegativity controls the lower
-- error, and dropping the entire outer shell controls the upper error.
private theorem shallow {w C M M₀ N N₀ : ℚ}
    (hw : 0 ≤ w) (hc : w ≤ C) (hm : 0 ≤ M) (hm' : 0 ≤ M₀)
    (hn : 0 ≤ N) (hn' : N ≤ N₀) (hcomp : 29*M₀ ≤ 30*M)
    (hbase : w * |N₀ - M₀| ≤ 14/15*C*M₀) :
    w * |N-M| ≤ C*M := by
  rw [← abs_of_nonneg hw, ← abs_mul, abs_le]
  constructor
  · linarith only [mul_nonneg hw hn, mul_le_mul_of_nonneg_right hc hm]
  · have hh := (mul_le_mul_of_nonneg_left (le_abs_self (N₀-M₀)) hw).trans hbase
    linarith only [hh, mul_le_mul_of_nonneg_left hn' hw, mul_le_mul_of_nonneg_left hcomp hw,
      mul_le_mul_of_nonneg_right hc hm', mul_le_mul_of_nonneg_left hcomp (hw.trans hc)]

private def Deep (H k : ℕ) (P : Finset ℕ) : Prop :=
  ∀ (s a b : ℕ) (x : ℚ), aligned a b x → 2 ^ clock H k (s+20) ≤ x →
    weight ^ (s+20) * error P a b x ≤
      credit * x * (74/15 * density (trunk P k (s+20)) - 4 * density P)

private theorem advance {H k : ℕ} (hk : 7000 < k)
    (ih : ∀ l, 20 ≤ l → l < k → ∀ T, primes T → (∀ p ∈ T, p ≤ 2 ^ l) → Accurate H l T)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) :
    Accurate H k P ∧ Deep H k P := by
  induction P using Finset.strongInductionOn with
  | _ P sub =>
    have htrunk (s : ℕ) : primes (trunk P k s) := fun p h => hP p (mem_filter.mp h).1
    have base (s a b : ℕ) (x : ℚ) (ha : aligned a b x) (hx : 2 ^ clock H k s ≤ x) :
        weight ^ s * error (trunk P k s) a b x ≤
          14/15 * credit * x * density (trunk P k s) := by
      obtain ⟨hl,hu,_,_⟩ := cost_bounds hk s
      have ht := ih _ hl hu _ (htrunk s) (fun _ h => (mem_filter.mp h).2)
        (s+1) a b x ha ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (gain hk H s)).trans hx)
      rw [pow_succ] at ht
      unfold weight at ht ⊢
      linarith only [ht]
    have deep : Deep H k P := by
      intro s a b x ha hx
      by_cases hall : ∀ p ∈ P, p ≤ 2 ^ cost k (s+20)
      · have het : trunk P k (s+20) = P := filter_eq_self.mpr hall
        have h := base (s+20) a b x ha hx
        rw [het] at h ⊢
        linarith only [h]
      push Not at hall
      obtain ⟨p,hp,hlarge⟩ := hall
      let T := P.erase p
      have hT : primes T := fun q h => hP q (mem_erase.mp h).2
      have hTb : ∀ q ∈ T, q ≤ 2 ^ k := fun q h => hb q (mem_erase.mp h).2
      have hf : p ∉ T := notMem_erase _ _
      have hpp := hP p hp
      have he : insert p T = P := insert_erase hp
      have ht : trunk P k (s+20) = trunk T k (s+20) := by
        unfold trunk
        rw [← he, filter_insert, if_neg hlarge.not_ge]
      obtain ⟨hacc,hdeep⟩ := sub T (erase_ssubset hp) hT hTb
      have h1 := hdeep s a b x ha hx
      have h2 := hacc s (a/p) (b/p) (x/p) (aligned_div ha hpp.pos)
        (descend hpp (hb p hp) hx)
      have h3 := error_insert hT hpp hf a b x
      rw [he] at h3
      have h4 : weight ^ (s+20) * error T (a / p) (b / p) (x / p) ≤
          4 * (credit * (x/p) * density T) := by
        have hm : 0 ≤ weight ^ s * error T (a / p) (b / p) (x / p) :=
          mul_nonneg (pow_nonneg w_pos.le _) (abs_nonneg _)
        rw [pow_add, mul_comm (weight ^ s), mul_assoc]
        exact (mul_le_mul_of_nonneg_right w_four hm).trans
          (mul_le_mul_of_nonneg_left h2 (by norm_num))
      have h5 := mul_le_mul_of_nonneg_left h3 (pow_nonneg w_pos.le (s+20))
      have hd : density P = (1-1/(p:ℚ)) * density T := he ▸ density_insert hf
      rw [ht, hd]
      simp only [div_eq_mul_inv] at h1 h4 h5 ⊢
      linarith only [h1,h4,h5]
    refine ⟨?_,deep⟩
    intro s a b x ha hx
    have hpos : 0 ≤ x := (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) _).trans hx
    have hcomp := compare hk hP hb s
    by_cases hs : s < 20
    · simp only [if_pos hs] at hcomp
      have hN : ((sift P a b).card : ℚ) ≤ (sift (trunk P k s) a b).card := by
        exact_mod_cast sift_mono (filter_subset _ _) a b
      rw [mul_assoc]
      exact shallow (pow_nonneg w_pos.le _) (pow_le_pow_right₀ w_one hs.le)
        (mul_nonneg hpos (density_pos hP).le) (mul_nonneg hpos (density_pos (htrunk s)).le)
        (Nat.cast_nonneg _) hN (by linarith only [mul_le_mul_of_nonneg_left hcomp hpos])
        (by simpa only [← mul_assoc, error] using base s a b x ha hx)
    · simp only [if_neg hs] at hcomp
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hs)
      rw [Nat.add_comm 20 r] at hcomp hx ⊢
      refine (deep r a b x ha hx).trans ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg c_pos.le hpos)
      linarith only [hcomp]

private theorem all {cap H k : ℕ} (hcap : 7000 ≤ cap) (hH : 2 * 2 ^ cap ≤ H) (hk : 20 ≤ k)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) : Accurate H k P := by
  induction k using Nat.strong_induction_on generalizing P with
  | h k ih =>
    by_cases h : k ≤ cap
    · exact seed hH hk h hP hb
    · exact (advance (by omega : 7000 < k)
        (fun l hl hu _ => ih _ hu hl) hP hb).1


/-- Rational-width form for recursively divided intervals: no endpoint
rounding debt is carried from one step to the next. -/
theorem precision_aligned : ∃ H : ℕ, ∀ k : ℕ, 20 ≤ k →
    ∀ (s a b : ℕ) (x : ℚ), aligned a b x →
    2 ^ (H + k * (58 + s) / 20) ≤ x → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ k) →
    (15/14 : ℚ)^s * error P a b x ≤ (15/14 : ℚ)^20 * x * density P := by
  obtain ⟨cap,hcap⟩ : ∃ cap : ℕ, 7000 ≤ cap := ⟨7000,le_rfl⟩
  refine ⟨2 * 2 ^ cap, ?_⟩
  intro k hk s a b x ha hx P hp
  exact all hcap le_rfl hk (P := P) (fun p h => (hp p h).1)
    (fun p h => (hp p h).2) s a b x ha hx

/-- A common absolute reserve works for all levels, all requested errors,
all translated intervals and all subsets of the indicated primes. -/
theorem precision_bound : ∃ H : ℕ, ∀ k : ℕ, 20 ≤ k → ∀ s a x : ℕ,
    2 ^ (H + k * (58 + s) / 20) ≤ x → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ k) →
    (15/14 : ℚ)^s * |((sift P a (a+x)).card : ℚ) - x * density P| ≤
      (15/14 : ℚ)^20 * x * density P := by
  obtain ⟨H,h⟩ := precision_aligned
  refine ⟨H, ?_⟩
  intro k hk s a x hx P hp
  have ha : aligned a (a+x) x := by
    refine ⟨Nat.le_add_right _ _, ?_⟩
    push_cast
    ring_nf
    norm_num
  exact h k hk s a (a+x) x ha (by exact_mod_cast hx) P hp

/-- Every translated interval of length at least 2^(H + floor(79 k/20))
retains at least a fifteenth of its expected survivor count and at most
twice this expectation for any set of primes up to 2^k. -/
theorem sift_bounds : ∃ H : ℕ, ∀ k : ℕ, 20 ≤ k → ∀ a x : ℕ,
    2 ^ (H + k * 79 / 20) ≤ x → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ k) →
    x * density P ≤ 15 * ((sift P a (a+x)).card : ℚ) ∧
    ((sift P a (a+x)).card : ℚ) ≤ 2 * x * density P := by
  obtain ⟨H,h⟩ := precision_bound
  refine ⟨H, ?_⟩
  intro k hk a x hx P hp
  have hh := h k hk 21 a x hx P hp
  rw [show (21:ℕ) = 20 + 1 by decide, pow_succ, mul_assoc, mul_assoc _ (x:ℚ)] at hh
  have he := le_of_mul_le_mul_left hh (by positivity)
  have hlo := neg_le_abs (((sift P a (a+x)).card : ℚ) - x * density P)
  have hhi := le_abs_self (((sift P a (a+x)).card : ℚ) - x * density P)
  constructor <;> linarith only [he,hlo,hhi]

theorem sift_lower : ∃ H : ℕ, ∀ k : ℕ, 20 ≤ k → ∀ a x : ℕ,
    2 ^ (H + k * 79 / 20) ≤ x → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ k) →
    x * density P ≤ 15 * ((sift P a (a+x)).card : ℚ) := by
  obtain ⟨H,h⟩ := sift_bounds
  exact ⟨H,fun k hk a x hx P hp => (h k hk a x hx P hp).1⟩

end Legendre.PrecisionSieve

