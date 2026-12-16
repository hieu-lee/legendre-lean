import Legendre.LinearProfile
import Legendre.FactorShell

/-!
# Signed linear sieve on every translate

The least-prime decomposition subtracts the contribution of the child,
so an upper estimate at a parent only pays for a lower estimate at a child,
and conversely. This lets a trivial lower estimate at small widths seed a
much sharper decreasing-prime sieve. No analytic input is assumed.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough

private def clock (H k s : ℕ) := H + k*s/40
private def cut (k s : ℕ) := min s 240 * k / (min s 240 + 1)

private theorem cut_bounds {k s : ℕ} (hk : 10000000 < k) (hs : 2 ≤ s) :
    40 ≤ cut k s ∧ cut k s < k ∧ cut k s * (s+1) ≤ k*s ∧
    (50 * min s 240 - 1) * (k - cut k s + 2) ≤ 50 * cut k s := by
  let m := min s 240
  let l := cut k s
  have hm : 2 ≤ m := by unfold m; omega
  have hm' : m ≤ 240 := min_le_right _ _
  have low : (m+1)*l ≤ m*k := Nat.mul_div_le _ _
  have high : m*k < (m+1)*l+(m+1) := by
    rw [mul_comm (m+1)]
    exact Nat.lt_div_mul_add (by omega)
  have hl : l < k := by
    by_contra! h
    have := (Nat.mul_le_mul_left (m+1) h).trans low
    nlinarith
  have hid : m*(k-l)+m*l = m*k := by rw [← Nat.mul_add,Nat.sub_add_cancel hl.le]
  have hgap : 36000 ≤ k-l := by
    have := Nat.mul_le_mul_right (k-l) hm'
    nlinarith
  have hpos : 40 ≤ l := by
    have := Nat.mul_le_mul_right (k-l) hm
    nlinarith
  refine ⟨hpos,hl,?_,?_⟩
  · have := Nat.mul_le_mul_right (k-l) (show m ≤ s from min_le_left _ _)
    have h : s*(k-l)+s*l = s*k := by rw [← Nat.mul_add,Nat.sub_add_cancel hl.le]
    change l*(s+1) ≤ _
    nlinarith
  · change (50*m-1)*(k-l+2) ≤ 50*l
    rw [Nat.sub_mul,one_mul]
    have h : 50*m*(k-l+2) = 50*(m*(k-l)) + 100*m := by ring
    rw [h,Nat.sub_le_iff_le_add]
    nlinarith

private theorem descend {H k s p : ℕ} {x : ℚ} (hs : 42 ≤ s)
    (hp : p.Prime) (hb : p ≤ 2 ^ k) (hx : 2 ^ clock H k s ≤ x) :
    2 ^ clock H k (s-40) ≤ x / p := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hbp : (p : ℚ) ≤ 2 ^ k := by exact_mod_cast hb
  have he : clock H k (s-40) + k = clock H k s := by
    have : k*(s-40) + k*40 = k*s := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    unfold clock
    omega
  rw [le_div_iff₀ hpq]
  rw [← he, pow_add] at hx
  exact (mul_le_mul_of_nonneg_left hbp (by positivity)).trans hx

private def trunk (P : Finset ℕ) (k s : ℕ) := P.filter (· ≤ 2 ^ cut k s)

private theorem compare {k s : ℕ} (hk : 10000000 < k) (hs : 2 ≤ s)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) :
    (allowance s - 50) * density (trunk P k s) ≤ allowance s * density P := by
  let T := P.filter fun p => ¬ p ≤ 2 ^ cut k s
  have hT : primes T := fun p h => hP p (mem_filter.mp h).1
  obtain ⟨hl,hu,_,hcost⟩ := cut_bounds hk hs
  have hd : 0 < allowance s := lt_trans (by norm_num) (allowance_gt hs)
  have hmass := FactorShell.reciprocal (l := cut k s) (k := k) (by omega) hu.le (P := T)
    (fun p h => ⟨hT p h, lt_of_not_ge (mem_filter.mp h).2, hb p (mem_filter.mp h).1⟩)
  have he : (∑ p ∈ T, (1:ℚ) / p) ≤ 50 / allowance s := by
    refine hmass.trans ?_
    have hpos : (0 : ℚ) < cut k s := by exact_mod_cast (show 0 < cut k s by omega)
    rw [div_le_div_iff₀ hpos hd, mul_comm, allowance_eq hs]
    have h' := Nat.cast_le (α := ℚ) |>.mpr hcost
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 50 * min s 240),Nat.cast_mul,
      Nat.cast_one,Nat.cast_mul] at h'
    exact h'
  have hden : 1 - 50 / allowance s ≤ density T := by linarith only [union_bound hT, he]
  have hw : allowance s - 50 ≤ allowance s * density T := by
    have hr := mul_le_mul_of_nonneg_left hden hd.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hd)] at hr
  have hp : primes (trunk P k s) := fun p h => hP p (mem_filter.mp h).1
  have hh : density (trunk P k s) * density T = density P :=
    prod_filter_mul_prod_filter_not P (· ≤ 2 ^ cut k s) _
  rw [← hh]
  linarith only [mul_le_mul_of_nonneg_right hw (density_pos hp).le]

private def delta (neg : Bool) (P : Finset ℕ) (a b : ℕ) (x : ℚ) : ℚ :=
  if neg then x * density P - (sift P a b).card else (sift P a b).card - x * density P

private theorem delta_insert {P : Finset ℕ} (hP : primes P) {p : ℕ} (hp : p.Prime)
    (hf : p ∉ P) (neg : Bool) (a b : ℕ) (x : ℚ) :
    delta neg (insert p P) a b x = delta neg P a b x + delta (!neg) P (a/p) (b/p) (x/p) := by
  have he : ((sift (insert p P) a b).card : ℚ) + (sift P (a/p) (b/p)).card =
      (sift P a b).card := by exact_mod_cast sift_insert hP hp hf a b
  unfold delta
  rw [← he,density_insert hf]
  cases neg <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true] <;> ring

private theorem trivial_lower (P : Finset ℕ) (a b : ℕ) (x : ℚ) :
    delta true P a b x ≤ x * density P :=
  sub_le_self _ (Nat.cast_nonneg _)

private def Accurate (H k : ℕ) (P : Finset ℕ) : Prop :=
  ∀ (neg : Bool) (s a b : ℕ) (x : ℚ), 2 ≤ s → aligned a b x → 2 ^ clock H k s ≤ x →
    delta neg P a b x ≤ fee neg s * (x * density P)

private theorem seed {H k cap : ℕ} (hH : 2 * 2 ^ cap + 24 ≤ H) (hk : 40 ≤ k) (ht : k ≤ cap)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) :
    Accurate H k P := by
  intro neg s a b x hs hal hx
  have hsub : P ⊆ Ioc 0 (2 ^ k) := fun p h => mem_Ioc.mpr ⟨(hP p h).pos, hb p h⟩
  have hc : P.card + P.card + 24 ≤ H := by
    have h := card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at h
    rw [← two_mul]
    exact (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ht))) 24).trans hH
  have htime : s + 24 + P.card + P.card ≤ clock H k s := by
    have hs : s ≤ k * s / 40 := by
      rw [Nat.le_div_iff_mul_le (by decide), mul_comm s]
      exact Nat.mul_le_mul_right _ hk
    unfold clock
    omega
  have hw := (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) htime).trans hx
  have ha : delta neg P a b x ≤ error P a b x := by
    cases neg
    · exact le_abs_self _
    · change x*density P - (sift P a b).card ≤ _
      rw [← neg_sub]
      exact neg_le_abs _
  refine (ha.trans (error_crude hP hal)).trans ?_
  calc
    _ ≤ fee neg s * 2^(s+24) * (2:ℚ)^P.card :=
      le_mul_of_one_le_left (by positivity) (fee_seed hs neg)
    _ ≤ fee neg s * 2^(s+24) * 2^P.card * (2^P.card * density P) :=
      le_mul_of_one_le_right (by have := fee_nonneg neg s; positivity) (density_lower hP)
    _ = fee neg s * (2^(s+24+P.card+P.card) * density P) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (density_pos hP).le)
      (fee_nonneg neg s)

private def Shell (H k : ℕ) (P : Finset ℕ) : Prop :=
  ∀ (neg : Bool) (s a b : ℕ) (x : ℚ), 2 ≤ s → (42 ≤ s ∨ neg = false) →
    aligned a b x → 2 ^ clock H k s ≤ x →
    delta neg P a b x ≤ (fee neg (s+1) + fee (!neg) (s-40)) *
      (x * density (trunk P k s)) - fee (!neg) (s-40) * (x * density P)

private theorem settle {d u v w M N : ℚ}
    (hd : 50 < d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 0 ≤ M)
    (hscale : (d-50)*N ≤ d*M) (hrule : d*u + 50*v ≤ (d-50)*w) :
    (u+v)*N - v*M ≤ w*M := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
  linarith only [mul_le_mul_of_nonneg_left hscale (add_nonneg hu hv),
    mul_le_mul_of_nonneg_right hrule hm]

private theorem advance {H k : ℕ} (hk : 10000000 < k)
    (ih : ∀ l, 40 ≤ l → l < k → ∀ T, primes T → (∀ p ∈ T, p ≤ 2 ^ l) → Accurate H l T)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) :
    Accurate H k P ∧ Shell H k P := by
  induction P using Finset.strongInductionOn with
  | _ P sub =>
    have shell : Shell H k P := by
      intro neg s a b x hs hok ha hx
      by_cases hall : ∀ p ∈ P, p ≤ 2 ^ cut k s
      · have het : trunk P k s = P := filter_eq_self.mpr hall
        obtain ⟨hl,hu,hc,_⟩ := cut_bounds hk hs
        have hg : clock H (cut k s) (s+1) ≤ clock H k s :=
          Nat.add_le_add_left (Nat.div_le_div_right hc) H
        have h := ih _ hl hu _ hP hall neg (s+1) a b x (by omega) ha
          ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hg).trans hx)
        rw [het, add_mul, add_sub_cancel_right]
        exact h
      push Not at hall
      obtain ⟨p,hp,hlarge⟩ := hall
      let T := P.erase p
      have hT : primes T := fun q h => hP q (mem_erase.mp h).2
      have hTb : ∀ q ∈ T, q ≤ 2 ^ k := fun q h => hb q (mem_erase.mp h).2
      have hf : p ∉ T := notMem_erase _ _
      have hpp := hP p hp
      have he : insert p T = P := insert_erase hp
      have ht : trunk P k s = trunk T k s := by
        unfold trunk
        rw [← he, filter_insert, if_neg hlarge.not_ge]
      obtain ⟨hacc,hdeep⟩ := sub T (erase_ssubset hp) hT hTb
      have h₁ := hdeep neg s a b x hs hok ha hx
      have h₂ : delta (!neg) T (a/p) (b/p) (x/p) ≤
          fee (!neg) (s-40) * (x/p * density T) := by
        by_cases h : 42 ≤ s
        · exact hacc _ _ _ _ _ (by omega) (aligned_div ha hpp.pos)
            (descend h hpp (hb p hp) hx)
        · have hz : fee true (s-40) = 1 := by
            rcases (show s-40 = 0 ∨ s-40 = 1 by omega) with hz | hz <;>
              rw [hz] <;> decide +kernel
          rw [hok.resolve_left h, Bool.not_false,hz,one_mul]
          exact trivial_lower _ _ _ _
      have h₃ := delta_insert hT hpp hf neg a b x
      rw [he] at h₃
      have hd : density P = (1-1/(p:ℚ)) * density T := he ▸ density_insert hf
      rw [ht, hd, h₃]
      simp only [div_eq_mul_inv] at h₂ ⊢
      linarith only [h₁,h₂]
    refine ⟨?_,shell⟩
    intro neg s a b x hs ha hx
    have hpos : 0 ≤ x := (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) _).trans hx
    have hm := mul_nonneg hpos (density_pos hP).le
    rcases fee_rule hs neg with ⟨rfl,hfree⟩ | ⟨hok,hrule⟩
    · exact (trivial_lower _ _ _ _).trans (le_mul_of_one_le_left hm hfree)
    · refine (shell neg s a b x hs hok ha hx).trans ?_
      refine settle (allowance_gt hs) (fee_nonneg _ _) (fee_nonneg _ _) hm ?_ hrule
      linarith only [mul_le_mul_of_nonneg_left (compare hk hs hP hb) hpos]

private theorem all {cap H k : ℕ} (hcap : 10000000 ≤ cap) (hH : 2*2^cap + 24 ≤ H)
    (hk : 40 ≤ k) {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) :
    Accurate H k P := by
  induction k using Nat.strong_induction_on generalizing P with
  | h k ih =>
    by_cases h : k ≤ cap
    · exact seed hH hk h hP hb
    · exact (advance (by omega : 10000000 < k) (fun l hl hu _ => ih _ hu hl) hP hb).1

/-- Two-sided bounds for every prime mask, homogeneous under division.
The ratio of logarithmic width to logarithmic prime cutoff is s/40. -/
theorem profile : ∃ H : ℕ, ∀ k : ℕ, 40 ≤ k →
    ∀ (s a b : ℕ) (x : ℚ), 2 ≤ s → aligned a b x →
    2 ^ (H + k*s/40) ≤ x → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ k) →
    (1-fee true s)*(x*density P) ≤ (sift P a b).card ∧
    ((sift P a b).card : ℚ) ≤ (1+fee false s)*(x*density P) := by
  obtain ⟨cap,hcap⟩ : ∃ cap : ℕ, 10000000 ≤ cap := ⟨10000000, le_rfl⟩
  refine ⟨2*2^cap + 24, ?_⟩
  intro k hk s a b x hs ha hx P hp
  have hh := all hcap le_rfl hk (P := P) (fun p h => (hp p h).1) (fun p h => (hp p h).2)
  have hlo := hh true s a b x hs ha hx
  have hhi := hh false s a b x hs ha hx
  simp only [delta, Bool.false_eq_true, if_false, if_true] at hlo hhi
  constructor <;> linarith only [hlo,hhi]

end Legendre.LinearSieve
