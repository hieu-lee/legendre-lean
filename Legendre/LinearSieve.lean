import Legendre.LinearProfile
import Legendre.LogRatio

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
    (50 * min s 240 + 49 - 50) * (k-1) ≤ (50 * min s 240 + 49) * (cut k s - 3) := by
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
  have hgap : 40000 ≤ k-l := by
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
  · change (50*m+49-50)*(k-1) ≤ (50*m+49)*(l-3)
    rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
    have hs : (50*m+49)*k + (50*m+49)*3 + 50 ≤
        (50*m+49)*l + 50*k + (50*m+49)*1 := by
      have hg : 40000 + l ≤ k := by omega
      nlinarith only [high,hg,hm']
    omega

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
  have he := Level.shell_ratio hu.le (S:=T)
    (fun p h => ⟨hT p h,lt_of_not_ge (mem_filter.mp h).2,hb p (mem_filter.mp h).1⟩)
  have hc : (allowance s - 50) * ((k:ℚ)-1) ≤ allowance s * ((cut k s:ℚ)-3) := by
    have hh := Nat.cast_le (α:=ℚ) |>.mpr hcost
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 50 ≤ 50*min s 240+49),
      Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_mul,Nat.cast_sub (by omega : 3 ≤ cut k s)] at hh
    rw [allowance_eq]
    push_cast at hh ⊢
    exact hh
  have hw : allowance s - 50 ≤ allowance s * density T := by
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < k-1 by
      have hh : (10000000:ℚ) < k := by exact_mod_cast hk
      linarith)
    linarith only [hc,mul_le_mul_of_nonneg_left he hd.le,hd]
  have hp : primes (trunk P k s) := fun p h => hP p (mem_filter.mp h).1
  have hh : density (trunk P k s) * density T = density P :=
    prod_filter_mul_prod_filter_not P (· ≤ 2 ^ cut k s) _
  rw [← hh]
  linarith only [mul_le_mul_of_nonneg_right hw (density_pos hp).le]

/-- Counts of surviving labels, with a distribution budget and a
remainder whose two children use disjoint parts of the parent budget. -/
structure Family where
  mass : ℚ
  budget : ℚ
  count : ℕ → Finset ℕ → ℚ
  loss : ℕ → Finset ℕ → ℚ
  mass_nonneg : 0 ≤ mass
  count_nonneg : ∀ d P, 0 ≤ count d P
  loss_nonneg : ∀ d P, 0 ≤ loss d P
  split : ∀ d {P : Finset ℕ}, primes P → ∀ {p : ℕ}, p.Prime → p ∉ P →
    count d (insert p P) + count (d*p) P = count d P
  separate : ∀ d {P : Finset ℕ}, primes P → ∀ {p : ℕ}, p.Prime → p ∉ P →
    loss d P + loss (d*p) P ≤ loss d (insert p P)

private def delta (F : Family) (neg : Bool) (d : ℕ) (P : Finset ℕ) : ℚ :=
  (if neg then F.mass/d * density P - F.count d P else F.count d P - F.mass/d * density P)
    - F.loss d P

private theorem delta_insert (F : Family) {P : Finset ℕ} (hP : primes P) {p : ℕ}
    (hp : p.Prime) (hf : p ∉ P) (neg : Bool) (d : ℕ) :
    delta F neg d (insert p P) ≤ delta F neg d P + delta F (!neg) (d*p) P := by
  unfold delta
  rw [← F.split d hP hp hf,density_insert hf,Nat.cast_mul,div_mul_eq_div_div]
  cases neg <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true,
    div_eq_mul_inv] <;> linarith only [F.separate d hP hp hf]

private theorem trivial_lower (F : Family) (d : ℕ) (P : Finset ℕ) :
    delta F true d P ≤ F.mass/d * density P :=
  (sub_le_self _ (F.loss_nonneg d P)).trans (sub_le_self _ (F.count_nonneg d P))

private def Accurate (F : Family) (H k : ℕ) (P : Finset ℕ) : Prop :=
  ∀ (neg : Bool) (s d : ℕ), 2 ≤ s → 0 < d → 2 ^ clock H k s ≤ F.budget/d →
    delta F neg d P ≤ fee neg s * (F.mass/d * density P)

private def Shell (F : Family) (H k : ℕ) (P : Finset ℕ) : Prop :=
  ∀ (neg : Bool) (s d : ℕ), 2 ≤ s → (42 ≤ s ∨ neg = false) →
    0 < d → 2 ^ clock H k s ≤ F.budget/d →
    delta F neg d P ≤ (fee neg (s+1) + fee (!neg) (s-40)) *
      (F.mass/d * density (trunk P k s)) - fee (!neg) (s-40) * (F.mass/d * density P)

private theorem settle {d u v w M N : ℚ}
    (hd : 50 < d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 0 ≤ M)
    (hscale : (d-50)*N ≤ d*M) (hrule : d*u + 50*v ≤ (d-50)*w) :
    (u+v)*N - v*M ≤ w*M := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
  linarith only [mul_le_mul_of_nonneg_left hscale (add_nonneg hu hv),
    mul_le_mul_of_nonneg_right hrule hm]

private theorem advance (F : Family) {H k : ℕ} (hk : 10000000 < k)
    (ih : ∀ l, 40 ≤ l → l < k → ∀ T, primes T → (∀ p ∈ T, p ≤ 2 ^ l) → Accurate F H l T)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) :
    Accurate F H k P ∧ Shell F H k P := by
  induction P using Finset.strongInductionOn with
  | _ P sub =>
    have shell : Shell F H k P := by
      intro neg s d hs hok hd hx
      by_cases hall : ∀ p ∈ P, p ≤ 2 ^ cut k s
      · have het : trunk P k s = P := filter_eq_self.mpr hall
        obtain ⟨hl,hu,hc,_⟩ := cut_bounds hk hs
        have hg : clock H (cut k s) (s+1) ≤ clock H k s :=
          Nat.add_le_add_left (Nat.div_le_div_right hc) H
        have h := ih _ hl hu _ hP hall neg (s+1) d (by omega) hd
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
      have h₁ := hdeep neg s d hs hok hd hx
      have h₂ : delta F (!neg) (d*p) T ≤
          fee (!neg) (s-40) * (F.mass/(d*p : ℕ) * density T) := by
        by_cases h : 42 ≤ s
        · refine hacc _ _ _ (by omega) (Nat.mul_pos hd hpp.pos) ?_
          rw [Nat.cast_mul,div_mul_eq_div_div]
          exact descend h hpp (hb p hp) hx
        · have hz : fee true (s-40) = 1 := by
            rcases (show s-40 = 0 ∨ s-40 = 1 by omega) with hz | hz <;>
              rw [hz] <;> decide +kernel
          rw [hok.resolve_left h, Bool.not_false,hz,one_mul]
          exact trivial_lower _ _ _
      have h₃ := delta_insert F hT hpp hf neg d
      rw [he] at h₃
      have hden : density P = (1-1/(p:ℚ)) * density T := he ▸ density_insert hf
      refine h₃.trans ?_
      rw [ht,hden]
      rw [Nat.cast_mul,div_mul_eq_div_div] at h₂
      simp only [div_eq_mul_inv] at h₁ h₂ ⊢
      linarith only [h₁,h₂]
    refine ⟨?_,shell⟩
    intro neg s d hs hd hx
    have hpos := div_nonneg F.mass_nonneg (Nat.cast_nonneg d)
    have hm := mul_nonneg hpos (density_pos hP).le
    rcases fee_rule hs neg with ⟨rfl,hfree⟩ | ⟨hok,hrule⟩
    · exact (trivial_lower _ _ _).trans (le_mul_of_one_le_left hm hfree)
    · refine (shell neg s d hs hok hd hx).trans ?_
      refine settle (allowance_gt hs) (fee_nonneg _ _) (fee_nonneg _ _) hm ?_ hrule
      linarith only [mul_le_mul_of_nonneg_left (compare hk hs hP hb) hpos]

/-- The signed sieve with a general remainder. Only the small-cutoff
seed depends on the arithmetic family. -/
theorem Family.root (F : Family) {H cap : ℕ} (hcap : 10000000 ≤ cap)
    (seed : ∀ k, 40 ≤ k → k ≤ cap → ∀ T, primes T → (∀ p ∈ T, p ≤ 2 ^ k) →
      ∀ (neg : Bool) (s d : ℕ), 2 ≤ s → 0 < d → 2 ^ (H + k*s/40) ≤ F.budget/d →
        |F.count d T - F.mass/d * density T| ≤
          fee neg s * (F.mass/d * density T) + F.loss d T)
    {k s : ℕ} (hk : 40 ≤ k) (hs : 2 ≤ s) (hx : 2 ^ (H + k*s/40) ≤ F.budget)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) :
    (1-fee true s)*(F.mass*density P) - F.loss 1 P ≤ F.count 1 P ∧
    F.count 1 P ≤ (1+fee false s)*(F.mass*density P) + F.loss 1 P := by
  have all (l : ℕ) (hl : 40 ≤ l) (T : Finset ℕ) (ht : primes T)
      (hu : ∀ p ∈ T, p ≤ 2^l) : Accurate F H l T := by
    induction l using Nat.strong_induction_on generalizing T with
    | h l ih =>
      by_cases h : l ≤ cap
      · intro neg u d hs hd he
        have hseed := seed l hl h T ht hu neg u d hs hd he
        unfold delta
        rw [sub_le_iff_le_add]
        refine le_trans ?_ hseed
        split
        · rw [← neg_sub]
          exact neg_le_abs _
        · exact le_abs_self _
      · exact (advance F (by omega : 10000000 < l) (fun j hj hlt => ih _ hlt hj) ht hu).1
  have h : 2 ^ clock H k s ≤ F.budget / (↑(1:ℕ):ℚ) := by rwa [Nat.cast_one,div_one]
  have hlo := all k hk P hP hb true s 1 hs (by decide) h
  have hhi := all k hk P hP hb false s 1 hs (by decide) h
  simp only [delta, Bool.false_eq_true, if_false, if_true, Nat.cast_one,div_one] at hlo hhi
  constructor <;> linarith only [hlo,hhi]

private def interval (a b : ℕ) (x : ℚ) (hx : 0 ≤ x) : Family where
  mass := x
  budget := x
  count d P := (sift P (a/d) (b/d)).card
  loss _ _ := 0
  mass_nonneg := hx
  count_nonneg _ _ := Nat.cast_nonneg _
  loss_nonneg _ _ := le_rfl
  split d _ hp _ hq hf := by
    rw [← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
    exact_mod_cast sift_insert hp hq hf (a/d) (b/d)
  separate _ _ _ _ _ _ := by simp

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
  have hx' : 0 ≤ x := (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) _).trans hx
  let F := interval a b x hx'
  have seed (l : ℕ) (hl : 40 ≤ l) (ht : l ≤ cap) (T : Finset ℕ) (hT : primes T)
      (hb : ∀ p ∈ T, p ≤ 2 ^ l) (neg : Bool) (u d : ℕ) (hu : 2 ≤ u) (hd : 0 < d)
      (hy : 2 ^ (2*2^cap + 24 + l*u/40) ≤ F.budget/d) :
      |F.count d T - F.mass/d * density T| ≤
        fee neg u * (F.mass/d * density T) + F.loss d T := by
    have hc : T.card + T.card + 24 ≤ 2*2^cap + 24 := by
      have h := card_le_card (show T ⊆ Ioc 0 (2 ^ l) from
        fun p h => mem_Ioc.mpr ⟨(hT p h).pos, hb p h⟩)
      rw [Nat.card_Ioc, Nat.sub_zero] at h
      rw [← two_mul]
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ht))) 24
    have htime : u+24+T.card+T.card ≤ 2*2^cap+24+l*u/40 := by
      have : u ≤ l*u/40 := by
        rw [Nat.le_div_iff_mul_le (by decide), mul_comm u]
        exact Nat.mul_le_mul_right _ hl
      omega
    have hw := (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) htime).trans hy
    change error T (a/d) (b/d) (x/d) ≤ fee neg u * (x/d * density T) + 0
    rw [add_zero]
    refine (error_crude hT (aligned_div ha hd)).trans ?_
    calc
      _ ≤ fee neg u * 2^(u+24) * (2:ℚ)^T.card :=
        le_mul_of_one_le_left (by positivity) (fee_seed hu neg)
      _ ≤ fee neg u * 2^(u+24) * 2^T.card * (2^T.card * density T) :=
        le_mul_of_one_le_right (by have := fee_nonneg neg u; positivity) (density_lower hT)
      _ = fee neg u * (2^(u+24+T.card+T.card) * density T) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (density_pos hT).le)
        (fee_nonneg neg u)
  have he := F.root hcap seed hk hs hx (P := P) (fun p h => (hp p h).1)
    (fun p h => (hp p h).2)
  simpa only [F,interval,Nat.div_one,sub_zero,add_zero] using he

end Legendre.LinearSieve
