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

private def clock (H k s : ℕ) := H + k*s/80

/-- A bounded additive reserve. A descent to a smaller prime cutoff releases
at least 22 bits on the middle scales, paying the cost of rounding the
new cutoff up by three. Clipping each ramp caps the total at 480000. -/
private def reserve (k : ℕ) := 2 * (min k 48000 + min (k/6) 48000 +
  min (k/36) 48000 + min (k/216) 48000 + min (k/1296) 48000)
private def start (H k : ℕ) := H - 480000 + reserve k

private theorem reserve_mono {l k : ℕ} (h : l ≤ k) : reserve l ≤ reserve k := by
  unfold reserve
  gcongr

private theorem released {l k : ℕ} (hk : 8192 < k) (hc : k ≤ 60000000)
    (hl : l < k) (hg : k ≤ 561*(k-l+3)) : reserve l + 22 ≤ reserve k := by
  have ramp (d : ℕ) (hd : 0 < d) (h₁ : 8000*d ≤ k) (h₂ : k ≤ 48000*d) :
      min (l/d) 48000 + 11 ≤ min (k/d) 48000 := by
    have hh : l/d + 11 ≤ k/d := by
      rw [Nat.le_div_iff_mul_le hd, add_mul]
      have := Nat.div_mul_le_self l d
      omega
    have he : k/d ≤ 48000 := (Nat.div_le_div_right h₂).trans_eq
      (Nat.mul_div_cancel _ hd)
    omega
  have mono (d : ℕ) : min (l/d) 48000 ≤ min (k/d) 48000 :=
    min_le_min_right _ (Nat.div_le_div_right hl.le)
  have h₁ := mono 1
  simp only [Nat.div_one] at h₁
  have h₂ := mono 6
  have h₃ := mono 36
  have h₄ := mono 216
  have h₅ := mono 1296
  unfold reserve
  by_cases a : k ≤ 48000
  · have := ramp 1 (by decide) (by omega) (by omega)
    simp only [Nat.div_one] at this
    omega
  by_cases b : k ≤ 288000
  · have := ramp 6 (by decide) (by omega) (by omega)
    omega
  by_cases c : k ≤ 1728000
  · have := ramp 36 (by decide) (by omega) (by omega)
    omega
  by_cases e : k ≤ 10368000
  · have := ramp 216 (by decide) (by omega) (by omega)
    omega
  have := ramp 1296 (by decide) (by omega) (by omega)
  omega

private def cut (k s : ℕ) :=
  min s 560 * k / (min s 560 + 1) + if k ≤ 60000000 then 3 else 0

private theorem cut_bounds {k s : ℕ} (hk : 8192 < k) (hs : 2 ≤ s) :
    40 ≤ cut k s ∧ cut k s < k ∧
    (∀ H, clock (start H (cut k s)) (cut k s) (s+1) ≤ clock (start H k) k s) ∧
    (50 * min s 560 + 49 - 50) * (k-1) ≤ (50 * min s 560 + 49) * (cut k s - 3) := by
  let m := min s 560
  let y := m*k/(m+1)
  let l := cut k s
  have hm : 2 ≤ m := by unfold m; omega
  have hm' : m ≤ 560 := min_le_right _ _
  have low : (m+1)*y ≤ m*k := Nat.mul_div_le _ _
  have high : m*k < (m+1)*y+(m+1) := by
    rw [mul_comm (m+1)]
    exact Nat.lt_div_mul_add (by omega)
  have hy : y < k := by
    by_contra! h
    have := (Nat.mul_le_mul_left (m+1) h).trans low
    nlinarith
  have hgap : k ≤ 561*(k-y) := by
    have hid : m*(k-y)+m*y = m*k := by rw [← Nat.mul_add,Nat.sub_add_cancel hy.le]
    have := Nat.mul_le_mul_right (k-y) hm'
    nlinarith
  have hpos : 40 ≤ y := by
    have hid : m*(k-y)+m*y = m*k := by rw [← Nat.mul_add,Nat.sub_add_cancel hy.le]
    have := Nat.mul_le_mul_right (k-y) hm
    nlinarith
  have hdef : l = y + if k ≤ 60000000 then 3 else 0 := rfl
  have hl : l < k := by split at hdef <;> omega
  refine ⟨le_trans hpos (Nat.le_add_right _ _),hl,?_,?_⟩
  · intro H
    have h : s*(k-l)+s*l = s*k := by rw [← Nat.mul_add,Nat.sub_add_cancel hl.le]
    have h' : m*(k-l)+m*l = m*k := by rw [← Nat.mul_add,Nat.sub_add_cancel hl.le]
    have hu := Nat.mul_le_mul_right (k-l) (show m ≤ s from min_le_left _ _)
    change clock (start H l) l (s+1) ≤ clock (start H k) k s
    unfold clock start
    by_cases hc : k ≤ 60000000
    · rw [if_pos hc] at hdef
      have hcredit := released hk hc hl (by omega)
      have hd : l*(s+1) ≤ k*s + 3*561 := by
        have hg := congrArg (fun q => m*q) hdef
        dsimp only at hg
        nlinarith only [h,h',hu,low,hdef,hg,hm']
      omega
    · rw [if_neg hc, add_zero] at hdef
      have hd : l*(s+1) ≤ k*s := by rw [← hdef] at low; nlinarith only [h,h',hu,low]
      exact Nat.add_le_add (Nat.add_le_add_left (reserve_mono hl.le) _)
        (Nat.div_le_div_right hd)
  · change (50*m+49-50)*(k-1) ≤ (50*m+49)*(l-3)
    rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
    have hs : (50*m+49)*k + (50*m+49)*3 + 50 ≤
        (50*m+49)*l + 50*k + (50*m+49)*1 := by
      by_cases hc : k ≤ 60000000
      · rw [if_pos hc] at hdef
        have hg : y+1 ≤ k := by omega
        rw [hdef]
        nlinarith only [high,hg]
      · rw [if_neg hc,add_zero] at hdef
        have hg : 100000 + y ≤ k := by omega
        rw [hdef]
        nlinarith only [high,hg,hm']
    omega

private theorem descend {H k s p : ℕ} {x : ℚ} (hs : 80 ≤ s)
    (hp : p.Prime) (hb : p ≤ 2 ^ k) (hx : 2 ^ clock H k s ≤ x) :
    2 ^ clock H k (s-80) ≤ x / p := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hbp : (p : ℚ) ≤ 2 ^ k := by exact_mod_cast hb
  have he : clock H k (s-80) + k = clock H k s := by
    have : k*(s-80) + k*80 = k*s := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    unfold clock
    omega
  rw [le_div_iff₀ hpq]
  rw [← he, pow_add] at hx
  exact (mul_le_mul_of_nonneg_left hbp (by positivity)).trans hx

private def trunk (P : Finset ℕ) (k s : ℕ) := P.filter (· ≤ 2 ^ cut k s)

private theorem compare {k s : ℕ} (hk : 8192 < k) (hs : 2 ≤ s)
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
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 50 ≤ 50*min s 560+49),
      Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_mul,Nat.cast_sub (by omega : 3 ≤ cut k s)] at hh
    rw [allowance_eq]
    push_cast at hh ⊢
    exact hh
  have hw : allowance s - 50 ≤ allowance s * density T := by
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < k-1 by
      have hh : (8192:ℚ) < k := by exact_mod_cast hk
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
  ∀ (neg : Bool) (s d : ℕ), 2 ≤ s → 0 < d → 2 ^ clock (start H k) k s ≤ F.budget/d →
    delta F neg d P ≤ fee neg s * (F.mass/d * density P)

private def Shell (F : Family) (H k : ℕ) (P : Finset ℕ) : Prop :=
  ∀ (neg : Bool) (s d : ℕ), 2 ≤ s → (82 ≤ s ∨ neg = false) →
    0 < d → 2 ^ clock (start H k) k s ≤ F.budget/d →
    delta F neg d P ≤ (fee neg (s+1) + fee (!neg) (s-80)) *
      (F.mass/d * density (trunk P k s)) - fee (!neg) (s-80) * (F.mass/d * density P)

private theorem settle {d u v w M N : ℚ}
    (hd : 50 < d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 0 ≤ M)
    (hscale : (d-50)*N ≤ d*M) (hrule : d*u + 50*v ≤ (d-50)*w) :
    (u+v)*N - v*M ≤ w*M := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
  linarith only [mul_le_mul_of_nonneg_left hscale (add_nonneg hu hv),
    mul_le_mul_of_nonneg_right hrule hm]

private theorem advance (F : Family) {H k : ℕ} (hk : 8192 < k)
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
        have hg := hc H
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
          fee (!neg) (s-80) * (F.mass/(d*p : ℕ) * density T) := by
        by_cases h : 82 ≤ s
        · refine hacc _ _ _ (by omega) (Nat.mul_pos hd hpp.pos) ?_
          rw [Nat.cast_mul,div_mul_eq_div_div]
          exact descend (by omega) hpp (hb p hp) hx
        · have hz : fee true (s-80) = 1 := by
            rcases (show s-80 = 0 ∨ s-80 = 1 by omega) with hz | hz <;>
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

/-- Only the empty prime mask needs an arithmetic estimate: at a remaining
distribution budget of 2^⌊u/2⌋ it suffices to gain (57/56)^u/2 over the mass. -/
def Family.Start (F : Family) : Prop :=
  ∀ (u d : ℕ), 0 < d → (2:ℚ)^(u/2) ≤ F.budget/d →
    (57/56:ℚ)^u * (|F.count d ∅ - F.mass/d| - F.loss d ∅) ≤ 2*(F.mass/d)

private theorem scale_step {r x : ℚ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 ≤ x) :
    (1-r)^5 * (5*x + 5*(5*(x*r))) ≤ 5*x := by
  have h : (1-r)^5 * (1+5*r) ≤ 1 := by
    calc
      _ ≤ (1-r)^5 * (1+r)^5 := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hr') _)
        linarith only [sq_nonneg r, pow_nonneg hr 3, pow_nonneg hr 4, pow_nonneg hr 5]
      _ = ((1-r)*(1+r))^5 := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by have := sub_nonneg.mpr hr'; positivity)
        (by linarith only [sq_nonneg r])
  linarith only [mul_le_mul_of_nonneg_right h hx]

private theorem scale_low (F : Family) (d : ℕ) {P : Finset ℕ}
    (hP : primes P) {u : ℕ} (hu : u < 80) :
    (57/56:ℚ)^u * delta F true d P * density P ^ 5 ≤ 5 * (F.mass/d) := by
  have hm := div_nonneg F.mass_nonneg (Nat.cast_nonneg d)
  have he : density P ≤ 1 := by
    simpa only [density, prod_empty] using density_subset hP (empty_subset _)
  have hD := (density_pos hP).le
  have hq : (57/56:ℚ)^u ≤ 5 :=
    (pow_le_pow_right₀ (by norm_num) hu.le).trans (by decide +kernel)
  have h := (trivial_lower F d P).trans (mul_le_of_le_one_right hm he)
  calc
    _ ≤ (5 * (F.mass/d)) * density P ^ 5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)
        |>.trans (mul_le_mul_of_nonneg_right hq hm)) (by positivity)
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hD he)

/-- Absolute-error bootstrap. Paying five powers of the Euler product
absorbs a factor of (57/56)^80 on a cofactor edge. The estimate is valid
at *every* cutoff, not just for a fixed tabulated set of small primes. -/
private theorem bootstrap (F : Family) (hstart : F.Start) {k : ℕ} (hk : 40 ≤ k)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2^k)
    (neg : Bool) (u d : ℕ) (hd : 0 < d) (hx : 2 ^ clock 0 k u ≤ F.budget/d) :
    (57/56:ℚ)^u * delta F neg d P * density P ^ 5 ≤ 5 * (F.mass/d) := by
  induction P using Finset.induction_on generalizing neg u d with
  | empty =>
    have hu : u/2 ≤ clock 0 k u := by
      unfold clock
      have := Nat.mul_le_mul_right u hk
      omega
    have h := hstart u d hd ((pow_le_pow_right₀ (by norm_num) hu).trans hx)
    simp only [delta, density, prod_empty, one_pow, mul_one]
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (by norm_num : (2:ℚ) ≤ 5)
      (div_nonneg F.mass_nonneg (Nat.cast_nonneg d))))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sub_le_sub_right
    split
    · rw [← neg_sub]
      exact neg_le_abs _
    · exact le_abs_self _
  | @insert p P hnot ih =>
    have hp := hP p (mem_insert_self _ _)
    have hpp := hb p (mem_insert_self _ _)
    have ht : primes P := fun q h => hP q (mem_insert_of_mem h)
    have hy : ∀ q ∈ P, q ≤ 2^k := fun q h => hb q (mem_insert_of_mem h)
    by_cases hsmall : u < 80 ∧ neg = true
    · rw [hsmall.2]
      exact scale_low F d hP hsmall.1
    have h₁ := ih ht hy neg u d hd hx
    have h₂ : (57/56:ℚ)^u * delta F (!neg) (d*p) P * density P ^ 5 ≤
        5 * (5 * (F.mass / (d*p:ℕ))) := by
      have hm := div_nonneg F.mass_nonneg (Nat.cast_nonneg (d*p))
      by_cases h : 80 ≤ u
      · have he : 2 ^ clock 0 k (u-80) ≤ F.budget/(d*p:ℕ) := by
          rw [Nat.cast_mul, div_mul_eq_div_div]
          exact descend h hp hpp hx
        have hv := ih ht hy (!neg) (u-80) (d*p) (Nat.mul_pos hd hp.pos) he
        have hq : (57/56:ℚ)^80 ≤ 5 := by decide +kernel
        rw [show (57/56:ℚ)^u = (57/56:ℚ)^80 * (57/56:ℚ)^(u-80) by
          rw [← pow_add, Nat.add_sub_of_le h], mul_assoc, mul_assoc,
          ← mul_assoc ((57/56:ℚ)^(u-80))]
        exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
          (mul_le_mul_of_nonneg_right hq (by positivity))
      · have he : (!neg) = true := by
          cases neg
          · rfl
          · exact (hsmall ⟨by omega,rfl⟩).elim
        rw [he]
        exact (scale_low F (d*p) ht (by omega : u < 80)).trans
          (le_mul_of_one_le_left (by positivity) (by norm_num))
    have hpq : (0:ℚ) < p := by exact_mod_cast hp.pos
    have hr : 1 / (p:ℚ) ≤ 1 := by
      rw [div_le_iff₀ hpq,one_mul]
      exact_mod_cast hp.one_lt.le
    have hr' := sub_nonneg.mpr hr
    rw [Nat.cast_mul, div_mul_eq_div_div, div_eq_mul_one_div (F.mass/d) (p:ℚ)] at h₂
    have hh := delta_insert F ht hp hnot neg d
    calc
      _ ≤ (57/56:ℚ)^u * (delta F neg d P + delta F (!neg) (d*p) P) *
          density (insert p P) ^ 5 := by
        have := (density_pos hP).le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
          (by positivity)
      _ = (1-1/(p:ℚ))^5 * ((57/56:ℚ)^u * delta F neg d P * density P ^ 5 +
          (57/56:ℚ)^u * delta F (!neg) (d*p) P * density P ^ 5) := by
        rw [density_insert hnot,mul_pow]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)).trans
        (scale_step (div_nonneg zero_le_one hpq.le) hr (div_nonneg F.mass_nonneg (Nat.cast_nonneg d)))

private theorem small_scale {k : ℕ} (hk : 40 ≤ k) (hc : k ≤ 8192)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) :
    (1/32768:ℚ) ≤ density P := by
  have ht : primes (through (2^k)) := fun p h => (mem_filter.mp h).2
  have hsub : P ⊆ through (2^k) := fun p h =>
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hP p h).pos, hb p h⟩, hP p h⟩
  refine le_trans ?_ (density_subset ht hsub)
  have he := Level.ratio (j := 4) (by omega : 4 ≤ k)
  have hfour : (19/100:ℚ) ≤ density (through (2^4)) := by decide +kernel
  have hq : (k:ℚ) ≤ 8192 := by exact_mod_cast hc
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he, hfour, mul_le_mul_of_nonneg_right
    (show (k:ℚ)-1 ≤ 8192 by linarith only [hq]) (density_pos ht).le]

private theorem combine_fee {a b c d : ℚ} (h : a*b*(5*10000000) ≤ a*b*(c*d))
    (h' : 1 ≤ a*b*10000000) : 5 ≤ a*(b*c)*d := by linarith only [h,h']

private theorem absorb {a b c d e : ℚ} (h : a*b*c^5 ≤ 5*d)
    (h' : 5*d ≤ e*a*c^6*d) : a*c^5*b ≤ a*c^5*(e*(d*c)) := by linarith only [h,h']

private theorem sufficient {D : ℚ} (hD : 1/32768 ≤ D) {s : ℕ} (hs : 2 ≤ s)
    (neg : Bool) : 5 ≤ fee neg s * (57/56:ℚ)^(s+4800) * D^6 := by
  have hd : 0 ≤ D := (by norm_num : (0:ℚ) ≤ 1/32768).trans hD
  have hq : (2:ℚ)^120 ≤ (57/56:ℚ)^4800 := by
    rw [show (4800:ℕ) = 40 * 120 by rfl, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by decide +kernel) _
  have hh : (5:ℚ)*10000000 ≤ (57/56:ℚ)^4800 * D^6 := by
    exact le_trans (by decide +kernel : (5:ℚ)*10000000 ≤ 2^120 * (1/32768)^6)
      (mul_le_mul hq (pow_le_pow_left₀ (by norm_num) hD 6) (by positivity) (by positivity))
  rw [pow_add]
  have h1 := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (fee_nonneg neg s) (by positivity : 0 ≤ (57/56:ℚ)^s))
  exact combine_fee h1 (fee_seed hs neg)

private theorem initial (F : Family) (hstart : F.Start)
    {H k : ℕ} (hH : 1000000 ≤ H) (hk : 40 ≤ k) (hc : k ≤ 8192)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) : Accurate F H k P := by
  intro neg s d hs hd he
  have hw : clock 0 k (s+4800) ≤ clock (start H k) k s := by
    unfold clock start
    rw [mul_add]
    omega
  have h := bootstrap F hstart hk hP hb neg (s+4800) d hd
    ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hw).trans he)
  have hD := density_pos hP
  have hm := div_nonneg F.mass_nonneg (Nat.cast_nonneg d)
  have hv := mul_le_mul_of_nonneg_right (sufficient (small_scale hk hc hP hb) hs neg) hm
  refine le_of_mul_le_mul_left ?_
    (by positivity : 0 < (57/56:ℚ)^(s+4800) * density P ^ 5)
  exact absorb h hv

/-- The signed sieve with a general remainder. Only the empty-mask
estimate depends on the arithmetic family. -/
theorem Family.root (F : Family) {H : ℕ} (hH : 1000000 ≤ H) (hstart : F.Start)
    {k s : ℕ} (hk : 40 ≤ k) (hs : 2 ≤ s) (hx : 2 ^ (H + k*s/80) ≤ F.budget)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) :
    (1-fee true s)*(F.mass*density P) - F.loss 1 P ≤ F.count 1 P ∧
    F.count 1 P ≤ (1+fee false s)*(F.mass*density P) + F.loss 1 P := by
  have all (l : ℕ) (hl : 40 ≤ l) (T : Finset ℕ) (ht : primes T)
      (hu : ∀ p ∈ T, p ≤ 2^l) : Accurate F H l T := by
    induction l using Nat.strong_induction_on generalizing T with
    | h l ih =>
      by_cases h : l ≤ 8192
      · exact initial F hstart hH hl h ht hu
      · exact (advance F (by omega : 8192 < l) (fun j hj hlt => ih _ hlt hj) ht hu).1
  have h : 2 ^ clock (start H k) k s ≤ F.budget / (↑(1:ℕ):ℚ) := by
    rw [Nat.cast_one,div_one]
    refine le_trans (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ?_) hx
    have hc : reserve k ≤ 480000 := by unfold reserve; omega
    unfold clock start
    omega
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
The ratio of logarithmic width to logarithmic prime cutoff is s/80. -/
theorem profile (H : ℕ) (hH : 1000000 ≤ H) : ∀ k : ℕ, 40 ≤ k →
    ∀ (s a b : ℕ) (x : ℚ), 2 ≤ s → aligned a b x →
    2 ^ (H + k*s/80) ≤ x → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ k) →
    (1-fee true s)*(x*density P) ≤ (sift P a b).card ∧
    ((sift P a b).card : ℚ) ≤ (1+fee false s)*(x*density P) := by
  intro k hk s a b x hs ha hx P hp
  have hx' : 0 ≤ x := (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) _).trans hx
  let F := interval a b x hx'
  have start : F.Start := by
    intro u d hd hy
    have hc := error_crude (S := ∅) (by simp [primes]) (aligned_div ha hd)
    simp only [error, density, prod_empty, mul_one, card_empty, pow_zero] at hc
    change (57/56:ℚ)^u * (|((sift ∅ (a/d) (b/d)).card:ℚ) - x/d| - 0) ≤ 2*(x/d)
    rw [sub_zero]
    refine (mul_le_of_le_one_right (by positivity) hc).trans ?_
    calc
      _ ≤ (57/56:ℚ)^(1+2*(u/2)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 2 * (2:ℚ)^(u/2) := by
        rw [pow_add,pow_one,pow_mul]
        exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          (by positivity) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (by norm_num)
  have he := F.root hH start hk hs hx (P := P) (fun p h => (hp p h).1)
    (fun p h => (hp p h).2)
  simpa only [F,interval,Nat.div_one,sub_zero,add_zero] using he

end Legendre.LinearSieve
