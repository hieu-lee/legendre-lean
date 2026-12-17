import Legendre.EulerScale
import Legendre.SmallEuler
import Mathlib.Algebra.Order.Ring.Pow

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

private def clock (H k s : ℕ) := H + k*s/320

/- The logarithmic reserve is clipped both below the bootstrap scale and
above the point where no rounding credit is needed. A transition loses
at least one binary digit of (k−6148)^1776 and releases twenty bits.
The offset is the largest possible rounding cost in clock numerators. -/
private def digits : ℕ := 1776
private def scale (k : ℕ) := min k 800000000 - 6148
private def reserve (k : ℕ) := 20*(Nat.log 2 (scale k ^ digits) - 19500)
private def start (H k : ℕ) := H - 661000 + reserve k

private theorem reserve_mono {l k : ℕ} (h : l ≤ k) : reserve l ≤ reserve k := by
  have hh : scale l ≤ scale k := by unfold scale; omega
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.log_mono_right (Nat.pow_le_pow_left hh digits)) _)

private theorem reserve_upper (k : ℕ) : reserve k ≤ 661000 := by
  have hu : scale k ^ digits < 2 ^ 52526 := lt_of_le_of_lt
    (Nat.pow_le_pow_left (by unfold scale; omega : scale k ≤ 800000000) _)
    (by decide +kernel)
  by_cases he : scale k ^ digits = 0
  · rw [reserve, he, Nat.log_zero_right]; omega
  have := Nat.log_lt_of_lt_pow he hu
  unfold reserve
  omega

private theorem released {l k : ℕ} (hk : 8192 < k) (hc : k ≤ 800000000)
    (hl : l < k) (hg : k ≤ 2561*(k-l)+6148) :
    reserve l + 20 ≤ reserve k := by
  have h₀ : 19501 ≤ Nat.log 2 (scale k ^ digits) :=
    Nat.le_log_of_pow_le (by decide) (le_trans (by decide +kernel : 2^19501 ≤ 2045^digits)
      (Nat.pow_le_pow_left (by unfold scale; omega) _))
  have hs : 2561*scale l ≤ 2560*scale k := by unfold scale; omega
  have h₂ : 2*scale l^digits ≤ scale k^digits := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2560^digits by positivity)
    rw [←Nat.mul_assoc,←mul_pow]
    refine le_trans (Nat.mul_le_mul_right _
      (by decide +kernel : 2560^digits*2 ≤ 2561^digits)) ?_
    rw [←mul_pow]
    exact Nat.pow_le_pow_left hs _
  unfold reserve
  by_cases h : scale l ^ digits = 0
  · rw [h,Nat.log_zero_right]; omega
  have he : Nat.log 2 (scale l^digits)+1 ≤ Nat.log 2 (scale k^digits) := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ h)).trans h₂
  omega

private def cut (k s : ℕ) :=
  let m := min s 2560
  if k ≤ 800000000 then (5*m*k+12*m+17)/(5*(m+1)) else m*k/(m+1)

private theorem cut_bounds {k s : ℕ} (hk : 8192 < k) (hs : 2 ≤ s) :
    40 ≤ cut k s ∧ cut k s < k ∧
    (∀ H, clock (start H (cut k s)) (cut k s) (s+1) ≤ clock (start H k) k s) ∧
    5*(50 * min s 2560 + 49 - 50) * (k-1) ≤
      (50 * min s 2560 + 49) * (5*cut k s-12) := by
  let m := min s 2560
  let l := cut k s
  have hm : 2 ≤ m := by unfold m; omega
  have hm' : m ≤ 2560 := min_le_right _ _
  have hdef : l = if k ≤ 800000000 then (5*m*k+12*m+17)/(5*(m+1)) else m*k/(m+1) := rfl
  have hlow : (m+1)*l ≤ m*k + if k ≤ 800000000 then 6148 else 0 := by
    rw [hdef]
    split
    · nlinarith only [hm',Nat.mul_div_le (5*m*k+12*m+17) (5*(m+1))]
    · exact Nat.mul_div_le _ _
  have hhigh : m*k < (m+1)*l+(m+1) := by
    rw [hdef]
    split
    · have h := Nat.lt_div_mul_add (a:=5*m*k+12*m+17) (show 0<5*(m+1) by positivity)
      nlinarith only [hm,h]
    · rw [mul_comm (m+1)]
      exact Nat.lt_div_mul_add (by omega)
  have hl : l < k := by
    by_contra! h
    have := Nat.mul_le_mul_left (m+1) h
    split at hlow <;> nlinarith
  have hid : m*(k-l)+m*l = m*k := by rw [←Nat.mul_add,Nat.sub_add_cancel hl.le]
  have hpos : 40 ≤ l := by
    nlinarith only [hhigh,hm',hk,hid,Nat.mul_le_mul_right (k-l) hm,
      Nat.sub_add_cancel hl.le]
  have hgap := Nat.mul_le_mul_right (k-l) hm'
  refine ⟨hpos,hl,?_,?_⟩
  · intro H
    have h : s*(k-l)+s*l = s*k := by rw [← Nat.mul_add,Nat.sub_add_cancel hl.le]
    have hu := Nat.mul_le_mul_right (k-l) (show m ≤ s from min_le_left _ _)
    change clock (start H l) l (s+1) ≤ clock (start H k) k s
    unfold clock start
    by_cases hc : k ≤ 800000000
    · rw [if_pos hc] at hlow
      have hcredit := released hk hc hl (by
        nlinarith only [hlow,hgap,hid,Nat.sub_add_cancel hl.le])
      have hd : l*(s+1) ≤ k*s + 6148 := by nlinarith only [h,hid,hu,hlow]
      omega
    · rw [if_neg hc,add_zero] at hlow
      have hd : l*(s+1) ≤ k*s := by nlinarith only [h,hid,hu,hlow]
      exact Nat.add_le_add (Nat.add_le_add_left (reserve_mono hl.le) _)
        (Nat.div_le_div_right hd)
  · change 5*(50*m+49-50)*(k-1) ≤ (50*m+49)*(5*l-12)
    have h₁ := Nat.sub_add_cancel (show 50 ≤ 50*m+49 by omega)
    have h₂ := Nat.sub_add_cancel (show 1 ≤ k by omega)
    have h₃ := Nat.sub_add_cancel (show 12 ≤ 5*l by omega)
    by_cases hc : k ≤ 800000000
    · rw [if_pos hc] at hdef
      have ht := Nat.lt_div_mul_add (a:=5*m*k+12*m+17) (show 0<5*(m+1) by positivity)
      rw [←hdef] at ht
      nlinarith only [h₁,h₂,h₃,ht,hl,congrArg (fun z => z*(k-1)) h₁,
        congrArg (fun z => m*z) h₂,congrArg (fun z => m*z) h₃]
    · rw [if_neg hc,add_zero] at hlow
      have hg : 310000 + l ≤ k := by
        have h₄ : k ≤ 2561*(k-l) := by
          nlinarith only [hlow,hgap,hid,Nat.sub_add_cancel hl.le]
        omega
      nlinarith only [h₁,h₂,h₃,hhigh,hg,hm',congrArg (fun z => z*(k-1)) h₁,
        congrArg (fun z => m*z) h₂,congrArg (fun z => m*z) h₃]

private theorem descend {H k s p : ℕ} {x : ℚ} (hs : 320 ≤ s)
    (hp : p.Prime) (hb : p ≤ 2 ^ k) (hx : 2 ^ clock H k s ≤ x) :
    2 ^ clock H k (s-320) ≤ x / p := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hbp : (p : ℚ) ≤ 2 ^ k := by exact_mod_cast hb
  have he : clock H k (s-320) + k = clock H k s := by
    have : k*(s-320) + k*320 = k*s := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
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
  have hc : (allowance s - 50) * ((k:ℚ)-1) ≤ allowance s * ((cut k s:ℚ)-12/5) := by
    have hh := Nat.cast_le (α:=ℚ) |>.mpr hcost
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 50 ≤ 50*min s 2560+49),
      Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_mul,Nat.cast_sub (by omega : 12 ≤ 5*cut k s)] at hh
    rw [allowance_eq]
    push_cast at hh ⊢
    linarith only [hh]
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
    delta F neg d P ≤ fine_fee neg s * (F.mass/d * density P)

private def Shell (F : Family) (H k : ℕ) (P : Finset ℕ) : Prop :=
  ∀ (neg : Bool) (s d : ℕ), 2 ≤ s → (322 ≤ s ∨ neg = false) →
    0 < d → 2 ^ clock (start H k) k s ≤ F.budget/d →
    delta F neg d P ≤ (fine_fee neg (s+1) + fine_fee (!neg) (s-320)) *
      (F.mass/d * density (trunk P k s)) - fine_fee (!neg) (s-320) * (F.mass/d * density P)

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
          fine_fee (!neg) (s-320) * (F.mass/(d*p : ℕ) * density T) := by
        by_cases h : 322 ≤ s
        · refine hacc _ _ _ (by omega) (Nat.mul_pos hd hpp.pos) ?_
          rw [Nat.cast_mul,div_mul_eq_div_div]
          exact descend (by omega) hpp (hb p hp) hx
        · have hz : fine_fee true (s-320) = 1 := by
            rcases (show s-320 = 0 ∨ s-320 = 1 by omega) with hz | hz <;>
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
      refine settle (allowance_gt hs) (fine_fee_nonneg _ _) (fine_fee_nonneg _ _) hm ?_ hrule
      linarith only [mul_le_mul_of_nonneg_left (compare hk hs hP hb) hpos]

/-- Only the empty prime mask needs an arithmetic estimate: at a remaining
distribution budget of 2^⌊u/a⌋ it suffices to gain (117/115)^u/2 over the mass. -/
def Family.Start (F : Family) (a : ℕ := 2) : Prop :=
  ∀ (u d : ℕ), 0 < d → (2:ℚ)^(u/a) ≤ F.budget/d →
    (117/115:ℚ)^u * (|F.count d ∅ - F.mass/d| - F.loss d ∅) ≤ 2*(F.mass/d)

private theorem scale_step {r x : ℚ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 ≤ x) :
    (1-r)^4 * (4*x + 4*(4*(x*r))) ≤ 4*x := by
  have h : (1-r)^4 * (1+4*r) ≤ 1 := by
    calc
      _ ≤ (1-r)^4 * (1+r)^4 := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hr') _)
        linarith only [sq_nonneg r, pow_nonneg hr 3, pow_nonneg hr 4]
      _ = ((1-r)*(1+r))^4 := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by have := sub_nonneg.mpr hr'; positivity)
        (by linarith only [sq_nonneg r])
  linarith only [mul_le_mul_of_nonneg_right h hx]

private theorem scale_low (F : Family) (d : ℕ) {P : Finset ℕ}
    (hP : primes P) {u : ℕ} (hu : u < 80) :
    (117/115:ℚ)^u * delta F true d P * density P ^ 4 ≤ 4 * (F.mass/d) := by
  have hm := div_nonneg F.mass_nonneg (Nat.cast_nonneg d)
  have he : density P ≤ 1 := by
    simpa only [density, prod_empty] using density_subset hP (empty_subset _)
  have hD := (density_pos hP).le
  have hq : (117/115:ℚ)^u ≤ 4 :=
    (pow_le_pow_right₀ (by norm_num) hu.le).trans (by decide +kernel)
  have h := (trivial_lower F d P).trans (mul_le_of_le_one_right hm he)
  calc
    _ ≤ (4 * (F.mass/d)) * density P ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)
        |>.trans (mul_le_mul_of_nonneg_right hq hm)) (by positivity)
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hD he)

/-- Absolute-error bootstrap. Paying four powers of the Euler product
absorbs a factor of (117/115)^80 on a cofactor edge. The estimate is valid
at *every* cutoff, not just for a fixed tabulated set of small primes. -/
private theorem bootstrap (F : Family) {a : ℕ} (hstart : F.Start a) {k : ℕ} (hk : 80 ≤ k*a)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2^k)
    (neg : Bool) (u d : ℕ) (hd : 0 < d) (hx : 2 ^ clock 0 k (4*u) ≤ F.budget/d) :
    (117/115:ℚ)^u * delta F neg d P * density P ^ 4 ≤ 4 * (F.mass/d) := by
  induction P using Finset.induction_on generalizing neg u d with
  | empty =>
    have hu : u/a ≤ clock 0 k (4*u) := by
      unfold clock
      rw [show k*(4*u)=4*(k*u) by ring]
      have he : 80*(u/a) ≤ k*u := by
        refine (Nat.mul_le_mul_right _ hk).trans ?_
        rw [mul_assoc]
        exact Nat.mul_le_mul_left k (Nat.mul_div_le _ _)
      omega
    have h := hstart u d hd ((pow_le_pow_right₀ (by norm_num) hu).trans hx)
    simp only [delta, density, prod_empty, one_pow, mul_one]
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (by norm_num : (2:ℚ) ≤ 4)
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
    have h₂ : (117/115:ℚ)^u * delta F (!neg) (d*p) P * density P ^ 4 ≤
        4 * (4 * (F.mass / (d*p:ℕ))) := by
      have hm := div_nonneg F.mass_nonneg (Nat.cast_nonneg (d*p))
      by_cases h : 80 ≤ u
      · have he : 2 ^ clock 0 k (4*(u-80)) ≤ F.budget/(d*p:ℕ) := by
          rw [Nat.cast_mul, div_mul_eq_div_div]
          rw [show 4*(u-80)=4*u-320 by omega]
          exact descend (by omega) hp hpp hx
        have hv := ih ht hy (!neg) (u-80) (d*p) (Nat.mul_pos hd hp.pos) he
        have hq : (117/115:ℚ)^80 ≤ 4 := by decide +kernel
        rw [show (117/115:ℚ)^u = (117/115:ℚ)^80 * (117/115:ℚ)^(u-80) by
          rw [← pow_add, Nat.add_sub_of_le h], mul_assoc, mul_assoc,
          ← mul_assoc ((117/115:ℚ)^(u-80))]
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
      _ ≤ (117/115:ℚ)^u * (delta F neg d P + delta F (!neg) (d*p) P) *
          density (insert p P) ^ 4 := by
        have := (density_pos hP).le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
          (by positivity)
      _ = (1-1/(p:ℚ))^4 * ((117/115:ℚ)^u * delta F neg d P * density P ^ 4 +
          (117/115:ℚ)^u * delta F (!neg) (d*p) P * density P ^ 4) := by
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

private theorem combine_fee {a b c d : ℚ} (h : a*b*(4*16) ≤ a*b*(c*d))
    (h' : 1 ≤ a*b*16) : 4 ≤ a*(b*c)*d := by linarith only [h,h']

private theorem absorb {a b c d e : ℚ} (h : a*b*c^4 ≤ 4*d)
    (h' : 4*d ≤ e*a*c^5*d) : a*c^4*b ≤ a*c^4*(e*(d*c)) := by linarith only [h,h']

private theorem sufficient {D : ℚ} (hD : 1/32768 ≤ D) {s : ℕ} (hs : 2 ≤ s)
    (neg : Bool) : 4 ≤ fine_fee neg s * (117/115:ℚ)^(s/4+3280) * D^5 := by
  have hd : 0 ≤ D := (by norm_num : (0:ℚ) ≤ 1/32768).trans hD
  have hq : (2:ℚ)^81 ≤ (117/115:ℚ)^3280 := by
    rw [show (3280:ℕ) = 80 * 41 by rfl, pow_mul,
      show (81:ℕ) = 80+1 by rfl,pow_succ]
    exact le_trans (by decide +kernel : (2:ℚ)^80*2 ≤ (397/100)^41)
      (pow_le_pow_left₀ (by norm_num) (by decide +kernel) _)
  have hh : (4:ℚ)*16 ≤ (117/115:ℚ)^3280 * D^5 := by
    exact le_trans (by decide +kernel : (4:ℚ)*16 ≤ 2^81 * (1/32768)^5)
      (mul_le_mul hq (pow_le_pow_left₀ (by norm_num) hD 5) (by positivity) (by positivity))
  rw [pow_add]
  have h1 := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (fine_fee_nonneg neg s) (by positivity : 0 ≤ (117/115:ℚ)^(s/4)))
  exact combine_fee h1 (fee_seed hs neg)

private theorem initial (F : Family) (hstart : F.Start)
    {H k : ℕ} (hH : 1000000 ≤ H) (hk : 40 ≤ k) (hc : k ≤ 8192)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) : Accurate F H k P := by
  intro neg s d hs hd he
  have hw : clock 0 k (4*(s/4+3280)) ≤ clock (start H k) k s := by
    unfold clock start
    have hh := Nat.mul_le_mul_left k (by omega : 4*(s/4+3280) ≤ s+13120)
    rw [mul_add k s 13120] at hh
    omega
  have h := bootstrap F hstart (k:=k) (by omega) hP hb neg (s/4+3280) d hd
    ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hw).trans he)
  have hD := density_pos hP
  have hm := div_nonneg F.mass_nonneg (Nat.cast_nonneg d)
  have hv := mul_le_mul_of_nonneg_right (sufficient (small_scale hk hc hP hb) hs neg) hm
  refine le_of_mul_le_mul_left ?_
    (by positivity : 0 < (117/115:ℚ)^(s/4+3280) * density P ^ 4)
  exact absorb h hv

/-- The signed sieve with a general remainder. Only the empty-mask
estimate depends on the arithmetic family. -/
theorem Family.root (F : Family) {H : ℕ} (hH : 1000000 ≤ H) (hstart : F.Start)
    {k s : ℕ} (hk : 40 ≤ k) (hs : 2 ≤ s) (hx : 2 ^ (H + k*s/320) ≤ F.budget)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) :
    (1-fine_fee true s)*(F.mass*density P) - F.loss 1 P ≤ F.count 1 P ∧
    F.count 1 P ≤ (1+fine_fee false s)*(F.mass*density P) + F.loss 1 P := by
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
    have hc := reserve_upper k
    unfold clock start
    omega
  have hlo := all k hk P hP hb true s 1 hs (by decide) h
  have hhi := all k hk P hP hb false s 1 hs (by decide) h
  simp only [delta, Bool.false_eq_true, if_false, if_true, Nat.cast_one,div_one] at hlo hhi
  constructor <;> linarith only [hlo,hhi]

private theorem mask_density {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2^16) :
    (1/23:ℚ) ≤ density P := by
  have ht : primes (through (2^16)) := fun p h => (mem_filter.mp h).2
  refine le_trans ?_ (density_subset ht (fun p hp =>
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hP p hp).pos,hb p hp⟩,hP p hp⟩))
  have he := Level.ratio (by decide : 13 ≤ 16)
  have hfour : (62/1000:ℚ) ≤ density (through (2^13)) :=
    Legendre.Profile.euler_small.2.2.2.2.2.2.1
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he,hfour]

private theorem small_mask (F : Family) (hstart : F.Start 5) {P : Finset ℕ} (hP : primes P)
    (hb : ∀ p ∈ P, p ≤ 2^16) (neg : Bool) {s d L : ℕ} (hs : 2 ≤ s) (hd : 0 < d)
    (hx : 2^L ≤ F.budget/d) (hl : 16*s + 320*231 ≤ 320*L) :
    delta F neg d P ≤ fine_fee neg s * (F.mass/d * density P) := by
  have hw : clock 0 16 (4*(s/4+1155)) ≤ L := by unfold clock; omega
  have h := bootstrap F hstart (k:=16) (by decide) hP hb neg (s/4+1155) d hd
    ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hw).trans hx)
  have hD := density_pos hP
  have hm := div_nonneg F.mass_nonneg (Nat.cast_nonneg d)
  have hmin := mask_density hP hb
  have hy : (4:ℚ)*16 ≤ (117/115:ℚ)^1155 * density P ^ 5 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hmin 5)
      (by positivity : 0 ≤ (117/115:ℚ)^1155))
    decide +kernel
  have hv : 4 ≤ fine_fee neg s * (117/115:ℚ)^(s/4+1155) * density P ^ 5 := by
    rw [pow_add]
    exact combine_fee (mul_le_mul_of_nonneg_left hy
      (mul_nonneg (fine_fee_nonneg neg s) (by positivity))) (fee_seed hs neg)
  refine le_of_mul_le_mul_left ?_
    (by positivity : 0 < (117/115:ℚ)^(s/4+1155) * density P ^ 4)
  exact absorb h (mul_le_mul_of_nonneg_right hv hm)

open Legendre.Profile in
private theorem rankin_one (P : Finset ℕ) : 1 ≤ ∏ p ∈ P, rankinFactor p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [prod_insert hp]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right
      (div_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))) ih

open Legendre.Profile in
private theorem rankin_bound {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2^16) :
    ∏ p ∈ P, rankinFactor p ≤ 400*(75/53:ℚ)^12 := by
  let T := P.filter (· ≤ 8192)
  let U := P.filter (fun p => ¬p ≤ 8192)
  have hT : T ⊆ through 8192 := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hP p hp).pos,h⟩,hP p hp⟩
  have h₁ : ∏ p ∈ T, rankinFactor p ≤ 400 := by
    have h := mul_le_mul_of_nonneg_right (rankin_one (through 8192 \ T))
      (zero_le_one.trans (rankin_one T))
    rw [one_mul,prod_sdiff hT] at h
    exact h.trans rankin_small
  have hU : ∀ p ∈ U, p.Prime ∧ 2^13 < p ∧ p ≤ 2^16 := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact ⟨hP p hp,lt_of_not_ge h,hb _ hp⟩
  have h₂ : (53/75:ℚ) ≤ density U := by
    have h := Level.shell_ratio (by decide : 13 ≤ 16) hU
    norm_num at h
    linarith
  have h₃ : (∏ p ∈ U, rankinFactor p) * density U ^ 12 ≤ 1 := by
    unfold density
    rw [← prod_pow,← prod_mul_distrib]
    apply prod_le_one
    · intro p hp
      have hp1 : (1:ℚ) < p := by exact_mod_cast (hU _ hp).1.one_lt
      have hp0 : (0:ℚ) < p := by linarith
      exact mul_nonneg (add_nonneg zero_le_one (div_nonneg (pow_nonneg (by norm_num) _) hp0.le))
        (pow_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))) _)
    intro p hp
    have hpp := (hU _ hp).1
    have hi : Nat.log 2 p + 1 ≤ 16 := by
      have hlt : p < 2^16 := (hU _ hp).2.2.lt_of_ne (by
        intro he; exact (Nat.Prime.not_prime_pow (x:=2) (by decide : 2 ≤ 16)) (he ▸ hpp))
      exact Nat.log_lt_of_lt_pow hpp.ne_zero hlt
    have hp1 : (1:ℚ) < p := by exact_mod_cast hpp.one_lt
    let y := 1/(p:ℚ)
    have hy : 0 ≤ y := div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hy' : 0 ≤ 1-y := sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℚ) < p)).mpr (by linarith))
    have hpow : (117/115:ℚ)^(9*(Nat.log 2 p+1)) ≤ 12 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 117/115) (Nat.mul_le_mul_left 9 hi)).trans
        (by decide +kernel)
    have hstep : rankinFactor p ≤ (1+y)^12 := by
      have h := one_add_mul_le_pow (show (-2:ℚ) ≤ y by linarith) 12
      push_cast at h
      refine le_trans ?_ h
      unfold rankinFactor y
      rw [← mul_div_assoc,mul_one]
      exact add_le_add_right (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)) _
    refine (mul_le_mul_of_nonneg_right hstep (pow_nonneg hy' 12)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) hy') (by linarith [sq_nonneg y])
  have hv : ∏ p ∈ U, rankinFactor p ≤ (75/53:ℚ)^12 := by
    apply le_of_mul_le_mul_right _ (by norm_num : (0:ℚ) < (53/75)^12)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h₂ 12)
      (zero_le_one.trans (rankin_one U))).trans (h₃.trans ?_)
    norm_num
  rw [← prod_filter_mul_prod_filter_not P (· ≤ 8192)]
  exact mul_le_mul h₁ hv (zero_le_one.trans (rankin_one U)) (by norm_num)

open Legendre.Profile in
/-- The exponential cost of dividing by p is charged at the bit length of p.
For a short budget the trivial lower estimate starts the same induction. -/
private theorem rankin_error (F : Family) (hstart : F.Start 9) {P : Finset ℕ} (hP : primes P)
    (hb : ∀ p ∈ P, p ≤ 2^16) (neg : Bool) {d L : ℕ} (hd : 0 < d)
    (hx : 2^L ≤ F.budget/d) :
    (117/115:ℚ)^(9*L) * delta F neg d P ≤ 12*(F.mass/d)*(∏ p ∈ P, rankinFactor p) := by
  induction P using Finset.induction_on generalizing neg d L with
  | empty =>
    have hs := hstart (9*L) d hd (by rwa [show 9*L/9=L by omega])
    simp only [delta,density,prod_empty,mul_one]
    refine le_trans ?_ (hs.trans (mul_le_mul_of_nonneg_right (by norm_num : (2:ℚ) ≤ 12)
      (div_nonneg F.mass_nonneg (Nat.cast_nonneg _))))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sub_le_sub_right
    split
    · rw [← neg_sub]
      exact neg_le_abs _
    · exact le_abs_self _
  | @insert p P hnot ih =>
    have hp := hP p (mem_insert_self _ _)
    have ht : primes P := fun q h => hP q (mem_insert_of_mem h)
    have hy : ∀ q ∈ P, q ≤ 2^16 := fun q h => hb q (mem_insert_of_mem h)
    let i := Nat.log 2 p+1
    have hi : i ≤ 16 := by
      have hlt := (hb p (mem_insert_self _ _)).lt_of_ne (by
        intro he; exact (Nat.Prime.not_prime_pow (x:=2) (by decide : 2 ≤ 16)) (he ▸ hp))
      exact Nat.log_lt_of_lt_pow hp.ne_zero hlt
    have triv (m : ℕ) (Q : Finset ℕ) (hQ : primes Q) (hl : L < i) :
        (117/115:ℚ)^(9*L) * delta F true m Q ≤ 12*(F.mass/m)*(∏ p ∈ Q, rankinFactor p) := by
      have hv : density Q ≤ 1 := by
        simpa only [density,prod_empty] using density_subset hQ (empty_subset _)
      have hn := div_nonneg F.mass_nonneg (Nat.cast_nonneg m)
      refine (mul_le_mul_of_nonneg_left ((trivial_lower F m Q).trans
        (mul_le_of_le_one_right hn hv)) (by positivity)).trans ?_
      have hu : (117/115:ℚ)^(9*L) ≤ 12 :=
        (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 117/115)
          (Nat.mul_le_mul_left 9 (hl.le.trans hi))).trans (by decide +kernel)
      exact (mul_le_mul_of_nonneg_right hu hn).trans
        (le_mul_of_one_le_right (by positivity) (rankin_one Q))
    by_cases hsmall : L < i ∧ neg = true
    · rw [hsmall.2]; exact triv _ _ hP hsmall.1
    have h₁ := ih ht hy neg hd hx
    have h₂ : (117/115:ℚ)^(9*L) * delta F (!neg) (d*p) P ≤
        (117/115:ℚ)^(9*i)*(12*(F.mass/(d*p:ℕ))*(∏ p ∈ P, rankinFactor p)) := by
      by_cases h : i ≤ L
      · have hw : 2^(L-i) ≤ F.budget/(d*p:ℕ) := by
          rw [Nat.cast_mul,div_mul_eq_div_div,le_div_iff₀ (by exact_mod_cast hp.pos : (0:ℚ) < p)]
          have hq : (p:ℚ) ≤ 2^i := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
          refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_
          rwa [←pow_add,Nat.sub_add_cancel h]
        have he := ih ht hy (!neg) (Nat.mul_pos hd hp.pos) hw
        rw [show 9*L = 9*i+9*(L-i) by omega,pow_add,mul_assoc]
        exact mul_le_mul_of_nonneg_left he (by positivity)
      · have he : (!neg) = true := by
          cases neg
          · rfl
          · exact (hsmall ⟨lt_of_not_ge h,rfl⟩).elim
        rw [he]
        have hm := div_nonneg F.mass_nonneg (Nat.cast_nonneg (α:=ℚ) (d*p))
        exact (triv _ _ ht (lt_of_not_ge h)).trans
          (le_mul_of_one_le_left (mul_nonneg (by positivity) (zero_le_one.trans (rankin_one P)))
            (one_le_pow₀ (by norm_num)))
    refine (mul_le_mul_of_nonneg_left (delta_insert F ht hp hnot neg d)
      (by positivity : 0 ≤ (117/115:ℚ)^(9*L))).trans ?_
    rw [mul_add,prod_insert hnot]
    rw [Nat.cast_mul,div_mul_eq_div_div] at h₂
    refine (add_le_add h₁ h₂).trans_eq ?_
    unfold rankinFactor i
    ring

open Legendre.Profile in
private theorem rankin_mask (F : Family) (hstart : F.Start 9) {P : Finset ℕ} (hP : primes P)
    (hb : ∀ p ∈ P, p ≤ 2^16) (neg : Bool) {s d L : ℕ} (hs : 2 ≤ s) (hd : 0 < d)
    (hx : 2^L ≤ F.budget/d) (hl : 16*s + 320*120 ≤ 320*L) :
    delta F neg d P ≤ fine_fee neg s * (F.mass/d * density P) := by
  have hmin := mask_density hP hb
  have h₁ : 12*(∏ p ∈ P, rankinFactor p) ≤ (117/115:ℚ)^1080 / 16 * density P := by
    refine (mul_le_mul_of_nonneg_left (rankin_bound hP hb) (by norm_num : (0:ℚ) ≤ 12)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmin (by decide +kernel : 0 ≤ (117/115:ℚ)^1080 / 16))
    decide +kernel
  have h₂ : (117/115:ℚ)^1080 / 16 ≤ (117/115:ℚ)^(9*L) * fine_fee neg s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 117/115)
      (by omega : 1080+s/4 ≤ 9*L)) (fine_fee_nonneg neg s))
    rw [pow_add,mul_assoc,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith only [fee_seed hs neg]) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (117/115:ℚ)^(9*L))
  refine (rankin_error F hstart hP hb neg hd hx).trans ?_
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ (density_pos hP).le)
  rw [mul_right_comm (12:ℚ)]
  exact (mul_le_mul_of_nonneg_right h₃ (div_nonneg F.mass_nonneg (Nat.cast_nonneg d))).trans_eq (by ring)

/-- The stronger empty-mask estimate supports a shorter starting reserve.
The original seed remains available for families known only at u/5. -/
inductive Seed where
  | uniform
  | rankin

def Seed.rate : Seed → ℕ
  | .uniform => 5
  | .rankin => 9

def Seed.bits : Seed → ℕ
  | .uniform => 231
  | .rankin => 120

private theorem seed_mask (F : Family) (seed : Seed) (hstart : F.Start seed.rate)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2^16)
    (neg : Bool) {s d L : ℕ} (hs : 2 ≤ s) (hd : 0 < d)
    (hx : 2^L ≤ F.budget/d) (hl : 16*s + 320*seed.bits ≤ 320*L) :
    delta F neg d P ≤ fine_fee neg s * (F.mass/d * density P) := by
  cases seed
  · exact small_mask F hstart hP hb neg hs hd hx hl
  · exact rankin_mask F hstart hP hb neg hs hd hx hl

private theorem peel (F : Family) {P T : Finset ℕ} (hP : primes P) (ht : T ⊆ P)
    (neg : Bool) (d : ℕ) {u v : ℚ}
    (hbase : delta F neg d T ≤ u * (F.mass/d * density T))
    (hchild : ∀ U ⊂ P, ∀ p ∈ P, delta F (!neg) (d*p) U ≤ v * (F.mass/(d*p : ℕ) * density U)) :
    delta F neg d P ≤ (u+v)*(F.mass/d*density T) - v*(F.mass/d*density P) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases he : P ⊆ T
    · rw [Subset.antisymm he ht]; linarith only [hbase]
    obtain ⟨p,hp,hpt⟩ := not_subset.mp he
    let U := P.erase p
    have hu : U ⊂ P := erase_ssubset hp
    have hU : primes U := fun q hq => hP q (hu.1 hq)
    have hsub : T ⊆ U := subset_erase.mpr ⟨ht,hpt⟩
    have h₁ := ih U hu hU hsub (fun V hv q hq => hchild V (ssubset_trans hv hu) q (hu.1 hq))
    have h₂ := hchild U hu p hp
    have hf : p ∉ U := notMem_erase _ _
    have hi : insert p U = P := insert_erase hp
    refine (hi ▸ delta_insert F hU (hP p hp) hf neg d : delta F neg d P ≤
      delta F neg d U + delta F (!neg) (d*p) U).trans ?_
    rw [show density P = (1-1/(p:ℚ))*density U by rw [← hi,density_insert hf]]
    rw [Nat.cast_mul,div_mul_eq_div_div] at h₂
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁,h₂]

/-- The reserve pays 41/3200 of a bit on a precision step.
A divisor step costs at most c+41/10 bits and keeps the precision reserve. -/
private theorem euler_bound (F : Family) (seed : Seed) (hstart : F.Start seed.rate) (r : ℕ) {c : ℚ}
    (hc : 119/10 ≤ c) (hcap : c ≤ 119/10*(2561/2560:ℚ)^r)
    {P : Finset ℕ} (hP : primes P) (hf : Fits P (c+7/10))
    (neg : Bool) {s d L : ℕ} (hs : 2 ≤ s) (hd : 0 < d)
    (hx : 2^L ≤ F.budget/d) (hl : (c+41/10)*s + 41/10*r + 320*(seed.bits+1) ≤ 320*(L:ℚ)) :
    delta F neg d P ≤ fine_fee neg s * (F.mass/d * density P) := by
  have hc0 : 0 < c := by linarith
  induction r generalizing c P neg s d L with
  | zero =>
    rw [pow_zero,mul_one] at hcap
    refine seed_mask F seed hstart hP ?_ neg hs hd hx ?_
    · intro p hp
      have hh := hf.size (by linarith) hP hp
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le.trans
        (Nat.pow_le_pow_right (by decide) (by exact_mod_cast
          (show (Nat.log 2 p:ℚ)+1 ≤ 16 by linarith)))
    · exact_mod_cast (show 16*(s:ℚ)+320*seed.bits ≤ 320*L by
        linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) s)])
  | succ r ih =>
    induction P using Finset.strongInductionOn generalizing neg s d L with
    | _ P sub =>
      have hm := div_nonneg F.mass_nonneg (Nat.cast_nonneg d)
      rcases fee_rule hs neg with ⟨rfl,hfree⟩ | ⟨hok,hrule⟩
      · exact (trivial_lower _ _ _).trans (le_mul_of_one_le_left
          (mul_nonneg hm (density_pos hP).le) hfree)
      let m : ℚ := (min s 2560 : ℕ)
      let b := c*m/(m+1)
      have hm0 : (2:ℚ) ≤ m := by unfold m; exact_mod_cast (show 2 ≤ min s 2560 by omega)
      have hm1 : m ≤ 2560 := by unfold m; exact_mod_cast min_le_right s 2560
      have hm2 : m ≤ s := by unfold m; exact_mod_cast min_le_left s 2560
      have hm3 : 0 < m := by linarith
      have hb : 0 < b := div_pos (mul_pos hc0 hm3) (by linarith)
      obtain ⟨T,ht,hfit,hscale⟩ := hf.step hc0 hP hs
      have hT : primes T := fun p h => hP p (ht h)
      have hbase : delta F neg d T ≤ fine_fee neg (s+1) * (F.mass/d*density T) := by
        have small (hu : ∀ p ∈ T, p ≤ 2^16) : delta F neg d T ≤
            fine_fee neg (s+1) * (F.mass/d*density T) := by
          refine seed_mask F seed hstart hT hu neg (by omega) hd hx ?_
          push_cast at hl
          have he : 16*((s:ℚ)+1)+320*seed.bits ≤ 320*L := by
            linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) s),
              Nat.cast_nonneg (α:=ℚ) r]
          exact_mod_cast he
        rcases hfit with hfit|hsmall
        · by_cases h : 119/10 ≤ b
          · have htop : b ≤ 119/10*(2561/2560:ℚ)^r := by
              rw [pow_succ] at hcap
              unfold b
              rw [div_le_iff₀ (by positivity)]
              linarith only [mul_le_mul_of_nonneg_right hcap hm3.le,
                mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ (2561/2560:ℚ)^r)]
            have hnext : b*(s+1:ℚ) ≤ c*s := by
              unfold b
              field_simp
              linarith
            apply ih h htop hT hfit neg (by omega) hd hx
            all_goals push_cast at hl ⊢; linarith
          · apply small
            intro p hp
            have hh := Fits.size (c:=b+7/10) hfit (by linarith) hT hp
            exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le.trans
              (Nat.pow_le_pow_right (by decide) (by exact_mod_cast
                (show (Nat.log 2 p:ℚ)+1 ≤ 16 by linarith)))
        · exact small hsmall
      refine (peel F hP ht neg d hbase (v:=fine_fee (!neg) (s-320)) ?_).trans
        (settle (allowance_gt hs) (fine_fee_nonneg _ _) (fine_fee_nonneg _ _)
          (mul_nonneg hm (density_pos hP).le) ?_ hrule)
      case refine_2 => linarith only [mul_le_mul_of_nonneg_left hscale hm]
      intro U hu p hp
      by_cases h : 322 ≤ s
      · let i := Nat.log 2 p + 1
        have hi : (i:ℚ) ≤ c+41/10 := by
          unfold i
          push_cast
          linarith only [hf.size (by linarith) hP hp]
        have hiL : i ≤ L := by
          have hs' : (320:ℚ) ≤ s := by exact_mod_cast (show 320 ≤ s by omega)
          exact_mod_cast (show (i:ℚ) ≤ L by
            linarith [mul_le_mul_of_nonneg_left hs' (by linarith : 0 ≤ c+41/10),
              Nat.cast_nonneg (α:=ℚ) (r+1)])
        have hw : 2^(L-i) ≤ F.budget / (d*p:ℕ) := by
          rw [Nat.cast_mul,div_mul_eq_div_div,le_div_iff₀ (by exact_mod_cast (hP p hp).pos : (0:ℚ) < p)]
          have hp' : (p:ℚ) ≤ 2^i := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
          refine (mul_le_mul_of_nonneg_left hp' (by positivity)).trans ?_
          rwa [← pow_add,Nat.sub_add_cancel hiL]
        refine sub U hu (fun q hq => hP q (hu.1 hq)) (hf.subset (by linarith) hP hu.1)
          _ (by omega) (Nat.mul_pos hd (hP p hp).pos) hw ?_
        rw [Nat.cast_sub (by omega : 320 ≤ s),Nat.cast_sub hiL]
        push_cast at hl ⊢
        linarith only [hl,hi]
      · have hz : fine_fee true (s-320) = 1 := by
          rcases (show s-320 = 0 ∨ s-320 = 1 by omega) with hz | hz <;>
            rw [hz] <;> decide +kernel
        rw [hok.resolve_left h,Bool.not_false,hz,one_mul]
        exact trivial_lower _ _ _

/-- Either the uniform dyadic reserve or a product-scale reserve
paying for r precision steps and the initial rounding at the root. -/
def Ready (H k s : ℕ) (seed : Seed := .uniform) : Prop :=
  1000000 ≤ H ∨ ∃ r : ℕ, (k:ℚ) ≤ 119/10*(2561/2560:ℚ)^r ∧ 41*r + 24*s + 3200*(seed.bits+2) ≤ 3200*H

/-- The same signed profile, with either reserve. -/
theorem Family.root_at (F : Family) {H k s : ℕ} {seed : Seed} (hH : Ready H k s seed) (hstart : F.Start seed.rate)
    (hk : 40 ≤ k) (hs : 2 ≤ s) (hx : 2 ^ (H + k*s/320) ≤ F.budget)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2 ^ k) :
    (1-fine_fee true s)*(F.mass*density P) - F.loss 1 P ≤ F.count 1 P ∧
    F.count 1 P ≤ (1+fine_fee false s)*(F.mass*density P) + F.loss 1 P := by
  rcases hH with ho|⟨r,hu,hr⟩
  · refine F.root ho ?_ hk hs hx hP hb
    intro u d hd hy
    exact hstart u d hd ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
      (by cases seed <;> simp only [Seed.rate] <;> omega : u/seed.rate ≤ u/2)).trans hy)
  have hc : 119/10 ≤ (k:ℚ)-17/10 := by
    linarith only [show (40:ℚ) ≤ k by exact_mod_cast hk]
  have ht : (k:ℚ)-17/10 ≤ 119/10*(2561/2560:ℚ)^r := (sub_le_self _ (by norm_num)).trans hu
  have hl : ((k:ℚ)-17/10+41/10)*s + 41/10*r + 320*(seed.bits+1) ≤ 320*((H+k*s/320:ℕ):ℚ) := by
    have hh : 10*(k*s)+24*s+41*r+3200*(seed.bits+1) ≤ 3200*(H+k*s/320) := by omega
    linarith only [show 10*((k:ℚ)*s)+24*s+41*r+3200*(seed.bits+1) ≤ 3200*((H+k*s/320:ℕ):ℚ) by exact_mod_cast hh]
  have he (neg : Bool) := euler_bound F seed hstart r hc ht hP (by rw [show (k:ℚ)-17/10+7/10=k-1 by ring]; exact fits_initial hP hb) neg hs
    (by decide : 0 < 1) (by simpa using hx : 2^(H+k*s/320) ≤ F.budget / ((1:ℕ):ℚ)) hl
  have hlo := he true
  have hhi := he false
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

/-- Interval profile with a reserve chosen for the mask and precision. -/
theorem fine_profile_at {H k s : ℕ} {seed : Seed} (hH : Ready H k s seed) (hk : 40 ≤ k)
    (a b : ℕ) (x : ℚ) : 2 ≤ s → aligned a b x →
    2 ^ (H + k*s/320) ≤ x → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ k) →
    (1-fine_fee true s)*(x*density P) ≤ (sift P a b).card ∧
    ((sift P a b).card : ℚ) ≤ (1+fine_fee false s)*(x*density P) := by
  intro hs ha hx P hp
  have hx' : 0 ≤ x := (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) _).trans hx
  let F := interval a b x hx'
  have start : F.Start 9 := by
    intro u d hd hy
    have hc := error_crude (S := ∅) (by simp [primes]) (aligned_div ha hd)
    simp only [error, density, prod_empty, mul_one, card_empty, pow_zero] at hc
    change (117/115:ℚ)^u * (|((sift ∅ (a/d) (b/d)).card:ℚ) - x/d| - 0) ≤ 2*(x/d)
    rw [sub_zero]
    refine (mul_le_of_le_one_right (by positivity) hc).trans ?_
    calc
      _ ≤ (117/115:ℚ)^(8+9*(u/9)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 2 * (2:ℚ)^(u/9) := by
        rw [pow_add,pow_mul]
        exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          (by positivity) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (by norm_num)
  have hs' : F.Start seed.rate := by
    intro u d hd hy
    exact start u d hd ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
      (by cases seed <;> simp only [Seed.rate] <;> omega : u/9 ≤ u/seed.rate)).trans hy)
  have he := F.root_at hH hs' hk hs hx (P := P) (fun p h => (hp p h).1)
    (fun p h => (hp p h).2)
  simpa only [F,interval,Nat.div_one,sub_zero,add_zero] using he

/-- Two-sided bounds for every prime mask, homogeneous under division.
The ratio of logarithmic width to logarithmic prime cutoff is s/320. -/
theorem fine_profile (H : ℕ) (hH : 1000000 ≤ H) : ∀ k : ℕ, 40 ≤ k →
    ∀ (s a b : ℕ) (x : ℚ), 2 ≤ s → aligned a b x →
    2 ^ (H + k*s/320) ≤ x → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ k) →
    (1-fine_fee true s)*(x*density P) ≤ (sift P a b).card ∧
    ((sift P a b).card : ℚ) ≤ (1+fine_fee false s)*(x*density P) := by
  intro k hk s a b x
  exact fine_profile_at (seed:=.uniform) (Or.inl hH) hk a b x

/-- Two-sided bounds for every prime mask, homogeneous under division.
The ratio of logarithmic width to logarithmic prime cutoff is s/80. -/
theorem profile (H : ℕ) (hH : 1000000 ≤ H) : ∀ k : ℕ, 40 ≤ k →
    ∀ (s a b : ℕ) (x : ℚ), 2 ≤ s → aligned a b x →
    2 ^ (H + k*s/80) ≤ x → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ k) →
    (1-fee true s)*(x*density P) ≤ (sift P a b).card ∧
    ((sift P a b).card : ℚ) ≤ (1+fee false s)*(x*density P) := by
  intro k hk s a b x hs ha hx
  refine fine_profile H hH k hk (4*s) a b x (by omega) ha ?_
  rwa [show H+k*(4*s)/320=H+k*s/80 by rw [show k*(4*s)=4*(k*s) by ring]; omega]

end Legendre.LinearSieve
