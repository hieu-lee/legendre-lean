import Legendre.SmoothEuler
import Legendre.FactorTransfer

/-! A calibrated absolute upper price for true prime cofactors, for an
arbitrary prime mask in a prescribed square window. -/
open Finset
namespace Legendre.LinearSieve.Factor.Switch
open Legendre.Rough

def primeRows (a x : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ p ∈ P, w p * (((Ioc (a/p) ((a+x)/p)).filter Nat.Prime).card:ℚ)

def rowCount (a x p : ℕ) := ((Ioc (a/p) ((a+x)/p)).filter Nat.Prime).card

theorem prime_rows_sift {k n a x r l u : ℕ} (seg : Segment k n a x r)
    (hl : l ≤ 10000) (he : u ≤ 10000) {P : Finset ℕ} {w : ℕ → ℚ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^(u*k)) (hw : ∀ p ∈ P, 0 ≤ w p) :
    primeRows a x P w ≤ B a x P w 1 (through (2^(l*k))) := by
  have hn : 2^(10000*k) ≤ n := (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans seg.low
  unfold primeRows B
  exact sum_le_sum fun p h => by
    rw [mul_one]
    apply mul_le_mul_of_nonneg_left _ (hw p h)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q hq
    obtain ⟨hit,qp⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hit,?_⟩
    intro d hd dd
    have dsize := (mem_Ioc.mp (mem_filter.mp hd).1).2
    have eq := (Nat.prime_dvd_prime_iff_eq (mem_filter.mp hd).2 qp).mp dd
    have y : 2^(l*k) ≤ n := (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k hl)).trans hn
    have m : p ≤ n := (hp p h).2.trans ((Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right k he)).trans hn)
    have yy := (Nat.le_div_iff_mul_le (hp p h).1.pos).mpr
      ((Nat.mul_le_mul y m).trans ((by rw [sq] : n*n ≤ n^2).trans seg.left))
    exact ((eq ▸ dsize).trans yy).not_gt (mem_Ioc.mp hit).1

private theorem Euler.block {m : ℕ} (hm : 1000000 ≤ m) :
    (75*m:ℚ)*density (through (2^(64*m))) ≤ 1 := by
  let G := Euler.part (64*m) (2^(172*m))
  let V := density (through (2^(64*m)))
  have price := Euler.charge hm
  have split := Euler.split (64*m) (2^(172*m))
  have full := Mertens.harmonic_dyadic_lower (172*m)
  change _ ≤ Euler.H (2^(172*m)) at full
  change _ ≤ (∑ j ∈ G, 1/(j:ℚ)) + _ at split
  have budget := Mertens.finite_smooth_reciprocal (172*m)
    (S:=through (2^(64*m))) (fun _ hx => (mem_filter.mp hx).2)
  change V*(∑ j ∈ G, 1/(j:ℚ)) ≤ 1 at budget
  push_cast at full
  have enough : (75:ℚ)*m ≤ ∑ j ∈ G,1/(j:ℚ) := by
    linarith only [price,split,full,Nat.cast_nonneg (α:=ℚ) m]
  exact (mul_le_mul_of_nonneg_right enough (density_pos (fun _ hx => (mem_filter.mp hx).2)).le).trans
    ((le_of_eq (mul_comm _ _)).trans budget)

/-- Upper to complement the certified Mertens lower at the same n-log scale. -/
theorem density_upper {j : ℕ} (hj : 64000000 ≤ j) :
    (j:ℚ)*density (through (2^j)) ≤ 854/1000 := by
  let m := j/64
  have hm : 1000000 ≤ m := by unfold m; omega
  have hi : 64*m ≤ j := by unfold m; omega
  have hu : j ≤ 64*m+63 := by unfold m; omega
  have h := Euler.block hm
  have sub : through (2^(64*m)) ⊆ through (2^j) := by
    intro p hp
    obtain ⟨hit,pr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hit).1,(mem_Ioc.mp hit).2.trans
      (Nat.pow_le_pow_right (by decide) hi)⟩,pr⟩
  have vv := density_subset (fun _ hx => (mem_filter.mp hx).2) sub
  have jr : (j:ℚ) ≤ 64*m+63 := by exact_mod_cast hu
  have mr : (1000000:ℚ) ≤ m := by exact_mod_cast hm
  have scale : (j:ℚ) ≤ (854/1000)*(75*m) := by linarith only [jr,mr]
  have v0 := (density_pos (S:=through (2^j)) (fun _ hx => (mem_filter.mp hx).2)).le
  have he := mul_le_mul scale vv v0 (by positivity)
  change (j:ℚ)*density (through (2^j)) ≤ (854/1000)*(75*m)*density (through (2^(64*m))) at he
  linarith only [he,h]

/-- Uniform in arbitrary selections of small prime divisors. The level is
1.2480 minus the host p-cell exponent, with an absolute constant 1.53
per half-level and a single aggregate error x/t^5. -/
theorem absolute_cap {k n a x r u : ℕ} (hk : 1000000000 ≤ k)
    (seg : Segment k n a x r) (hu : u ≤ 9997)
    {P : Finset ℕ} {w : ℕ → ℚ} (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^(u*k))
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) :
    let l := (12480-u)/2
    primeRows a x P w ≤ (153/100)/((l:ℚ)*k) * X x P w + x/(Nat.log 2 n:ℚ)^5 := by
  intro l
  have hl : 1 ≤ l := by unfold l; omega
  have hlim : l ≤ 10000 := by unfold l; omega
  have hK : 64000000 ≤ l*k := by
    have := Nat.mul_le_mul_right k hl; omega
  have hd := density_upper hK
  have hpos : 0 < (l:ℚ)*k := mul_pos
    (by exact_mod_cast (show 0 < l by omega)) (by exact_mod_cast (show 0 < k by omega))
  have V0 := (density_pos (S:=through (2^(l*k))) (fun _ hx => (mem_filter.mp hx).2)).le
  have X0 : 0 ≤ X x P w := mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun p h => div_nonneg (hw p h).1 (Nat.cast_nonneg _))
  have hF : 1+fine_fee false 640 ≤ 179/100 := by decide +kernel
  have Vc : (1+fine_fee false 640)*density (through (2^(l*k))) ≤ (153/100)/((l:ℚ)*k) := by
    apply (mul_le_mul_of_nonneg_right hF V0).trans
    rw [le_div_iff₀ hpos]
    push_cast at hd
    linarith only [hd]
  have H := (outer hk seg hl hlim (by decide : 2 ≤ 640) (by decide) hu
    (by unfold l; omega : l*640+320*u ≤ 320*12480) hp
    (fun p h => ⟨(hw p h).1,(abs_of_nonneg (hw p h).1).symm ▸ (hw p h).2⟩)).2
  have cap := (prime_rows_sift seg hlim (by omega : u ≤ 10000) hp (fun p h => (hw p h).1)).trans H
  have hh := mul_le_mul_of_nonneg_right Vc X0
  have eq : (1+fine_fee false 640)*(X x P w*density (through (2^(l*k)))) =
      ((1+fine_fee false 640)*density (through (2^(l*k))))*X x P w := by ring
  exact cap.trans (add_le_add (eq.le.trans hh) (le_refl _))

end Legendre.LinearSieve.Factor.Switch
