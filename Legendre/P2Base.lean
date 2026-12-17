import Legendre.EulerProfile
import Legendre.Mertens
import Legendre.Repeated

/-!
# Weighted cofactor charges in a square window

Uniformity in the cutoff exponent l lets us pass from one shell to
the next without changing the square-window index. The second-layer
loss and aggregate divisor error use the same local Euler mass.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough Legendre.Repeated

private theorem scale {l : ℕ} (hl : 64 ≤ l) : 60000000*4500*l ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

private theorem relative (n : ℕ) {l d : ℕ} (hl : 1000000000 ≤ l) (hd : 60000000*l ≤ d) :
    4*(n:ℚ)/d ≤ (n*density (through (2^l)))/10000000 := by
  have hp : (0:ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  have he := Mertens.euler_lower (k := l) (by omega)
  have hden : 0 ≤ density (through (2^l)) :=
    (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have hd' : 60000000*(l:ℚ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ hp (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℚ) n),
    mul_le_mul_of_nonneg_left hd' (mul_nonneg (Nat.cast_nonneg (α := ℚ) n) hden),
    Nat.cast_nonneg (α := ℚ) n]

/-- Squarefree labels free of small prime divisors in a translated interval. -/
def clipped (a x z : ℕ) : Finset ℕ :=
  (sift (through z) a (a+x)).filter Squarefree

/-- The repeated-factor loss depends only on the ambient square window
and the number of positions, not on their spacing. -/
theorem square_loss_on {k n l a x r : ℕ} (hlow : 1000 ≤ l) (hhigh : l ≤ 4500)
    (hk : 1000000 ≤ k) (seg : Segment k n a x r)
    {I : Finset ℕ} (hI : I ⊆ Ioc (n^2) (n^2+2*n)) :
    let S := through (2^(l*k))
    let A := I.filter fun m => ∀ p ∈ S, ¬p ∣ m
    (A.card:ℚ) ≤ (A.filter Squarefree).card + x*density S/10000000 := by
  intro S A
  let z := 2^(l*k)
  have hkl : 1000*k ≤ l*k := Nat.mul_le_mul_right k hlow
  have hk₂ : l*k ≤ 4500*k := Nat.mul_le_mul_right k hhigh
  have hl : 1000000000 ≤ l*k := (Nat.mul_le_mul_left 1000 hk).trans hkl
  have hr : r ≤ 700*k := by have := seg.deep; have := seg.top; omega
  have hcube : (2^(k+r))^3 ≤ n := by
    rw [← Nat.pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans seg.low
  have hs : hits n z n ⊆ hits n (2^(k+r)) n := by
    rintro ⟨d,r'⟩ h
    obtain ⟨h₁,h₂⟩ := mem_hits.mp h
    exact mem_hits.mpr ⟨(Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : k+r ≤ l*k)).trans_lt h₁,h₂⟩
  have hsize : 2^(k+r)*(hits n z n).card ≤ 4*n := by
    refine (Nat.mul_le_mul_left _ (card_le_card hs)).trans ?_
    have := joint_bound n (2^(k+r)) (by positivity)
    omega
  have hh : ((hits n z n).card:ℚ) ≤ 4*(x:ℚ)/(↑(2^k:ℕ)) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    have h' : 2^k * (hits n z n).card ≤ 4*x := by
      refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2^r)
      rw [mul_right_comm, ← pow_add, mul_assoc 4]
      exact hsize.trans (Nat.mul_le_mul_left 4 seg.width)
    exact_mod_cast h'
  have hc : A ⊆ A.filter Squarefree ∪ (hits n z n).image reconstruct := by
    intro m hm
    obtain ⟨hi,hp⟩ := mem_filter.mp hm
    have hm' : m ∈ sift (through z) (n^2) (n^2+2*n) := mem_filter.mpr
      ⟨hI hi,hp⟩
    rcases mem_union.mp (lost_covered n z hm') with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,(mem_filter.mp h).2⟩)
    · exact mem_union_right _ h
  have h := (card_le_card hc).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  refine le_trans ?_ (add_le_add_right
    (hh.trans (relative x hl (by have := scale (show 64 ≤ k by omega); omega))) ((A.filter Squarefree).card:ℚ))
  exact_mod_cast h

/-- The polynomially small remainder fits the common relative error budget. -/
theorem residue_loss {k n l : ℕ} (x : ℕ) (hlow : 1000 ≤ l) (hhigh : l ≤ 4500)
    (hk : 1000000 ≤ k) (hn : 2^(10000*k) ≤ n) :
    (x:ℚ)/(Nat.log 2 n:ℚ)^5 ≤ (x*density (through (2^(l*k))))/10000000 := by
  let t := Nat.log 2 n
  have ht : 10000*k ≤ t := Nat.le_log_of_pow_le (by decide) hn
  have hk₁ : k ≤ l*k := Nat.le_mul_of_pos_left k (by omega)
  have hk₂ : l*k ≤ 4500*k := Nat.mul_le_mul_right k hhigh
  have hm : 60000000*(l*k) ≤ t^5 := by
    have h₁ : 60000000*(l*k) ≤ t*t := by
      have hh := Nat.mul_le_mul_right t (show 27000000 ≤ t by omega)
      omega
    rw [← pow_two] at h₁
    exact h₁.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hscale : 1000000000 ≤ l*k := le_trans
    (Nat.mul_le_mul (by decide : 1000 ≤ 1000) hk) (Nat.mul_le_mul_right k hlow)
  have hr := relative x hscale hm
  rw [Nat.cast_pow] at hr
  exact le_trans (div_le_div_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α := ℚ) x] : (x:ℚ) ≤ 4*x) (by positivity)) hr

/-- The uniform aggregate upper bound at one fixed cutoff. -/
def ChildBounds (k n l a x : ℕ) : Prop :=
  let A := clipped a x (2^(l*k))
  let M := (x:ℚ)*density (through (2^(l*k)))
    ∀ s v : ℕ, 2 ≤ s → l*s + 320 ≤ 320*v → v ≤ 15000 →
    ∀ (P : Finset ℕ) (w : ℕ → ℚ), (∀ p ∈ P, 0 < p ∧ 0 ≤ w p) →
    (∑ d ∈ Icc 1 (2^(v*k)), |B a x P w d ∅ - X x P w/d|) ≤ x / ((Nat.log 2 n:ℚ)^5) →
    (∑ p ∈ P, w p*(A.filter (p ∣ ·)).card) ≤
      (1+fine_fee false s)*M*(∑ p ∈ P, w p/p) + M/10000000

/-- Signed baseline and cofactor estimates simultaneous across all
cutoffs between the starting and final masks. -/
theorem calibrated : ∀ k n a x r : ℕ, 1000000 ≤ k → Segment k n a x r →
    ∀ l : ℕ, 1000 ≤ l → l ≤ 4500 →
    (∀ s : ℕ, 2 ≤ s → l*s+320 ≤ 3200000 →
      (1-fine_fee true s-1/10000000)*((x:ℚ)*density (through (2^(l*k)))) ≤
        (clipped a x (2^(l*k))).card) ∧ ChildBounds k n l a x := by
  have h := fine_profile
  have g := aggregate_profile
  intro k n a x r hk seg l hlow hhigh
  have hk₁ : k ≤ l*k := Nat.le_mul_of_pos_left k (by omega)
  have hk₂ : l*k ≤ 4500*k := Nat.mul_le_mul_right k hhigh
  let S := through (2^(l*k))
  let A := clipped a x (2^(l*k))
  let M := (x:ℚ)*density S
  have hS : ∀ p ∈ S, p.Prime ∧ p ≤ 2^(l*k) :=
    fun p h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have hl : 40 ≤ l*k := by omega
  constructor
  · intro s hs hbound
    have he := aligned_add a x
    have hwidth : 2^(sieveCost (l*k) s) ≤ (x:ℚ) := by
      have hprod := Nat.mul_le_mul_right k hbound
      rw [add_mul] at hprod
      have h3 := Nat.mul_le_mul_right s hlow
      have hc := sieveCost_le (k := k) (L := l*k) (s := s) hk
        (Nat.mul_le_mul_right k (by omega : l ≤ 2^22)) (by omega)
      rw [show l*k*s = l*s*k by ring] at hc
      have hh := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show sieveCost (l*k) s ≤ 10000*k by omega)).trans seg.wide
      exact_mod_cast hh
    have hroot := (h _ hl s _ _ _ hs he hwidth S hS).1
    have hsub : Ioc a (a+x) ⊆ Ioc (n^2) (n^2+2*n) := fun _ h =>
      mem_Ioc.mpr ⟨seg.left.trans_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans seg.right⟩
    have hsq := square_loss_on hlow hhigh (by omega : 1000000 ≤ k) seg hsub
    dsimp only [A,M,S,clipped,sift] at hroot hsq ⊢
    linarith only [hroot,hsq]
  intro s v hs hv hv' P w hw hr
  have hd : 2^(sieveCost (l*k) s) ≤ (2:ℕ)^(v*k) := by
    have hprod := Nat.mul_le_mul_right k hv
    rw [add_mul,mul_assoc 320] at hprod
    have h3 := Nat.mul_le_mul_right s hlow
    have hc := sieveCost_le (k := k) (L := l*k) (s := s) hk
      (Nat.mul_le_mul_right k (by omega : l ≤ 2^22)) (by omega)
    rw [show l*k*s = l*s*k by ring] at hc
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hu := (g _ _ a x _ hl hs hd P w (fun p h => (hw p h).2) S hS).2
  have hbound : (∑ p ∈ P, w p*(A.filter (p ∣ ·)).card) ≤ B a x P w 1 S := by
    unfold B
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hw p hp).2
    rw [mul_one]
    have hsub : A.filter (p ∣ ·) ⊆ (sift S a (a+x)).filter (p ∣ ·) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    exact_mod_cast (card_le_card hsub).trans (quotient_card (hw p hp).1)
  refine (hbound.trans hu).trans ?_
  have he : (1+fine_fee false s)*(X x P w*density S) = (1+fine_fee false s)*M*(∑ p ∈ P, w p/p) := by
    unfold X M
    ring
  rw [he]
  exact add_le_add_right (hr.trans (residue_loss x hlow hhigh (by omega : 1000000 ≤ k)
    ((Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans seg.low))) _

end Legendre.LinearSieve
