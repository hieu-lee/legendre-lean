import Legendre.DivisorSieve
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

private theorem scale {l : ℕ} (hl : 64 ≤ l) : 30000000*4000*l ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

private theorem relative (n : ℕ) {l d : ℕ} (hl : 1000000000 ≤ l) (hd : 30000000*l ≤ d) :
    4*(n:ℚ)/d ≤ (2*n*density (through (2^l)))/10000000 := by
  have hp : (0:ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  have he := Mertens.euler_lower (k := l) (by omega)
  have hden : 0 ≤ density (through (2^l)) :=
    (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have hd' : 30000000*(l:ℚ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ hp (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℚ) n),
    mul_le_mul_of_nonneg_left hd' (mul_nonneg (Nat.cast_nonneg (α := ℚ) n) hden),
    Nat.cast_nonneg (α := ℚ) n]

private theorem square_loss {k n l : ℕ} (hlow : 1000 ≤ l) (hhigh : l ≤ 4000)
    (hk : 1000000 ≤ k) (hn : 2^(10000*k) ≤ n) :
    let S := through (2^(l*k))
    let A := sift S (n^2) (n^2+2*n)
    (A.card:ℚ) ≤ (A.filter Squarefree).card + 2*n*density S/10000000 := by
  intro S A
  let z := 2^(l*k)
  have hk₁ : k ≤ l*k := Nat.le_mul_of_pos_left k (by omega)
  have hk₂ : l*k ≤ 4000*k := Nat.mul_le_mul_right k hhigh
  have hl : 1000000000 ≤ l*k := le_trans
    (Nat.mul_le_mul (by decide : 1000 ≤ 1000) hk) (Nat.mul_le_mul_right k hlow)
  have hcube : (2^k)^3 ≤ n := by
    rw [← Nat.pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hn
  have hs : hits n z n ⊆ hits n (2^k) n := by
    rintro ⟨d,r⟩ h
    obtain ⟨h₁,h₂⟩ := mem_hits.mp h
    exact mem_hits.mpr ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) hk₁).trans_lt h₁,h₂⟩
  have hsize : 2^k*(hits n z n).card ≤ 4*n := by
    refine (Nat.mul_le_mul_left _ (card_le_card hs)).trans ?_
    have := joint_bound n (2^k) (by positivity)
    omega
  have hh : ((hits n z n).card:ℚ) ≤ 4*(n:ℚ)/(↑(2^k:ℕ)) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hsize
  have h : A.card ≤ (A.filter Squarefree).card + (hits n z n).card :=
    (card_le_card (lost_covered n z)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  refine le_trans ?_ (add_le_add_right
    (hh.trans (relative n hl (by have := scale (show 64 ≤ k by omega); omega))) ((A.filter Squarefree).card:ℚ))
  exact_mod_cast h

private theorem residue_loss {k n l : ℕ} (hlow : 1000 ≤ l) (hhigh : l ≤ 4000)
    (hk : 1000000 ≤ k) (hn : 2^(10000*k) ≤ n) :
    (n:ℚ)/(Nat.log 2 n:ℚ)^5 ≤ (2*n*density (through (2^(l*k))))/10000000 := by
  let t := Nat.log 2 n
  have ht : 10000*k ≤ t := Nat.le_log_of_pow_le (by decide) hn
  have hk₁ : k ≤ l*k := Nat.le_mul_of_pos_left k (by omega)
  have hk₂ : l*k ≤ 4000*k := Nat.mul_le_mul_right k hhigh
  have hm : 30000000*(l*k) ≤ t^5 := by
    have h₁ : 30000000*(l*k) ≤ t*t := by
      have hh := Nat.mul_le_mul_right t (show 12000000 ≤ t by omega)
      omega
    rw [← pow_two] at h₁
    exact h₁.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hscale : 1000000000 ≤ l*k := le_trans
    (Nat.mul_le_mul (by decide : 1000 ≤ 1000) hk) (Nat.mul_le_mul_right k hlow)
  have hr := relative n hscale hm
  rw [Nat.cast_pow] at hr
  exact le_trans (div_le_div_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α := ℚ) n] : (n:ℚ) ≤ 4*n) (by positivity)) hr

/-- The uniform aggregate upper bound at one fixed cutoff. -/
def ChildBounds (k n l : ℕ) : Prop :=
  let A := clean n (2^(l*k))
  let M := (2:ℚ)*n*density (through (2^(l*k)))
    ∀ s v : ℕ, 2 ≤ s → l*s + 80 ≤ 80*v →
    ∀ (P : Finset ℕ) (w : ℕ → ℚ), (∀ p ∈ P, 0 < p ∧ 0 ≤ w p) →
    (∑ d ∈ Icc 1 (2^(v*k)), |B n P w d ∅ - X n P w/d|) ≤ n / ((Nat.log 2 n:ℚ)^5) →
    (∑ p ∈ P, w p*(A.filter (p ∣ ·)).card) ≤
      (1+fee false s)*M*(∑ p ∈ P, w p/p) + M/10000000

/-- Signed baseline and cofactor estimates simultaneous across all
cutoffs between the starting and final masks. -/
theorem calibrated : ∀ k n : ℕ, 1000000 ≤ k → 2^(10000*k) ≤ n →
    ∀ l : ℕ, 1000 ≤ l → l ≤ 4000 →
    (∀ s : ℕ, 2 ≤ s → l*s+80 ≤ 800000 →
      (1-fee true s-1/10000000)*((2:ℚ)*n*density (through (2^(l*k)))) ≤
        (clean n (2^(l*k))).card) ∧ ChildBounds k n l := by
  let H : ℕ := 1000000
  have h := profile H le_rfl
  have g := aggregate_profile H le_rfl
  intro k n hk hn l hlow hhigh
  have hk₁ : k ≤ l*k := Nat.le_mul_of_pos_left k (by omega)
  have hk₂ : l*k ≤ 4000*k := Nat.mul_le_mul_right k hhigh
  let S := through (2^(l*k))
  let A := clean n (2^(l*k))
  let M := (2:ℚ)*n*density S
  have hS : ∀ p ∈ S, p.Prime ∧ p ≤ 2^(l*k) :=
    fun p h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have hl : 40 ≤ l*k := by omega
  constructor
  · intro s hs hbound
    have he := aligned_square n
    have hwidth : 2^(H + l*k*s/80) ≤ 2*(n:ℚ) := by
      have hprod := Nat.mul_le_mul_right k hbound
      rw [add_mul] at hprod
      rw [show l*k*s = l*s*k by ring]
      have hh := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show H+l*s*k/80 ≤ 10000*k by omega)).trans hn
      exact_mod_cast (show 2^(H + l*s*k/80) ≤ 2*n by omega)
    have hroot := (h _ hl s _ _ _ hs he hwidth S hS).1
    have hsq := square_loss hlow hhigh (by omega : 1000000 ≤ k) hn
    dsimp only [A,M,S,clean] at hroot hsq ⊢
    linarith only [hroot,hsq]
  intro s v hs hv P w hw hr
  have hd : 2^(H+l*k*s/80) ≤ (2:ℕ)^(v*k) := by
    have hprod := Nat.mul_le_mul_right k hv
    rw [add_mul,mul_assoc 80] at hprod
    rw [show l*k*s = l*s*k by ring]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hu := (g _ _ n _ hl hs hd P w (fun p h => (hw p h).2) S hS).2
  have hbound : (∑ p ∈ P, w p*(A.filter (p ∣ ·)).card) ≤ B n P w 1 S := by
    unfold B
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hw p hp).2
    rw [mul_one]
    have hsub : A.filter (p ∣ ·) ⊆ (sift S (n^2) (n^2+2*n)).filter (p ∣ ·) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    exact_mod_cast (card_le_card hsub).trans (quotient_card (hw p hp).1)
  refine (hbound.trans hu).trans ?_
  have he : (1+fee false s)*(X n P w*density S) = (1+fee false s)*M*(∑ p ∈ P, w p/p) := by
    unfold X M
    ring
  rw [he]
  exact add_le_add_right (hr.trans (residue_loss hlow hhigh (by omega : 1000000 ≤ k) hn)) _

end Legendre.LinearSieve
