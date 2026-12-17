import Legendre.PrimeWindows.FaceGrid

/-! Disjoint exponent cells on the exact squarefree divisor simplex. -/
namespace Legendre.Atlas.R126
open Finset LinearSieve Rough WeightedLabels PrimeTransfer.Graded

def side (k : ℕ) := shell (1801*k) (11000*k)
def grade (k w : ℕ) (F : Finset ℕ) := ∑ p ∈ F, idx k w p
def cell (k w r j : ℕ) := ((side k).powersetCard r).filter (grade k w · =j)
def base (w r j : ℕ) := r*1801+j*w
def ceilGrade (w r j : ℕ) := r*1801+(j+r)*w

theorem side_prime {k p : ℕ} (hp : p∈side k) : p.Prime ∧ 2^(1801*k)<p :=
  ⟨(mem_filter.mp hp).2,(mem_Ioc.mp (mem_filter.mp hp).1).1⟩

theorem side_bin {k w p : ℕ} (hk : 0<k) (hw : 0<w) (hp : p∈side k) :
    p∈bin k w (idx k w p) :=
  (mem_bin hk hw).mpr ⟨(side_prime hp).1,(side_prime hp).2,rfl⟩

theorem base_sum {F : Finset ℕ} (k w : ℕ) :
    (∑ p ∈ F, (1801+idx k w p*w)) = base w F.card (grade k w F) := by
  simp only [base,grade,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,←sum_mul]

theorem ceil_sum {F : Finset ℕ} (k w : ℕ) :
    (∑ p ∈ F, (1801+(idx k w p+1)*w)) = ceilGrade w F.card (grade k w F) := by
  simp only [ceilGrade,grade,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,←sum_mul,Nat.mul_one]

theorem cell_profile {k w r j : ℕ} {F : Finset ℕ} (hk : 0<k) (hw : 0<w) (hf : F∈cell k w r j) :
    (∀ p∈F, p.Prime ∧ 2^(1801*k)<p) ∧ Cells.product F ≤ 2^(ceilGrade w r j*k) ∧
    (base w r j:ℚ) ≤ height (wt k) F ∧ height (wt k) F ≤ (ceilGrade w r j:ℚ) := by
  obtain ⟨Fs,gj⟩ := mem_filter.mp hf
  obtain ⟨sub,cr⟩ := mem_powersetCard.mp Fs
  have B := @base_sum F k w
  have C := @ceil_sum F k w
  rw [cr,gj] at B C
  have lim (p : ℕ) (hp : p∈F) := side_bin hk hw (sub hp)
  have wl := sum_le_sum (s:=F) fun p hp => (bin_wt hk (lim p hp)).1
  have wh := sum_le_sum (s:=F) fun p hp => (bin_wt hk (lim p hp)).2
  rw [← Nat.cast_sum,B] at wl
  rw [← Nat.cast_sum,C] at wh
  refine ⟨fun p hp => side_prime (sub hp),?_,wl,wh⟩
  change (∏ p ∈ F, p) ≤ _
  refine le_trans (Finset.prod_le_prod' (fun p hp => (mem_Ioc.mp (mem_filter.mp (lim p hp)).1).2)) ?_
  rw [prod_pow_eq_pow_sum,←sum_mul,C]

theorem two_orders (J : Finset ℕ) (f : Finset ℕ → ℚ) :
    2*(∑ F ∈ J.powersetCard 2, f F) =
      ∑ p ∈ J, ∑ q ∈ J.erase p, f {q,p} := by
  have H := (shadow_sum J 1 f).symm
  simpa only [powersetCard_one,Finset.sum_map,Function.Embedding.coeFn_mk,
    sdiff_singleton_eq_erase,Nat.cast_one,one_add_one_eq_two] using H

theorem three_orders (J : Finset ℕ) (f : Finset ℕ → ℚ) :
    6*(∑ F ∈ J.powersetCard 3, f F) =
      ∑ p ∈ J, ∑ q ∈ J.erase p, ∑ s ∈ (J.erase p).erase q, f {s,q,p} := by
  have H := (shadow_sum J 2 f).symm
  have K := two_orders J (fun F => ∑ s ∈ J \ F, f (insert s F))
  simp only [sdiff_insert,sdiff_singleton_eq_erase] at K
  norm_num only [Nat.cast_ofNat,Nat.reduceAdd] at H
  linarith only [H,K]

end Legendre.Atlas.R126
