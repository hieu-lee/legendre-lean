import Legendre.Parity.Price
import Legendre.AggregateError
import Legendre.EulerProfile
import Legendre.LogRatio

/-!
Prime outer labels and the signed distribution cost of their cofactors
on an arbitrary translated slice of the square interval.
-/
open Finset
namespace Legendre.PrimeTransfer
open Rough LinearSieve

variable {n a x L U i r : ℕ}

def labels (L U : ℕ) := (Ioc L U).filter Nat.Prime

theorem slice_scale (ht : 5000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x*2^(Nat.log 2 n/1000/10)) :
    Scale (Nat.log 2 n/1000) (Nat.log 2 n) a ((a:ℝ)+x) := by
  let t := Nat.log 2 n
  have s := square_scale ht
  have hn : n ≠ 0 := by
    intro he
    simp [he] at ht
  refine ⟨s.large,s.lo,s.hi,s.left.trans (by exact_mod_cast ha),
    le_trans (by exact_mod_cast hb) s.right, ?_⟩
  rw [add_sub_cancel_left]
  suffices hh : 2^(t-t/1000/10) ≤ x by exact_mod_cast hh
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(t/1000/10))
  rw [←pow_add,Nat.sub_add_cancel (by omega : t/1000/10 ≤ t)]
  exact (Nat.pow_log_le_self _ hn).trans hx

private theorem floor_deficit (a x d L U : ℕ) :
    (↑(X x (labels L U) (fun _ => 1)/d - B a x (labels L U) (fun _ => 1) d ∅) : ℝ) =
      trace a ((a:ℝ)+x) d L U := by
  unfold X B labels trace
  push_cast
  rw [mul_sum, Finset.sum_div,←sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  have h : a/(p*d) ≤ (a+x)/(p*d) := Nat.div_le_div_right (by omega)
  simp only [sift,notMem_empty,false_implies,implies_true,filter_true,Nat.card_Ioc,
    Nat.cast_sub h,floor_count,err,Nat.cast_mul]
  push_cast
  rw [mul_comm (d:ℝ) (p:ℝ)]
  ring

/-- An unrestricted complementary divisor level with exact prime labels
even when the prime variable crosses the root of the square interval. -/
theorem slice_joint (ht : 5000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x*2^(Nat.log 2 n/1000/10))
    (h : Plan (Nat.log 2 n/1000) (Nat.log 2 n) i r)
    (hl : L ≤ U) (hu : U ≤ 2^i) :
    (∑ e ∈ Icc 1 (2^r),
      |B a x (labels L U) (fun _ => 1) e ∅ - X x (labels L U) (fun _ => 1)/e|) ≤
        6*x/((Nat.log 2 n:ℚ)+1)^12 := by
  have hh := joint_band (slice_scale ht ha hb hx) h hl hu
  rw [←Rat.cast_le (K:=ℝ),Rat.cast_sum]
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · refine sum_congr rfl fun d _ => ?_
    rw [abs_sub_comm,Rat.cast_abs,floor_deficit]
  · push_cast
    ring


end Legendre.PrimeTransfer
