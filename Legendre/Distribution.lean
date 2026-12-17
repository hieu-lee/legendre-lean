import Legendre.APDiscrepancy

/-!
# A level of distribution for families of quotient intervals

The absolute values are taken *after* collecting all labels at each
divisor, but *before* summing over divisors. No primality or distribution
hypothesis on the outer labels is required.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Reciprocal

/-- Summable cofactor-divisor errors in a subinterval of a square window.
The level D=2^v may exceed the length x/p of a single cofactor interval. -/
theorem divisor_remainder {u v n k r a x : ℕ} (hm : 800 ≤ k) (seg : Segment k n a x r)
    (h : admissible (Nat.log 2 n) (k+r) u v)
    {P : Finset ℕ} (hp : ∀ p ∈ P, 1 < p ∧ p ≤ 2^u)
    {w : ℕ → ℚ} (hw : ∀ p ∈ P, |w p| ≤ 1) :
    (∑ d ∈ Icc 1 (2^v), |B a x P w d ∅ - X x P w/d|) ≤ x / ((Nat.log 2 n:ℚ)^5) := by
  have hs : 2*0+2 ≤ Nat.log 2 n := by have := seg.deep; omega
  have hi : ((Icc 1 (2^v)).filter fun d => Nat.Coprime d 1) = Icc 1 (2^v) :=
    filter_eq_self.mpr (fun d _ => Nat.coprime_one_right d)
  simpa only [hi] using
    ap_divisor_remainder (u:=u) (v:=v) (q:=1) (s:=0) (b:=a) (c:=a) hm seg.pos seg.left
      (by simpa using seg.right) seg.width (by decide) (by decide) hs le_rfl (by omega)
      (by simp) (by intros; simp) seg.top (by simpa using h)
      (fun p h => ⟨(hp p h).1,(hp p h).2,Nat.coprime_one_right _⟩) hw

end Legendre.LinearSieve
