import Legendre.FactorLift
import Legendre.FactorCost

/-!
# A signed linear profile with two independent product channels

The pair is exchangeable throughout the recursion. At an active step,
the channel with more unused capacity can always absorb the entire shell.
Thus the precision depends on the sum of residual capacities rather than
their maximum.
-/

open Finset
namespace Legendre.LinearSieve.Factor
open Legendre.Rough Legendre.Reciprocal

private def Claim (k n a x r L s : ℕ) : Prop :=
  ∀ {U V u v : ℕ}, admissible (Nat.log 2 n) (k+r) V U →
    U ≤ 9997*k → V ≤ 9997*k →
    ∀ {P Q : Packet} {T W : ℚ}, P.Fits U u T → Q.Fits V v W →
    Room k (u+v) L s → ∀ {S : Finset ℕ}, primes S → (∀ p ∈ S, p ≤ 2^L) →
    ∀ neg : Bool, P.pair Q (debt neg (fine_fee neg s) a x S) ≤
      T*W * cost k (Nat.log 2 n) x (u+v) s

private theorem step {k n a x r L s : ℕ} (hk : 1000000000 ≤ k)
    (seg : Segment k n a x r) (hL : 40 ≤ L) (hlt : L ≤ Nat.log 2 n)
    (hs : 2 ≤ s) (hs' : s ≤ 10240)
    (up : s < 10240 → ∀ l, 40 ≤ l → l < L → Claim k n a x r l (s+1))
    (down : 640 ≤ s → Claim k n a x r L (s-320))
    {U V u v : ℕ} (h : admissible (Nat.log 2 n) (k+r) V U)
    (hU : U ≤ 9997*k) (hV : V ≤ 9997*k)
    {P Q : Packet} {T W : ℚ} (hP : P.Fits U u T) (hQ : Q.Fits V v W)
    (hr : Room k (u+v) L s) {S : Finset ℕ} (hp : primes S) (hS : ∀ p ∈ S, p ≤ 2^L)
    (neg : Bool) (hv : v ≤ u) :
    P.pair Q (debt neg (fine_fee neg s) a x S) ≤
      T*W * cost k (Nat.log 2 n) x (u+v) s := by
  let t := Nat.log 2 n
  have ht : 20482 ≤ t := by unfold t; have := seg.deep; omega
  have hw : 0 ≤ T*W := mul_nonneg hP.toll.le hQ.toll.le
  by_cases hend : L ≤ k ∨ s = 10240
  · have hh := hr.finish hend hs'
    rw [max_eq_left hv] at hh
    exact (finish (by omega) seg h hU hP hQ hL hs hh
      (S:=S) (fun p hx => ⟨hp p hx,hS p hx⟩) neg).trans
      (mul_le_mul_of_nonneg_left (cost_base hs' (by omega : 1 ≤ t) _ _ _) hw)
  have hl : k < L := by omega
  have hs₁ : s < 10240 := by omega
  have hf (he : neg = true) (hz : 1 ≤ fine_fee neg s) :
      P.pair Q (debt neg (fine_fee neg s) a x S) ≤ T*W * cost k t x (u+v) s := by
    subst neg
    exact (free P Q a x S hp hz).trans (mul_nonneg hw (cost_nonneg _ _ _ _ _))
  by_cases hcheap : neg = true ∧ s < 640
  · exact hf hcheap.1 (by rw [hcheap.1,fine_fee_small hcheap.2])
  rcases fee_rule hs neg with ⟨he,hz⟩ | ⟨_,hrule⟩
  · exact hf he hz
  obtain ⟨hl₁,hl₂⟩ := cut_range hk hl hs
  let R := S.filter (· ≤ 2^cut L s)
  have hc := up hs₁ _ hl₁ hl₂ h hU hV hP hQ hr.trunk (S:=R)
    (fun p h => hp p (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2) neg
  have child : ∃ E : ℚ, 0 ≤ E ∧
      (∀ A : Finset ℕ, A ⊆ S →
        (P.push (S \ A)).pair Q (debt (!neg) (fine_fee (!neg) (s-320)) a x A) ≤ E) ∧
      ((L:ℚ)+1)*E + T*W * cost k t x (u+v) (s+1) ≤ T*W * cost k t x (u+v) s := by
    by_cases hdeep : 640 ≤ s
    · have hfit : L ≤ u := by simpa only [max_eq_left hv] using hr.fits hdeep
      let C := cost k t x (u+v-L) (s-320)
      refine ⟨t*(T*W*C),mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hw (cost_nonneg _ _ _ _ _)),?_,?_⟩
      · intro A hA
        have hcap : U ≤ t := by unfold t; have := seg.deep; omega
        have hp' : primes (S \ A) := fun p hx => hp p (mem_sdiff.mp hx).1
        have hh := hP.push hcap (by omega) hfit hp' (fun p hx => hS p (mem_sdiff.mp hx).1)
        have hrr : Room k (u-L+v) L (s-320) := by
          rw [show u-L+v = u+v-L by omega]
          exact hr.next (by omega)
        have hb := down hdeep h hU hV hh hQ hrr (S:=A)
          (fun p hx => hp p (hA hx)) (fun p hx => hS p (hA hx)) (!neg)
        rw [show u-L+v = u+v-L by omega,mul_assoc (t:ℚ),mul_assoc (t:ℚ)] at hb
        exact hb
      · have hb := mul_le_mul_of_nonneg_left
          (cost_step (by omega : 0 < k) ht hl hlt (by omega : L ≤ u+v) hs₁ x) hw
        rw [mul_add] at hb
        refine le_trans (le_of_eq ?_) hb
        refine congrArg (· + T*W * cost k t x (u+v) (s+1)) ?_
        change ((L:ℚ)+1)*(t*(T*W*C)) = T*W*(((L:ℚ)+1)*(t*C))
        ring
    · have hfree : neg = false := by
        cases neg
        · rfl
        · exact False.elim (hcheap ⟨rfl,by omega⟩)
      refine ⟨0,le_rfl,?_,?_⟩
      · intro A hA
        rw [hfree,Bool.not_false]
        exact free _ _ _ _ _ (fun p h => hp p (hA h)) (fine_fee_small (by omega)).ge
      · rw [mul_zero,zero_add]
        exact mul_le_mul_of_nonneg_left (cost_mono _ _ _ _ _) hw
  obtain ⟨E,hE,hchild,hbill⟩ := child
  have hh := shell hk hl hs hp hS P Q a x neg hE hrule hchild
  exact (sub_le_iff_le_add.mp hh).trans ((add_le_add_right hc _).trans hbill)

private theorem full {k n a x r L s : ℕ} (hk : 1000000000 ≤ k)
    (seg : Segment k n a x r) (hL : 40 ≤ L) (hlt : L ≤ Nat.log 2 n)
    (hs : 2 ≤ s) (hs' : s ≤ 10240) : Claim k n a x r L s := by
  induction L using Nat.strong_induction_on generalizing s with
  | h L low =>
    induction s using Nat.strong_induction_on with
    | h s high =>
      have up (hh : s < 10240) (l : ℕ) (hl : 40 ≤ l) (hu : l < L) :
          Claim k n a x r l (s+1) := low l hu hl (by omega) (by omega) (by omega)
      have down (hh : 640 ≤ s) : Claim k n a x r L (s-320) :=
        high (s-320) (by omega) (by omega) (by omega)
      intro U V u v h hU hV P Q T W hP hQ hr S hp hS neg
      rcases le_total v u with hv|hu
      · exact step hk seg hL hlt hs hs' up down h hU hV hP hQ hr hp hS neg hv
      · rw [Packet.exchange,mul_comm T W,add_comm u v]
        rw [add_comm u v] at hr
        exact step hk seg hL hlt hs hs' up down (Or.symm h) hV hU hQ hP hr hp hS neg hu

/-- Two-sided signed profile with one shared cost, for any split of the log budget. -/
theorem profile {k n a x r L s : ℕ} (hk : 1000000000 ≤ k)
    (seg : Segment k n a x r) (hL : 40 ≤ L) (hlt : L ≤ Nat.log 2 n)
    (hs : 2 ≤ s) (hs' : s ≤ 10240)
    {U V u v : ℕ} (h : admissible (Nat.log 2 n) (k+r) V U)
    (hU : U ≤ 9997*k) (hV : V ≤ 9997*k) (hb : u+v ≤ 12497*k)
    {P Q : Packet} {T W : ℚ} (hP : P.Fits U u T) (hQ : Q.Fits V v W)
    (hw : T*W ≤ (Nat.log 2 n:ℚ)^2)
    (hr : Room k (u+v) L s) {S : Finset ℕ} (hp : primes S) (hS : ∀ p ∈ S, p ≤ 2^L)
    (neg : Bool) :
    P.pair Q (debt neg (fine_fee neg s) a x S) ≤ x / (Nat.log 2 n:ℚ)^5 := by
  have ht : 20482 ≤ Nat.log 2 n := by have := seg.deep; omega
  exact (full hk seg hL hlt hs hs' h hU hV hP hQ hr hp hS neg).trans
    (cost_last (by omega) ht hb hw _ _)

end Legendre.LinearSieve.Factor
