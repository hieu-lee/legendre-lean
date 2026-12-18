import Legendre.FactorDebt
import Legendre.FactorLevel
import Legendre.FactorPath

/-!
# Transfer one signed profile step

Retaining the child price inside the parent potential makes the shell
identity exact. In particular there is no replacement of the reciprocal
sum on a shell by its endpoint bound in the recursive estimate.
-/

open Finset
namespace Legendre.LinearSieve.Factor
open Legendre.Rough

private theorem insert_debt (neg : Bool) (z : ℚ) (a x m : ℕ) {S : Finset ℕ}
    (hs : primes S) {p : ℕ} (hp : p.Prime) (hf : p ∉ S) :
    debt neg (-z) a x (insert p S) m - debt neg (-z) a x S m =
      debt (!neg) z a x S (m*p) := by
  have hc : ((sift (insert p S) (a/m) ((a+x)/m)).card:ℚ) +
      (sift S (a/(m*p)) ((a+x)/(m*p))).card = (sift S (a/m) ((a+x)/m)).card := by
    rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
    exact_mod_cast sift_insert hs hp hf _ _
  cases neg <;> simp only [debt,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ite_true,ite_false,density_insert hf,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev] <;> linarith only [hc]

private theorem balance {u v w d M N : ℚ} (hd : 50 < d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 0 ≤ M)
    (hscale : (d-50)*N ≤ d*M)
    (hrule : d*u+50*v ≤ (d-50)*w) : (u+v)*N ≤ (w+v)*M := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
  linarith only [mul_le_mul_of_nonneg_left hscale (add_nonneg hu hv),
    mul_le_mul_of_nonneg_right hrule hm]

private theorem increment (a x : ℕ) (neg : Bool) {s : ℕ} (hs : 2 ≤ s)
    {S T : Finset ℕ} (hp : primes S)
    (hc : (allowance s - 50) * density T ≤ allowance s * density S)
    (hrule : allowance s * fine_fee neg (s+1) + 50 * fine_fee (!neg) (s-320) ≤
        (allowance s - 50) * fine_fee neg s) (m : ℕ) :
    debt neg (fine_fee neg s) a x S m - debt neg (fine_fee neg (s+1)) a x T m ≤
      debt neg (-fine_fee (!neg) (s-320)) a x S m -
      debt neg (-fine_fee (!neg) (s-320)) a x T m := by
  have he := balance (allowance_gt hs) (fine_fee_nonneg neg (s+1))
    (fine_fee_nonneg (!neg) (s-320)) (density_pos hp).le hc hrule
  have hh := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (x:ℚ)/m)
  unfold debt
  split_ifs <;> linarith only [hh]

theorem shell {k L s : ℕ} (hk : 1000000000 ≤ k) (hL : k < L) (hs : 2 ≤ s)
    {S : Finset ℕ} (hp : primes S) (hS : ∀ p ∈ S, p ≤ 2^L)
    (P Q : Packet) (a x : ℕ) (neg : Bool) {E : ℚ} (hE : 0 ≤ E)
    (hrule : allowance s * fine_fee neg (s+1) + 50 * fine_fee (!neg) (s-320) ≤
        (allowance s - 50) * fine_fee neg s)
    (hchild : ∀ U : Finset ℕ, U ⊆ S →
      (P.push (S \ U)).pair Q (debt (!neg) (fine_fee (!neg) (s-320)) a x U) ≤ E) :
    let T := S.filter (· ≤ 2^cut L s)
    P.pair Q (debt neg (fine_fee neg s) a x S) -
      P.pair Q (debt neg (fine_fee neg (s+1)) a x T) ≤ ((L:ℚ)+1)*E := by
  intro T
  let z := fine_fee (!neg) (s-320)
  let F := fun R => P.pair Q (debt neg (-z) a x R)
  have hc := mask_ratio hk hL hs hp hS
  have hi := P.pair_mono Q (increment a x neg hs hp hc hrule)
  rw [Packet.pair_sub,Packet.pair_sub] at hi
  refine hi.trans (path F hE (filter_subset _ _) (fun q h => ⟨(hp q h).pos,hS q h⟩) ?_)
  intro U _ hu
  refine le_trans (le_of_eq ?_) (hchild U hu)
  rw [Packet.pair_push]
  refine sum_congr rfl fun p h => ?_
  have hU : primes U := fun p h => hp p (hu h)
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  unfold F z
  rw [←Packet.pair_sub]
  exact congrArg (P.pair Q) (funext fun m => insert_debt neg _ _ _ m hU (hp p h₁) h₂)

end Legendre.LinearSieve.Factor
