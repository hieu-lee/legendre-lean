import Legendre.FactorGrid
import Legendre.FactorPacket
import Legendre.DivisorSieve

/-!
# Signed packet debt

Debt is the signed count after removing the allowed density multiple.
At the boundary one side of the packet pair has enough room to apply
the ordinary profile, with divisor errors charged against its fibers.
-/

open Finset
namespace Legendre.LinearSieve.Factor
open Legendre.Rough Legendre.Reciprocal

def debt (neg : Bool) (z : ℚ) (a x : ℕ) (S : Finset ℕ) (m : ℕ) : ℚ :=
  let M := (x:ℚ)/m * density S
  let C := ((sift S (a/m) ((a+x)/m)).card:ℚ)
  if neg then (1-z)*M-C else C-(1+z)*M

theorem read_debt (P : Packet) (neg : Bool) (z : ℚ) (a x : ℕ) (S : Finset ℕ) :
    P.read (debt neg z a x S) =
      let M := X x P.labels P.w * density S
      let C := B a x P.labels P.w 1 S
      if neg then (1-z)*M-C else C-(1+z)*M := by
  have hm : P.read (fun m => (x:ℚ)/m * density S) = X x P.labels P.w * density S := by
    unfold X Packet.read
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun m _ => by ring
  have hc : P.read (fun m => ((sift S (a/m) ((a+x)/m)).card:ℚ)) = B a x P.labels P.w 1 S := by
    simp only [Packet.read,B,mul_one]
  unfold debt
  cases neg <;> simp only [Bool.false_eq_true,if_false,if_true,
    Packet.read_sub,Packet.read_scale,hm,hc]

private theorem shiftB (P : Packet) (p d a x : ℕ) (S : Finset ℕ) :
    B a x (P.push {p}).labels (P.push {p}).w d S = B a x P.labels P.w (p*d) S := by
  change (P.push {p}).read (fun m => ((sift S (a/(m*d)) ((a+x)/(m*d))).card:ℚ)) = _
  rw [Packet.read_push,sum_singleton]
  simp only [Packet.read,B,mul_assoc]

private theorem shiftX (P : Packet) (p x : ℕ) :
    X x (P.push {p}).labels (P.push {p}).w = X x P.labels P.w / p := by
  have hx (Q : Packet) : X x Q.labels Q.w = x * Q.read (fun m => 1/(m:ℚ)) := by
    simp only [Packet.read,X,mul_one_div]
  rw [hx,hx,Packet.read_push,sum_singleton,mul_div_assoc]
  refine congrArg ((x:ℚ)*·) ?_
  unfold Packet.read
  rw [Finset.sum_div]
  exact sum_congr rfl fun m _ => by dsimp only; rw [Nat.cast_mul]; ring

private theorem fixed {u L s a x : ℕ} (hL : 40 ≤ L) (hs : 2 ≤ s)
    (hu : 1000000+L*s/320 ≤ u) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ 2^L) (Q : Packet) (p : ℕ) (neg : Bool) :
    Q.read (fun q => debt neg (fine_fee neg s) a x S (p*q)) ≤
      ∑ d ∈ Icc 1 (2^u), |B a x Q.labels Q.w (p*d) ∅ - X x Q.labels Q.w / (p*d:ℕ)| := by
  have hp := aggregate_profile 1000000 le_rfl L s a x (2^u) hL hs
    (Nat.pow_le_pow_right (by decide) hu) (Q.push {p}).labels (Q.push {p}).w
    (Q.push {p}).nonneg S hS
  have he : Q.read (fun q => debt neg (fine_fee neg s) a x S (p*q)) =
      (Q.push {p}).read (debt neg (fine_fee neg s) a x S) := by
    rw [Packet.read_push,sum_singleton]
    exact sum_congr rfl fun q _ => by dsimp only; rw [mul_comm p q]
  rw [he,read_debt]
  simp only [shiftX,shiftB,div_div,Nat.cast_mul] at hp ⊢
  cases neg
  · simp only [Bool.false_eq_true,if_false]
    exact sub_le_iff_le_add'.mpr hp.2
  · simp only [if_true]
    exact sub_le_comm.mp hp.1

theorem finish {k n a x r U V u v L s : ℕ} (hm : 1000000000 ≤ k) (seg : Segment k n a x r)
    (h : admissible (Nat.log 2 n) (k+r) V U) (hU : U ≤ 9997*k)
    {P Q : Packet} {T W : ℚ} (hP : P.Fits U u T) (hQ : Q.Fits V v W)
    (hL : 40 ≤ L) (hs : 2 ≤ s) (hu : 1000000+L*s/320 ≤ u)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≤ 2^L) (neg : Bool) :
    P.pair Q (debt neg (fine_fee neg s) a x S) ≤
      T*W * (2 * (x / (Nat.log 2 n:ℚ)^40005)) := by
  let f := fun d : ℕ => |B a x Q.labels Q.w d ∅ - X x Q.labels Q.w / d|
  have hc := grid hm seg h hU (fun _ hp => hQ.size hp) hQ.toll (fun _ hp => hQ.weight hp)
  rw [mul_assoc]
  refine (P.read_mono (fun p _ => fixed (a:=a) (x:=x) hL hs hu hS Q p neg)).trans ?_
  exact (hP.charge le_rfl f (fun _ => abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hc hP.toll.le)

theorem free (P Q : Packet) (a x : ℕ) (S : Finset ℕ) (hS : primes S)
    {z : ℚ} (hz : 1 ≤ z) : P.pair Q (debt true z a x S) ≤ 0 := by
  have h : ∀ m, debt true z a x S m ≤ 0 := by
    intro m
    simp only [debt,if_true]
    refine sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz)
      (mul_nonneg (by positivity) (density_pos hS).le)).trans (Nat.cast_nonneg _))
  exact (P.pair_mono Q h).trans_eq (by simp [Packet.pair,Packet.read])

end Legendre.LinearSieve.Factor
