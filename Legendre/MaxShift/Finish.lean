import Legendre.MaxShift.Aggregate
import Legendre.FactorLift
import Legendre.FactorCost

open Finset
namespace Legendre.LinearSieve.Factor.Max126
open Legendre.Rough Legendre.Reciprocal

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
    (hu : sieveCost L s ≤ u) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ 2^L) (Q : Packet) (p : ℕ) (neg : Bool) :
    Q.read (fun q => debt neg (fine_fee neg s) a x S (p*q)) ≤
      ∑ d ∈ Icc 1 (2^u), |B a x Q.labels Q.w (p*d) ∅ - X x Q.labels Q.w / (p*d:ℕ)| := by
  have hp := aggregate_profile L s a x (2^u) hL hs
    (Nat.pow_le_pow_right (by decide) hu) (Q.push {p}).labels (Q.push {p}).w
    (Q.push {p}).nonneg S hS
  have he : Q.read (fun q => debt neg (fine_fee neg s) a x S (p*q)) =
      (Q.push {p}).read (debt neg (fine_fee neg s) a x S) := by
    rw [Packet.read_push,sum_singleton]
    exact sum_congr rfl fun q _ => by dsimp only; rw [mul_comm p q]
  rw [he,read_debt]
  simp only [shiftX,shiftB,div_div,Nat.cast_mul] at hp ⊢
  cases neg
  · simp only [Bool.false_eq_true,ite_false]
    exact sub_le_iff_le_add'.mpr hp.2
  · simp only [ite_true]
    exact sub_le_comm.mp hp.1

theorem finish {k n a x r U V u v L s : ℕ} (hm : 1000000000 ≤ k) (seg : Segment k n a x r)
    (width : n ≤ x*2^k) (h : Legendre.SquareShift.Cap k V U)
    {P Q : Packet} {T W : ℚ} (hP : P.Fits U u T) (hQ : Q.Fits V v W)
    (hL : 40 ≤ L) (hs : 2 ≤ s) (hu : sieveCost L s ≤ u)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≤ 2^L) (neg : Bool) :
    P.pair Q (debt neg (fine_fee neg s) a x S) ≤
      T*W * (2 * (x / (Nat.log 2 n:ℚ)^40005)) := by
  let f := fun d : ℕ => |B a x Q.labels Q.w d ∅ - X x Q.labels Q.w / d|
  have hc₀ := Legendre.SquareShift.mixed_grid hm seg width h (fun _ hp => mem_Icc.mpr (hQ.size hp)) (Subset.refl (Icc 1 (2^U))) hQ.toll (fun _ hp => hQ.weight hp)
  have he : 0 ≤ (x:ℚ)/(Nat.log 2 n:ℚ)^40005 := by positivity
  have hc := hc₀.trans (mul_le_mul_of_nonneg_left (show (x:ℚ)/(Nat.log 2 n:ℚ)^40005 ≤ 2*(x/(Nat.log 2 n:ℚ)^40005) by linarith only [he]) hQ.toll.le)
  rw [mul_assoc]
  refine (P.read_mono (fun p _ => fixed (a:=a) (x:=x) hL hs hu hS Q p neg)).trans ?_
  exact (hP.charge le_rfl f (fun _ => abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hc hP.toll.le)


theorem cost_last {k t b : ℕ} (hk : 0 < k) (ht : 20482 ≤ t)
    (hb : b ≤ 13330*k) {A : ℚ} (ha' : A ≤ (t:ℚ)^2) (x s : ℕ) :
    A * cost k t x b s ≤ x / (t:ℚ)^5 := by
  have ht' : (20482:ℚ) ≤ t := by exact_mod_cast ht
  have ht₁ : (1:ℚ) ≤ t := by linarith only [ht']
  have ht₀ : (0:ℚ) < t := by linarith only [ht']
  have hpow : b/(k) < 13331 := by
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega)
  have h₁ : ((10241-s:ℕ):ℚ)*2 ≤ (t:ℚ) := by
    exact_mod_cast (show (10241-s)*2 ≤ t by omega)
  have h₂ : A * (((10241-s:ℕ):ℚ)*2) * (t:ℚ)^(3*(b/k)) ≤ (t:ℚ)^40000 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul ha' h₁ (by positivity) (by positivity)) (by positivity)) ?_
    rw [←pow_succ,←pow_add]
    exact pow_le_pow_right₀ ht₁ (by omega)
  change A * (((10241-s:ℕ):ℚ)*(t:ℚ)^(3*(b/k))*(2*(x/(t:ℚ)^40005))) ≤ _
  let c := ((10241-s:ℕ):ℚ)
  calc
    _ = A * (c*2) * (t:ℚ)^(3*(b/k)) * (x / (t:ℚ)^40005) := by
      unfold c
      generalize (x / (t:ℚ)^40005) = y
      ring
    _ ≤ (t:ℚ)^40000 * (x / (t:ℚ)^40005) := mul_le_mul_of_nonneg_right h₂ (div_nonneg (Nat.cast_nonneg x) (pow_nonneg (Nat.cast_nonneg _) _))
    _ = x / (t:ℚ)^5 := by
      rw [show 40005 = 5+40000 by rfl,pow_add,←div_div,mul_div_cancel₀ _ (by positivity)]


theorem start_room {k l s e : ℕ} (hk : 1000000000 ≤ k) (hl : l ≤ 10000) (hs : s ≤ 5120)
    (he : e ≤ 9997) (h : l*s+320*e ≤ 320*12600) :
    Room k ((9997*k-e*k)+2620*k) (l*k) s := by
  have hh := Nat.mul_le_mul_right k h
  have hu := Nat.mul_le_mul_right k he
  have hr := room_log hk hl
  rw [add_mul,mul_assoc 320 e] at hh
  change 16*k+1000000+32*Nat.log 2 (l*k)+(l*k)*(if s≤5120 then s else if s≤7680 then 2*s-5120 else 4*s-20480)/320 ≤ _
  rw [ite_eq_left hs,mul_right_comm l k s]
  omega


end Legendre.LinearSieve.Factor.Max126
