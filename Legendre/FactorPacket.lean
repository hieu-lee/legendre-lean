import Legendre.Aggregate

/-!
# Multiplicative packets and divisor fibers

A support may contain many products with several representations. We charge
only representations dividing the same integer. Thus a shell of arbitrary
cardinality multiplies the cap by at most the ambient binary length.
-/

open Finset
namespace Legendre.LinearSieve.Factor
open Legendre.Rough

structure Packet where
  labels : Finset ℕ
  w : ℕ → ℚ
  nonneg : ∀ p ∈ labels, 0 ≤ w p

namespace Packet

def read (P : Packet) (f : ℕ → ℚ) : ℚ := ∑ p ∈ P.labels, P.w p * f p

theorem read_mono (P : Packet) {f g : ℕ → ℚ}
    (h : ∀ p ∈ P.labels, f p ≤ g p) : P.read f ≤ P.read g :=
  sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h p hp) (P.nonneg p hp)

theorem read_add (P : Packet) (f g : ℕ → ℚ) :
    P.read (fun p => f p + g p) = P.read f + P.read g := by
  simp only [read,mul_add,sum_add_distrib]

theorem read_sub (P : Packet) (f g : ℕ → ℚ) :
    P.read (fun p => f p - g p) = P.read f - P.read g := by
  simp only [read,mul_sub,sum_sub_distrib]

theorem read_scale (P : Packet) (f : ℕ → ℚ) (c : ℚ) :
    P.read (fun p => c * f p) = c * P.read f := by
  unfold read
  rw [mul_sum]
  exact sum_congr rfl fun p _ => mul_left_comm _ _ _

theorem read_total (P : Packet) (R : Finset ℕ) (f : ℕ → ℕ → ℚ) :
    P.read (fun p => ∑ q ∈ R, f p q) = ∑ q ∈ R, P.read (fun p => f p q) := by
  simp only [read,mul_sum]
  rw [sum_comm]

/-- Collect all equal labels after attaching one shell. -/
def push (P : Packet) (R : Finset ℕ) : Packet where
  labels := (P.labels ×ˢ R).image (fun i => i.1*i.2)
  w := fun m => ∑ i ∈ P.labels ×ˢ R with i.1*i.2 = m, P.w i.1
  nonneg := fun _ _ => sum_nonneg fun _ h => P.nonneg _ (mem_product.mp (mem_filter.mp h).1).1

theorem read_push (P : Packet) (R : Finset ℕ) (f : ℕ → ℚ) :
    (P.push R).read f = ∑ q ∈ R, P.read (fun p => f (p*q)) := by
  let g := fun i : ℕ × ℕ => i.1*i.2
  have he := sum_fiberwise_of_maps_to
    (s:=P.labels ×ˢ R) (t:=(P.labels ×ˢ R).image g) (g:=g)
    (fun i h => mem_image.mpr ⟨i,h,rfl⟩) (fun i => P.w i.1 * f (g i))
  refine Eq.trans ?_ (he.trans ?_)
  · unfold read push
    simp only [sum_mul]
    refine sum_congr rfl fun m _ => sum_congr rfl fun i hi => ?_
    rw [show g i = m from (mem_filter.mp hi).2]
  · rw [sum_product,sum_comm]
    rfl

/-- Two independent channels act on the product of their labels. -/
def pair (P Q : Packet) (f : ℕ → ℚ) : ℚ :=
  P.read (fun p => Q.read (fun q => f (p*q)))

theorem exchange (P Q : Packet) (f : ℕ → ℚ) : P.pair Q f = Q.pair P f := by
  simp only [pair,read,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by rw [Nat.mul_comm p,mul_left_comm]

theorem pair_mono (P Q : Packet) {f g : ℕ → ℚ}
    (h : ∀ m, f m ≤ g m) : P.pair Q f ≤ P.pair Q g :=
  P.read_mono fun p _ => Q.read_mono fun q _ => h (p*q)

theorem pair_sub (P Q : Packet) (f g : ℕ → ℚ) :
    P.pair Q (fun p => f p - g p) = P.pair Q f - P.pair Q g := by
  simp only [pair,read_sub]

theorem pair_push (P Q : Packet) (R : Finset ℕ) (f : ℕ → ℚ) :
    (P.push R).pair Q f = ∑ r ∈ R, P.pair Q (fun m => f (m*r)) := by
  simp only [pair,read_push,mul_right_comm]

/-- Upper support 2^U with u bits left, and a per-integer toll T. -/
structure Fits (P : Packet) (U u : ℕ) (T : ℚ) : Prop where
  toll : 0 < T
  span : u ≤ U
  cap : ∀ p ∈ P.labels, 0 < p ∧ p * 2^u ≤ 2^U
  fiber : ∀ m : ℕ, 0 < m → m ≤ 2^U → (∑ p ∈ P.labels with p ∣ m, P.w p) ≤ T

namespace Fits

variable {P : Packet} {U u : ℕ} {T : ℚ}

theorem size (h : P.Fits U u T) {p : ℕ} (hp : p ∈ P.labels) : 0 < p ∧ p ≤ 2^U :=
  ⟨(h.cap p hp).1,(Nat.le_mul_of_pos_right _ (by positivity)).trans (h.cap p hp).2⟩

theorem weight (h : P.Fits U u T) {p : ℕ} (hp : p ∈ P.labels) : |P.w p| ≤ T := by
  rw [abs_of_nonneg (P.nonneg p hp)]
  refine le_trans ?_ (h.fiber p (h.size hp).1 (h.size hp).2)
  exact single_le_sum (f:=P.w) (fun _ hx => P.nonneg _ (mem_filter.mp hx).1)
    (mem_filter.mpr ⟨hp,dvd_refl p⟩)

theorem budget {m t : ℕ} {R : Finset ℕ} (hp : primes R)
    (hm : 0 < m) (hmt : m ≤ 2^t) : (R.filter (· ∣ m)).card ≤ t := by
  let S := R.filter (· ∣ m)
  have hlo : 2^S.card ≤ m := by
    have hdiv : (∏ p ∈ S, p) ∣ m :=
      prod_primes_dvd _ (fun p h => (hp p (mem_filter.mp h).1).prime)
        (fun _ h => (mem_filter.mp h).2)
    refine le_trans ?_ (Nat.le_of_dvd hm hdiv)
    rw [← prod_const]
    exact prod_le_prod fun p h => (hp p (mem_filter.mp h).1).two_le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans hmt)

theorem push {L t : ℕ} (h : P.Fits U u T) (hut : U ≤ t) (ht : 0 < t)
    (hL : L ≤ u) {R : Finset ℕ} (hp : primes R) (hs : ∀ q ∈ R, q ≤ 2^L) :
    (P.push R).Fits U (u-L) (t*T) := by
  refine ⟨mul_pos (by positivity) h.toll,(Nat.sub_le _ _).trans h.span,?_,?_⟩
  · intro m hm
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hm
    obtain ⟨h₁,h₂⟩ := mem_product.mp hpq
    refine ⟨Nat.mul_pos (h.cap p h₁).1 (hp q h₂).pos,?_⟩
    change p*q*2^(u-L) ≤ 2^U
    rw [mul_assoc]
    refine le_trans (Nat.mul_le_mul_left p (Nat.mul_le_mul_right _ (hs q h₂))) ?_
    rw [← pow_add,Nat.add_sub_of_le hL]
    exact (h.cap p h₁).2
  · intro m hm hmt
    let f := fun d : ℕ => if d ∣ m then (1:ℚ) else 0
    have he (Q : Packet) : Q.read f = ∑ p ∈ Q.labels with p ∣ m, Q.w p := by
      simp only [read,f,mul_ite,mul_one,mul_zero,sum_filter]
    rw [← he,read_push]
    have hb (q : ℕ) : P.read (fun p => f (p*q)) ≤ if q ∣ m then T else 0 := by
      split
      · refine (P.read_mono (g:=f) ?_).trans ((he _).le.trans (h.fiber m hm hmt))
        intro p _
        unfold f
        split
        · rename_i hq
          rw [ite_eq_left (dvd_of_mul_right_dvd hq)]
        · split <;> norm_num
      · rename_i hq
        have hn (p : ℕ) : ¬ p*q ∣ m := fun hx => hq (dvd_of_mul_left_dvd hx)
        simp [read,f,hn]
    refine (sum_le_sum (fun q _ => hb q)).trans ?_
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ h.toll.le
    exact_mod_cast budget hp hm (hmt.trans (Nat.pow_le_pow_right (by decide) hut))

theorem charge {D : ℕ} (h : P.Fits U u T) (hD : D ≤ 2^u)
    (f : ℕ → ℚ) (hf : ∀ d, 0 ≤ f d) :
    P.read (fun p => ∑ d ∈ Icc 1 D, f (p*d)) ≤ T * ∑ d ∈ Icc 1 (2^U), f d := by
  have hh (p : ℕ) (hp : p ∈ P.labels) :
      (∑ d ∈ Icc 1 D, f (p*d)) ≤ ∑ m ∈ Icc 1 (2^U) with p ∣ m, f m := by
    have hi : Set.InjOn (p * ·) ↑(Icc 1 D) :=
      fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (h.cap _ hp).1 he
    rw [← sum_image hi]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf _)
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (h.cap p hp).1 hl,
      le_trans (Nat.mul_le_mul_left p (hu.trans hD)) (h.cap p hp).2⟩,dvd_mul_right _ _⟩
  refine (P.read_mono hh).trans ?_
  simp only [read,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_le_sum fun m hm => by
    rw [←sum_filter,←sum_mul]
    exact mul_le_mul_of_nonneg_right
      (h.fiber m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2) (hf _)

end Fits
end Packet
end Legendre.LinearSieve.Factor
