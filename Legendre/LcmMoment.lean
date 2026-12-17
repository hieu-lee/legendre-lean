import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fourfold reciprocal lcm estimate

At each step partition the varying modulus by its gcd with the current
lcm. The quotient then sums against one divisor moment, increasing the
moment on the fixed argument by one. This costs 1+2+4+8 harmonic factors.
-/

open Finset
namespace Legendre.Spectral

private def price (k m : ℕ) : ℚ := (m.divisors.card : ℚ)^k / m

private def moment (D k : ℕ) : ℚ := ∑ m ∈ Ioc 0 D, price k m

private lemma price_nonneg (k m : ℕ) : 0 ≤ price k m := by
  exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)

private lemma moment_nonneg (D k : ℕ) : 0 ≤ moment D k :=
  sum_nonneg fun _ _ => price_nonneg _ _

private lemma price_step (k m : ℕ) :
    price (k+1) m = m.divisors.card * price k m := by
  rw [price,price,pow_succ',mul_div_assoc]

private lemma price_product (k : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    price k (a*b) ≤ price k a * price k b := by
  have hh : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun z => z.1 * z.2) := by
    intro m hm
    obtain ⟨i,j,hi,hj,he⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hm).1
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hi,ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨hj,hb.ne'⟩⟩,he⟩
  have hc := (card_le_card hh).trans card_image_le
  rw [card_product] at hc
  unfold price
  rw [Nat.cast_mul,div_mul_div_comm,← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast hc) _) (by positivity)

private lemma quotients (D k d : ℕ) :
    (∑ a ∈ Ioc 0 D with d ∣ a, price k (a/d)) ≤ moment D k := by
  let S := (Ioc 0 D).filter (d ∣ ·)
  have he (a : ℕ) (ha : a ∈ S) : d*(a/d) = a := Nat.mul_div_cancel' (mem_filter.mp ha).2
  have hi : Set.InjOn (fun a => a/d) (↑S) := by
    intro a ha b hb hab
    exact (he a ha).symm.trans ((congrArg (d * ·) hab).trans (he b hb))
  have hs : S.image (fun a => a/d) ⊆ Ioc 0 D := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    obtain ⟨ha,hda⟩ := mem_filter.mp ha
    obtain ⟨ha₀,ha₁⟩ := mem_Ioc.mp ha
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha₀ hda)
      (Nat.pos_of_dvd_of_pos hda ha₀),(Nat.div_le_self _ _).trans ha₁⟩
  unfold moment
  have hh := sum_le_sum_of_subset_of_nonneg (f := price k) hs
    (fun _ _ _ => price_nonneg _ _)
  rw [sum_image hi] at hh
  exact hh

private lemma moment_step (D k : ℕ) :
    moment D (k+1) ≤ (moment D k)^2 := by
  have hdiv (a : ℕ) (ha : a ∈ Ioc 0 D) : {d ∈ Ioc 0 D | d ∣ a} = a.divisors := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    ext d
    rw [mem_filter,mem_Ioc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hl.ne'⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hl,(Nat.le_of_dvd hl h.1).trans hu⟩,h.1⟩⟩
  calc
    _ = ∑ a ∈ Ioc 0 D, ∑ d ∈ Ioc 0 D, if d ∣ a then price k a else 0 := by
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_filter,hdiv a ha,sum_const,nsmul_eq_mul,price_step]
    _ ≤ ∑ d ∈ Ioc 0 D, price k d * moment D k := by
      rw [sum_comm]
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (quotients D k d) (price_nonneg _ _))
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      obtain ⟨ha,hda⟩ := mem_filter.mp ha
      have hh := Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp ha).1 hda) (mem_Ioc.mp hd).1
      simpa only [Nat.mul_div_cancel' hda] using price_product k (mem_Ioc.mp hd).1 hh
    _ = _ := by rw [← sum_mul,sq]; rfl

private lemma lcm_step (D k : ℕ) {b : ℕ} (hb : 0 < b) :
    (∑ a ∈ Ioc 0 D, price k (b.lcm a)) ≤ price (k+1) b * moment D k := by
  calc
    _ ≤ ∑ a ∈ Ioc 0 D, ∑ d ∈ b.divisors,
        if d ∣ a then price k b * price k (a/d) else 0 := by
      refine sum_le_sum fun a ha => ?_
      have hg := Nat.gcd_dvd_right b a
      have hgd := Nat.gcd_dvd_left b a
      have hga := Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp ha).1 hg)
        (Nat.gcd_pos_of_pos_left a hb)
      have hm := Nat.mem_divisors.mpr ⟨hgd,hb.ne'⟩
      have hh : 0 ≤ price k b := price_nonneg _ _
      refine le_trans ?_ (single_le_sum (f := fun d =>
        if d ∣ a then price k b * price k (a/d) else 0)
        (fun d _ => by dsimp; split <;> [exact mul_nonneg hh (price_nonneg _ _);exact le_rfl]) hm)
      dsimp
      rw [if_pos hg,Nat.lcm_eq_mul_div,Nat.mul_div_assoc b hg]
      exact price_product _ hb hga
    _ ≤ ∑ _d ∈ b.divisors, price k b * moment D k := by
      rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      rw [← sum_filter, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (quotients D k d) (price_nonneg _ _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,price_step,mul_assoc]

private lemma moment_zero (u : ℕ) : moment (2^u) 0 ≤ (u:ℚ)+1 := by
  induction u with
  | zero => norm_num [moment, price,show Ioc (0:ℕ) 1 = {1} by decide]
  | succ u ih =>
    let d := (2:ℕ)^u
    have hd : 0 < d := by unfold d; positivity
    have h : (∑ a ∈ Ioc d (d*2), price 0 a) ≤ 1 := by
      calc
        _ ≤ ∑ _ ∈ Ioc d (d*2), 1 / (d:ℚ) := by
          refine sum_le_sum fun a ha => ?_
          unfold price
          rw [pow_zero]
          have hda : (d:ℚ) ≤ a := by exact_mod_cast (mem_Ioc.mp ha).1.le
          have hdq : 0 < (d:ℚ) := by exact_mod_cast hd
          rw [div_le_div_iff₀ (hdq.trans_le hda) hdq,one_mul,one_mul]
          exact hda
        _ = _ := by
          rw [sum_const,Nat.card_Ioc,show d*2-d=d by omega,nsmul_eq_mul]
          field_simp
    unfold moment at *
    rw [pow_succ,← sum_Ioc_consecutive _ (Nat.zero_le d) (by omega : d ≤ d*2),Nat.cast_succ]
    exact add_le_add ih h

private lemma moment_bound (k u : ℕ) : moment (2^u) k ≤ ((u:ℚ)+1)^(2^k) := by
  induction k with
  | zero => simpa using moment_zero u
  | succ k ih =>
    rw [pow_succ (2:ℕ) k,pow_mul]
    exact (moment_step _ _).trans (pow_le_pow_left₀ (moment_nonneg _ _) ih _)

/-- The twofold reciprocal-lcm sum costs three harmonic factors. -/
theorem lcm_two (u : ℕ) :
    (∑ a ∈ Ioc 0 (2^u), ∑ b ∈ Ioc 0 (2^u), 1 / ((a.lcm b):ℚ)) ≤ ((u:ℚ)+1)^3 := by
  let D := 2^u
  calc
    _ ≤ ∑ a ∈ Ioc 0 D, price 1 a * moment D 0 := by
      refine sum_le_sum fun a ha => ?_
      simpa only [price,pow_zero] using lcm_step D 0 (mem_Ioc.mp ha).1
    _ = moment D 1 * moment D 0 := by rw [←sum_mul]; rfl
    _ ≤ ((u:ℚ)+1)^(2^1) * ((u:ℚ)+1)^(2^0) :=
      mul_le_mul (moment_bound _ _) (moment_bound _ _) (moment_nonneg _ _) (by positivity)
    _ = _ := by ring

/-- The fourfold reciprocal-lcm sum costs fifteen harmonic factors. -/
theorem lcm_four (u : ℕ) :
    (∑ a ∈ Ioc 0 (2^u), ∑ b ∈ Ioc 0 (2^u), ∑ c ∈ Ioc 0 (2^u), ∑ d ∈ Ioc 0 (2^u),
      1 / (((a.lcm b).lcm (c.lcm d)) : ℚ)) ≤ ((u:ℚ)+1)^15 := by
  let D := 2^u
  have hn := moment_nonneg D
  calc
    _ ≤ ∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 D, ∑ c ∈ Ioc 0 D,
        price 1 ((a.lcm b).lcm c) * moment D 0 := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc => ?_
      have hl := Nat.lcm_pos (Nat.lcm_pos (mem_Ioc.mp ha).1 (mem_Ioc.mp hb).1)
        (mem_Ioc.mp hc).1
      refine le_trans ?_ (lcm_step D 0 hl)
      exact sum_le_sum fun _ _ => by simp only [price,pow_zero,Nat.lcm_assoc]; exact le_rfl
    _ ≤ ∑ a ∈ Ioc 0 D, ∑ b ∈ Ioc 0 D,
        price 2 (a.lcm b) * moment D 1 * moment D 0 := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (lcm_step D 1 (Nat.lcm_pos (mem_Ioc.mp ha).1 (mem_Ioc.mp hb).1)) (hn _)
    _ ≤ ∑ a ∈ Ioc 0 D, price 3 a * moment D 2 * moment D 1 * moment D 0 := by
      refine sum_le_sum fun a ha => ?_
      rw [← sum_mul,← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (lcm_step D 2 (mem_Ioc.mp ha).1) (hn _)) (hn _)
    _ = moment D 3 * moment D 2 * moment D 1 * moment D 0 := by
      rw [← sum_mul, ← sum_mul, ← sum_mul]
      rfl
    _ ≤ ((u:ℚ)+1)^(2^3) * ((u:ℚ)+1)^(2^2) * ((u:ℚ)+1)^(2^1) * ((u:ℚ)+1)^(2^0) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul (moment_bound _ _) (moment_bound _ _)
        (hn _) (by positivity)) (moment_bound _ _) (hn _) (by positivity))
        (moment_bound _ _) (hn _) (by positivity)
    _ = _ := by ring

end Legendre.Spectral
