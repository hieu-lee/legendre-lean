import Legendre.Parity.Wave

/-!
Product compression for the complementary variable. Attach any cofactor
divisor e, with an arbitrary bounded coefficient, to the long side b
of a crossed prefix d. Each product u=e b has at most τ(u) representations.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Legendre.PrimeTransfer

variable {k t i j a r B z : ℕ} {X Y : ℝ} {w : ℕ → ℝ}

private theorem compress (s : Scale k t X Y) (hi : i ≤ 570*k)
    (h₁ : 3*j+4*i+6*k+2 ≤ 4*t) (h₂ : j+k ≤ t)
    {P : Finset ℕ} {Z : Finset (ℕ × ℕ)}
    (hp : P ⊆ Ioc (2^i) (2*2^i))
    (hz : ∀ z ∈ Z, 0 < z.1 ∧ 0 < z.2 ∧ z.1*z.2 ≤ 2^j) :
    Box P Z ((Y-X)/((t:ℝ)+1)^15) (fun d y => err X Y (y.1*(d*y.2))) := by
  intro c b hc hb
  let f (z : ℕ × ℕ) := z.1*z.2
  let A := Icc 1 (2^j)
  let α (u : ℕ) := ∑ y ∈ Z with f y = u, b y
  let β (v : ℕ) := if v ∈ P then c v else 0
  have hm : ∀ y ∈ Z, f y ∈ A := fun y h =>
    mem_Icc.mpr ⟨Nat.mul_pos (hz y h).1 (hz y h).2.1,(hz y h).2.2⟩
  have ha (u : ℕ) (hu : u ∈ A) : |α u| ≤ (u.divisors.card:ℝ) := by
    have hu0 := (mem_Icc.mp hu).1
    have hcard : (Z.filter (fun y => f y = u)).card ≤ u.divisors.card := by
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro y hy
        obtain ⟨_,he⟩ := mem_filter.mp hy
        exact Nat.mem_divisors.mpr ⟨⟨y.2,he.symm⟩,by omega⟩
      · intro x hx y hy he
        obtain ⟨hx,hx'⟩ := mem_filter.mp hx
        have hxy := hx'.trans (mem_filter.mp hy).2.symm
        change x.1 = y.1 at he
        unfold f at hxy
        rw [← he] at hxy
        exact Prod.ext he (Nat.eq_of_mul_eq_mul_left (hz x hx).1 hxy)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y h =>
      hb y (mem_filter.mp h).1).trans ?_)
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hcard
  have hβ (v : ℕ) : |β v| ≤ 1 := by
    unfold β
    split
    · exact hc v ‹_›
    · norm_num
  have hs := wave_slab s hi h₁ h₂ ha (fun v _ => hβ v)
  rw [sum_comm] at hs
  refine Eq.trans_le (congrArg abs ?_) hs
  refine Eq.trans ?_ (sum_subset hp (fun v _ h => by simp [β,h]))
  refine sum_congr rfl fun v hv => ?_
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun u _ => ?_
  unfold α
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun y hy => ?_
  have hprod : y.1*(v*y.2) = u*v := by
    rw [← (mem_filter.mp hy).2]
    unfold f
    ring
  dsimp only
  rw [hprod,show β v = c v from if_pos hv,mul_comm (c v)]

private theorem slab (s : Scale k t X Y) (h : Plan k t a r)
    (hi : i ∈ Ico (190*k) (edge k a)) (hB : B ≤ 2^a)
    {P : Finset ℕ} (hP : P ⊆ Ioc (2^i) (2*2^i))
    (hw : ∀ q ∈ Icc 1 (2^r), |w q| ≤ 1) :
    |∑ q ∈ Icc 1 (2^r), w q * ∑ d ∈ P, (μ d : ℝ) * ∑ b ∈ Icc 1 (B/d),
      if d.minFac ≤ rank B b then err X Y (q*(d*b)) else 0| ≤
      (Y-X)/((t:ℝ)+1)^13 := by
  let Z := Icc 1 (2^r) ×ˢ Icc 1 (2^(a-i))
  obtain ⟨h₁,h₂,h₃⟩ := h.rectangle s hi
  have hz : ∀ y ∈ Z, 0 < y.1 ∧ 0 < y.2 ∧ y.1*y.2 ≤ 2^(r+(a-i)) := by
    intro y hy
    obtain ⟨hq,hb⟩ := mem_product.mp hy
    obtain ⟨hq,hq'⟩ := mem_Icc.mp hq
    obtain ⟨hb,hb'⟩ := mem_Icc.mp hb
    exact ⟨hq,hb,(Nat.mul_le_mul hq' hb').trans_eq (pow_add _ _ _).symm⟩
  have hd : ∀ d ∈ P, d.minFac < 2^t := by
    intro d dh
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (hP dh)
    rw [← pow_succ'] at hu
    exact ((Nat.minFac_le (lt_trans (by positivity) hl)).trans hu).trans_lt
      (Nat.pow_lt_pow_right (by decide) h₃)
  have hy : ∀ y ∈ Z, y.2 < 2^t := by
    intro y hh
    have hk := s.large
    exact (mem_Icc.mp (mem_product.mp hh).2).2.trans_lt
      (Nat.pow_lt_pow_right (by decide) (by omega))
  have hi' := (mem_Ico.mp hi).2.le.trans (edge_le h)
  have hs := ((compress s hi' h₁ h₂ hP hz).triangle Nat.minFac (fun y => rank B y.2) hd).swap
  have hc := (hs.triangle Prod.snd (fun d => B/d) hy).swap
    (fun d => (μ d:ℝ)) (fun y => w y.1)
    (fun d _ => by change |(μ d:ℝ)| ≤ 1; exact_mod_cast abs_moebius_le_one (n:=d))
    (fun y h => hw y.1 (mem_product.mp h).1)
  have he : ((t:ℝ)+1)*((t+1)*((Y-X)/(t+1)^15)) = (Y-X)/(t+1)^13 := by field_simp
  rw [he] at hc
  refine Eq.trans_le (congrArg abs ?_) hc
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d dh => ?_
  have hdb : B/d ≤ 2^(a-i) := by
    have hl := (mem_Ioc.mp (hP dh)).1
    refine (Nat.div_le_div_left hl.le (by positivity)).trans (Nat.div_le_of_le_mul ?_)
    rw [←pow_add]
    exact hB.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have he' : Icc 1 (B/d) = (Icc 1 (2^(a-i))).filter (fun b => b ≤ B/d) := by
    ext b
    rw [mem_filter,mem_Icc,mem_Icc]
    omega
  unfold Z
  rw [sum_product]
  refine sum_congr rfl fun q _ => ?_
  rw [he',sum_filter]
  refine sum_congr rfl fun b _ => ?_
  simp only [mul_ite,mul_zero]
  split_ifs <;> ring

/-- The factor 2^r is an unrestricted divisor on the **cofactor** of the
prime label. The extra charge in the exponent condition is 6r. -/
theorem long_joint (s : Scale k t X Y) (h : Plan k t a r) (hB : B ≤ 2^a)
    (hw : ∀ q ∈ Icc 1 (2^r), |w q| ≤ 1) :
    |∑ q ∈ Icc 1 (2^r), w q *
      ∑ d ∈ frontier (2^(190*k)) (2^(edge k a)), (μ d : ℝ) * ∑ b ∈ Icc 1 (B/d),
        if d.minFac ≤ rank B b then err X Y (q*(d*b)) else 0| ≤
      (Y-X)/((t:ℝ)+1)^12 := by
  let f d := Nat.log 2 (d-1)
  let A := frontier (2^(190*k)) (2^(edge k a))
  let S := Ico (190*k) (edge k a)
  have hp (d : ℕ) (hd : d ∈ A) : 1 < d :=
    (one_le_pow₀ (by decide)).trans_lt (frontier_bounds hd).1
  have hm : ∀ d ∈ A, f d ∈ S := by
    intro d hd
    have hl := (frontier_bounds hd).1
    have hu := frontier_sharp (edge_cut k a) hd
    have := hp d hd
    exact mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) (by omega),
      Nat.log_lt_of_lt_pow (by omega) (by omega)⟩
  have hh (i : ℕ) : A.filter (fun d => f d = i) ⊆ Ioc (2^i) (2*2^i) := by
    intro d hd
    obtain ⟨hd',rfl⟩ := mem_filter.mp hd
    have := hp d hd'
    rw [mem_Ioc,←pow_succ']
    exact ⟨Nat.lt_of_le_pred (by omega) (Nat.pow_log_le_self _ (by omega)),
      by unfold f; have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d-1); omega⟩
  have hf (G : ℕ → ℝ) :
      (∑ d ∈ frontier (2^(190*k)) (2^(edge k a)), G d) =
        ∑ i ∈ S, ∑ d ∈ A with f d = i, G d :=
    (sum_fiberwise_of_maps_to hm G).symm
  simp_rw [hf, mul_sum]
  rw [sum_comm]
  have hs (i : ℕ) (hi : i ∈ S) := slab s h hi hB (hh i) hw
  simp only [mul_sum] at hs
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hs).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hc : (S.card:ℝ) ≤ t+1 := by
    exact_mod_cast (show S.card ≤ t+1 by
      unfold S
      rw [Nat.card_Ico]
      have := edge_le h
      have := s.lo
      omega)
  have := s.length
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  field_simp

end Legendre.PrimeTransfer
