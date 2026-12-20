-- Adapted from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/H28/
-- ACProduct.lean and ProductEnergy.lean at commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- https://github.com/bernkastel299792458/legendre-almost-primes
import Legendre.P2.Fourier.GcdSeparate
import Legendre.P2.Fourier.Price

/-! The merged prime and divisor axis of the g,e square. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

def productAxis (Q U : Finset ℕ) := (Q ×ˢ U).image (fun t => t.1*t.2)

def productWeight (Q U : Finset ℕ) (a c : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ t ∈ (Q ×ˢ U).filter (fun t => t.1*t.2=m), a t.1*c t.2

def geAxis (S : Finset ℕ) (M g e : ℕ) :=
  (Icc 1 M).filter (fun u => g*e*u ∈ S)

theorem smoothProductInj (Q U : Finset ℕ) (hp : ∀ q ∈ Q, q.Prime)
    (away : ∀ q ∈ Q, ∀ u ∈ U, ¬q ∣ u) :
    Set.InjOn (fun t : ℕ × ℕ => t.1*t.2) (Q ×ˢ U : Finset (ℕ × ℕ)) := by
  rintro ⟨q,u⟩ hu ⟨p,v⟩ hv h
  obtain ⟨hq,hu⟩ := mem_product.mp hu
  obtain ⟨hp',hv⟩ := mem_product.mp hv
  change q*u = p*v at h
  have dvd : q ∣ p*v := h ▸ Nat.dvd_mul_right q u
  have eq := ((hp q hq).dvd_mul.mp dvd).resolve_right (away q hq v hv)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq (hp q hq) (hp p hp')).mp eq
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (hp q hq).pos h)

theorem productAt (Q U : Finset ℕ) (a b : ℕ → ℝ)
    (inj : Set.InjOn (fun t : ℕ × ℕ => t.1*t.2) (Q ×ˢ U : Finset (ℕ × ℕ)))
    (q u : ℕ) (hq : q ∈ Q) (hu : u ∈ U) :
    productWeight Q U a b (q*u) = a q*b u := by
  unfold productWeight
  have inSet : (q,u) ∈ Q ×ˢ U := mem_product.mpr ⟨hq,hu⟩
  have member : (q,u) ∈ (Q ×ˢ U).filter (fun t => t.1*t.2 = q*u) :=
    mem_filter.mpr ⟨inSet,rfl⟩
  apply sum_eq_single_of_mem (q,u) member
  intro t ht ne
  obtain ⟨ht,e⟩ := mem_filter.mp ht
  exact (ne (inj ht inSet e)).elim

theorem productEnergy (Q U : Finset ℕ) (a b : ℕ → ℝ)
    (inj : Set.InjOn (fun t : ℕ × ℕ => t.1*t.2) (Q ×ˢ U : Finset (ℕ × ℕ)))
    (box : ℕ → Prop) [DecidablePred box] :
    (∑ m ∈ (productAxis Q U).filter box, (productWeight Q U a b m)^2) =
      ∑ q ∈ Q, a q^2 * ∑ u ∈ U.filter (fun u => box (q*u)), b u^2 := by
  rw [sum_filter,productAxis,sum_image inj,sum_product]
  apply sum_congr rfl
  intro q hq
  rw [sum_filter,mul_sum]
  apply sum_congr rfl
  intro u hu
  simp only [productAt Q U a b inj q u hq hu,mul_pow,mul_ite,mul_zero]

/-- Every merged integer identifies its outer prime on a smooth support. -/
theorem geProductInj (Q : Finset ℕ) (z R : ℝ) (M g e : ℕ)
    (primes : ∀ q ∈ Q, q.Prime ∧ z ≤ (q : ℝ)) :
    Set.InjOn (fun t : ℕ × ℕ => t.1*t.2)
      (Q ×ˢ geAxis (Selberg.support R z) M g e : Finset (ℕ × ℕ)) := by
  apply smoothProductInj _ _ (fun q hq => (primes q hq).1)
  intro q hq u hu hdiv
  have hd := (mem_filter.mp hu).2
  have hsq := Selberg.support_squarefree _ hd
  have hp := (primes q hq).1.mem_primeFactors (dvd_mul_of_dvd_right hdiv (g*e)) hsq.ne_zero
  exact (not_lt_of_ge (primes q hq).2) (Selberg.support_primes _ hd q hp)

private theorem product_sum (Q U : Finset ℕ) (a b : ℕ → ℝ) (F : ℕ → ℝ) :
    ∑ q ∈ Q, ∑ u ∈ U, a q*b u*F (q*u) =
      ∑ m ∈ productAxis Q U, productWeight Q U a b m * F m := by
  let key (t : ℕ × ℕ) := t.1*t.2
  let term (t : ℕ × ℕ) := a t.1*b t.2*F (key t)
  have h := sum_fiberwise_of_maps_to (s := Q ×ˢ U) (fun t ht => mem_image_of_mem key ht) term
  change (∑ t ∈ Q, ∑ u ∈ U, term (t,u)) = _
  rw [← sum_product Q U term, ← h]
  apply sum_congr rfl
  intro m _
  rw [productWeight, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  change a p.1*b p.2*F (key p) = _
  have hk : key p = m := (mem_filter.mp hp).2
  rw [hk]

/-- The g,e identity is pointwise in the window and keeps the Möbius sign
outside the separated axes. -/
theorem geError_eq_separated (n : ℕ) (Q : Finset ℕ) (w : ℕ → ℝ) (R z : ℝ) :
    let S := Selberg.support R z
    let M := ⌈R⌉₊
    ∑ q ∈ Q, w q * geError n q R z =
      ∑ g ∈ Icc 1 M, ∑ e ∈ Icc 1 M,
        let J := geAxis S M g e
        let coeff := fun d => Selberg.weight S (g*e*d)
        (ArithmeticFunction.moebius e : ℝ) *
          ∑ u ∈ productAxis Q J, ∑ v ∈ J, productWeight Q J w coeff u * coeff v *
            residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) (g*e^2*u*v) 0 := by
  dsimp only
  let S := Selberg.support R z
  let M := ⌈R⌉₊
  let F (d : ℕ) : ℝ :=
    residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) (d : ℝ) 0
  have hs : S ⊆ Icc 1 M := by
    intro d hd
    obtain ⟨hlt, hsq, _⟩ := Selberg.mem_support.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero, (Nat.lt_ceil.mpr hlt).le⟩
  have hq (q : ℕ) :
      geError n q R z = ∑ g ∈ Icc 1 M, ∑ e ∈ Icc 1 M,
        ∑ a ∈ geAxis S M g e, ∑ b ∈ geAxis S M g e,
          (ArithmeticFunction.moebius e : ℝ) * Selberg.weight S (g*e*a) *
            Selberg.weight S (g*e*b) * F (q*(g*e^2*a*b)) := by
    simpa [geError, geAxis, S, F, Nat.cast_mul] using
      gcd_separate S M hs (Selberg.weight S) (fun d => F (q*d))
  simp_rw [hq, mul_sum]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun g hg => ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  let J := geAxis S M g e
  let coeff (d : ℕ) := Selberg.weight S (g*e*d)
  let K (a b : ℕ) := F (g*e^2*a*b)
  have hm (a b q : ℕ) : F (q*(g*e^2*a*b)) = K (q*a) b := by
    unfold K
    congr 1
    ring
  simp_rw [hm]
  have hterm (b : ℕ) :
      (∑ q ∈ Q, ∑ a ∈ J, w q * ((ArithmeticFunction.moebius e : ℝ) * coeff a * coeff b * K (q*a) b)) =
        (ArithmeticFunction.moebius e : ℝ) * (∑ u ∈ productAxis Q J,
          productWeight Q J w coeff u * coeff b * K u b) := by
    calc
      _ = (ArithmeticFunction.moebius e : ℝ) *
          ∑ q ∈ Q, ∑ a ∈ J, w q * coeff a * (coeff b * K (q*a) b) := by
        simp only [mul_sum]
        exact sum_congr rfl fun q _ => sum_congr rfl fun a _ => by ring
      _ = _ := by
        rw [product_sum Q J w coeff (fun u => coeff b * K u b)]
        simp only [mul_assoc]
  have hphase (u b : ℕ) :
      residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) ((g : ℝ)*e^2*u*b) 0 =
        K u b := by
    dsimp only [K, F]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  conv_rhs => simp only [hphase, ← mul_sum]
  change (∑ q ∈ Q, ∑ a ∈ J, ∑ b ∈ J, w q *
    ((ArithmeticFunction.moebius e : ℝ) * coeff a * coeff b * K (q*a) b)) =
      (ArithmeticFunction.moebius e : ℝ) * ∑ u ∈ productAxis Q J, ∑ b ∈ J,
        productWeight Q J w coeff u * coeff b * K u b
  conv_lhs =>
    arg 2
    intro q
    rw [sum_comm]
  rw [sum_comm (s := Q) (t := J)]
  simp_rw [hterm, ← mul_sum]
  rw [sum_comm (s := J) (t := productAxis Q J)]

/-- A bound on each q fibre converts to an outer-axis norm with a single
prime reciprocal mass. -/
theorem merged_moment_le (Q J : Finset ℕ) (w b : ℕ → ℝ) (box : ℕ → Prop)
    [DecidablePred box] (M W B : ℝ)
    (hinj : Set.InjOn (fun t : ℕ × ℕ => t.1*t.2) (Q ×ˢ J : Finset (ℕ × ℕ)))
    (hw : ∀ q ∈ Q, (w q)^2 ≤ W^2)
    (hB : ∀ q ∈ Q, ∑ u ∈ J.filter (fun u => box (q*u)), (b u)^2 ≤ B^2*M/q) :
    ∑ m ∈ (productAxis Q J).filter box, (productWeight Q J w b m)^2 ≤
      W^2*B^2*(∑ q ∈ Q, 1/(q : ℝ))*M := by
  rw [productEnergy Q J w b hinj box]
  calc
    _ ≤ ∑ q ∈ Q, W^2*(B^2*M/q) := by
      apply sum_le_sum fun q hq => mul_le_mul (hw q hq) (hB q hq)
        (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv, one_mul, mul_sum, sum_mul]; apply sum_congr rfl; intro q _; ring

end
end Legendre.P2.Fourier
