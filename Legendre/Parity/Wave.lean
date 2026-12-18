import Legendre.Parity.Scale

/-!
The unrestricted rectangular estimate after attaching a divisor variable
to the Cauchy side. Rows with large multiplicity cost only a square mean.
-/

open Finset
namespace Legendre.PrimeTransfer
open Legendre.Reciprocal

variable {k t i j b : ℕ} {X Y : ℝ} {α β : ℕ → ℝ}

private theorem wave_box (s : Scale k t X Y)
    (h₁ : 3*j+4*i+6*k+2 ≤ 4*t) (h₂ : j+k ≤ t)
    (ha : ∀ u ∈ Ioc (2^j) (2*2^j), |α u| ≤ (u.divisors.card:ℝ))
    (hb : ∀ v ∈ Ioc (2^i) (2*2^i), |β v| ≤ 1) :
    |∑ u ∈ Ioc (2^j) (2*2^j), ∑ v ∈ Ioc (2^i) (2*2^i),
      α u * β v * err X Y (u*v)| ≤ (Y-X)/((t:ℝ)+1)^16 := by
  have hk := s.large
  have hs := rectangle_of_sq (fun _ => 0) (m:=k-k/10) (r:=k/10) (q:=1) (t:=t) (X:=X) (Y:=Y)
    (by omega) (by decide) (Nat.one_le_pow _ _ (by decide)) (by simpa using s.left) (by simpa using s.right)
    s.width (by omega : 3*j+4*i+6*(k-k/10+k/10)+2 ≤ 4*t) (by omega)
    (divisor_norm (t:=t) (by omega : j < t) ha) hb
  simp only [add_zero] at hs
  have he : (∑ u ∈ Ioc (2^j) (2*2^j), ∑ v ∈ Ioc (2^i) (2*2^i),
      α u * β v * err X Y (u*v)) =
      (2*((t:ℝ)+1)^2) * ∑ u ∈ Ioc (2^j) (2*2^j), ∑ v ∈ Ioc (2^i) (2*2^i),
        α u / (2*((t:ℝ)+1)^2) * β v *
        (Int.fract (Y/((u:ℝ)*v)) - Int.fract (X/((u:ℝ)*v))) := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [err,Nat.cast_mul]
    field_simp
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2*((t:ℝ)+1)^2)]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  have := s.length
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (4096*((t:ℝ)+1)^20)*((Y-X)/2^((k-k/10)/3-1)) := by ring
    _ ≤ 2^((k-k/10)/3-1)*((Y-X)/2^((k-k/10)/3-1)) := mul_le_mul_of_nonneg_right s.reserve (by positivity)
    _ = _ := by field_simp

private theorem unit_box (s : Scale k t X Y) (hi : i ≤ 570*k)
    (ha : |α 1| ≤ ((1:ℕ).divisors.card:ℝ))
    (hb : ∀ v ∈ Ioc (2^i) (2*2^i), |β v| ≤ 1) :
    |∑ v ∈ Ioc (2^i) (2*2^i), α 1 * β v * err X Y (1*v)| ≤
      (Y-X)/((t:ℝ)+1)^16 := by
  have ha' : |α 1| ≤ 1 := by simpa using ha
  have he (v : ℕ) (hv : v ∈ Ioc (2^i) (2*2^i)) :
      |α 1 * β v * err X Y (1*v)| ≤ 1 := by
    rw [abs_mul,abs_mul]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (((mul_le_of_le_one_left (abs_nonneg _) ha').trans (hb v hv)))).trans (err_unit _ _ _))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
  rw [sum_const,Nat.card_Ioc,show 2*2^i-2^i=2^i by omega,nsmul_eq_mul,mul_one]
  have := s.length
  refine le_trans (b:=(2:ℝ)^(970*k)) ?_ (s.tiny.trans ?_)
  · exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ 970*k))
  · exact div_le_div_of_nonneg_left this.le (by positivity)
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by decide : 16 ≤ 20))

/-- One dyadic denominator slab, with an arbitrary divisor-bounded mask
over the full other coordinate. -/
theorem wave_slab (s : Scale k t X Y) (hi : i ≤ 570*k)
    (h₁ : 3*b+4*i+6*k+2 ≤ 4*t) (h₂ : b+k ≤ t)
    (ha : ∀ u ∈ Icc 1 (2^b), |α u| ≤ (u.divisors.card:ℝ))
    (hb : ∀ v ∈ Ioc (2^i) (2*2^i), |β v| ≤ 1) :
    |∑ u ∈ Icc 1 (2^b), ∑ v ∈ Ioc (2^i) (2*2^i), α u * β v * err X Y (u*v)| ≤
      (Y-X)/((t:ℝ)+1)^15 := by
  let G (u : ℕ) := ∑ v ∈ Ioc (2^i) (2*2^i), α u * β v * err X Y (u*v)
  let E := (Y-X)/((t:ℝ)+1)^16
  have hE : 0 ≤ E := by have := s.length; unfold E; positivity
  have h (j : ℕ) (hj : j ≤ b) :
      |∑ u ∈ Ioc 0 (2^j), G u| ≤ ((j:ℝ)+1)*E := by
    induction j with
    | zero =>
      rw [pow_zero,show Ioc (0:ℕ) 1 = {1} by decide,sum_singleton,Nat.cast_zero,zero_add,one_mul]
      exact unit_box s hi (ha 1 (mem_Icc.mpr ⟨le_rfl,one_le_pow₀ (by decide)⟩)) hb
    | succ j ih =>
      rw [pow_succ',←sum_Ioc_consecutive G (Nat.zero_le (2^j)) (by omega),Nat.cast_succ,
        add_mul,one_mul]
      refine (abs_add_le _ _).trans (add_le_add (ih (by omega)) ?_)
      apply wave_box s (by omega) (by omega) _ hb
      intro u hu
      obtain ⟨h0,h1⟩ := mem_Ioc.mp hu
      rw [←pow_succ'] at h1
      exact ha u (mem_Icc.mpr ⟨Nat.zero_le _ |>.trans_lt h0,
        h1.trans (Nat.pow_le_pow_right (by decide) hj)⟩)
  have he : Icc 1 (2^b) = Ioc 0 (2^b) := by
    ext u
    rw [mem_Icc,mem_Ioc]
    omega
  rw [he]
  refine (h b le_rfl).trans ?_
  have hbt : (b:ℝ)+1 ≤ t+1 := by exact_mod_cast (show b+1 ≤ t+1 by omega)
  refine (mul_le_mul_of_nonneg_right hbt hE).trans_eq ?_
  unfold E
  field_simp

end Legendre.PrimeTransfer
