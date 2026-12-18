import Legendre.Spectral
import Legendre.Selberg

/-!
# Mean square of moving divisibility counts

Project one centered count along the period of the other to get a
centered count at the gcd. This bounds covariance over a common period.
The finite spectral transfer then gives a short average uniformly for
arbitrary signed weights, with no external distribution estimate.
-/

open Finset

namespace Legendre.Spectral

/-- Number of multiples of `d` among the next `h` integers after `n`. -/
def hits (d h n : ℕ) : ℚ := ∑ r ∈ Ioc 0 h, if d ∣ n+r then 1 else 0

/-- Centered count of multiples in a moving interval. -/
def loss (d h n : ℕ) : ℚ := hits d h n - (h:ℚ)/d

private lemma hits_count (d h n : ℕ) :
    hits d h n = (#{m ∈ Ioc n (n+h) | d ∣ m} : ℚ) := by
  rw [← sum_boole]
  unfold hits
  refine sum_nbij' (fun r => n+r) (fun m => m-n) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_Ioc] at *
    omega
  · intro m hm
    simp only [mem_Ioc] at *
    omega
  · exact fun _ _ => by simp
  · intro m hm
    simp only [mem_Ioc] at hm ⊢
    omega
  · exact fun _ _ => rfl

private lemma hits_period (d h : ℕ) : Function.Periodic (hits d h) d := by
  intro n
  unfold hits
  refine sum_congr rfl fun r _ => ?_
  simp only [Nat.add_right_comm n d r,← Nat.dvd_add_iff_left (dvd_refl d)]

/-- Centering preserves the period of the underlying congruence. -/
theorem loss_period (d h : ℕ) : Function.Periodic (loss d h) d := by
  intro n
  unfold loss
  rw [hits_period d h n]

private lemma shift_count {d e : ℕ} (hd : 0 < d) (he : 0 < e) (n : ℕ) :
    (∑ u ∈ range (e / e.gcd d), if e ∣ n + d*u then (1:ℚ) else 0) =
      if e.gcd d ∣ n then 1 else 0 := by
  split_ifs with h
  · have hc : n*(e-1) ≡ 0 [MOD e.gcd d] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h _)
    let w := Nat.chineseRemainder' hc
    have hw := Nat.chineseRemainder'_lt_lcm hc he.ne' hd.ne'
    change w.val < e.lcm d at hw
    rw [Nat.lcm_comm, Nat.lcm_eq_mul_div, Nat.gcd_comm,
      Nat.mul_div_assoc d (Nat.gcd_dvd_left e d)] at hw
    obtain ⟨u,hu⟩ := Nat.modEq_zero_iff_dvd.mp w.property.2
    rw [hu] at hw
    have hub := Nat.lt_of_mul_lt_mul_left hw
    have hus : n + d*u ≡ 0 [MOD e] := by
      rw [← hu]
      refine (w.property.1.add_left n).trans ?_
      rw [show n+n*(e-1) = n*e by
        have := Nat.mul_sub_one n e
        have := Nat.le_mul_of_pos_right n he
        omega]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    rw [sum_eq_single_of_mem u (mem_range.mpr hub)]
    · exact ite_eq_left (Nat.modEq_zero_iff_dvd.mp hus)
    · intro v hv hne
      refine ite_eq_right fun hv' => hne ?_
      have hvu := (Nat.modEq_zero_iff_dvd.mpr hv').trans hus.symm
      exact (Nat.ModEq.cancel_left_div_gcd he (hvu.add_left_cancel' n)).eq_of_lt_of_lt
        (mem_range.mp hv) hub
  · refine sum_eq_zero fun u _ => ite_eq_right fun hu => h ?_
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right e d) u)).mpr
      ((Nat.gcd_dvd_left e d).trans hu)

private lemma shift_loss {d e : ℕ} (hd : 0 < d) (he : 0 < e) (h n : ℕ) :
    (∑ u ∈ range (e / e.gcd d), loss e h (n+d*u)) = loss (e.gcd d) h n := by
  have hg := Nat.gcd_pos_of_pos_left d he
  have hu : ((e / e.gcd d : ℕ) : ℚ) * (e.gcd d : ℚ) = e := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left e d)
  unfold loss hits
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm]
  congr 1
  · refine sum_congr rfl fun r _ => ?_
    simp_rw [Nat.add_right_comm n _ r]
    exact shift_count hd he _
  · field_simp
    nlinarith only [congrArg (fun x : ℚ => x*h) hu]

private lemma loss_mean {d L : ℕ} (hd : 0 < d) (hdiv : d ∣ L) (h : ℕ) :
    (∑ n ∈ range L, loss d h n) = 0 := by
  have he (n : ℕ) : (∑ u ∈ range d, loss d h (n+u)) = 0 := by
    have hh := shift_loss (by decide : 0 < 1) hd h n
    simpa [loss,hits] using hh
  obtain ⟨k,rfl⟩ := hdiv
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,sum_range_add,ih,he,add_zero]

private lemma hits_mean {d L : ℕ} (hd : 0 < d) (hdiv : d ∣ L) (h : ℕ) :
    (∑ n ∈ range L, hits d h n) = L * ((h:ℚ)/d) := by
  have hh := loss_mean hd hdiv h
  unfold loss at hh
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_eq_zero] at hh
  exact hh

/-- Complete-period covariance of centered divisibility counts. Averaging
the second factor along multiples of the first modulus leaves exactly
one centered count at their gcd. -/
theorem covariance {d e L : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdL : d ∣ L) (heL : e ∣ L) (h : ℕ) :
    |∑ n ∈ range L, loss d h n * loss e h n| ≤ (L:ℚ) * h / d.lcm e := by
  let k := e / e.gcd d
  have hk : d*k = d.lcm e := by
    rw [Nat.lcm_eq_mul_div,Nat.gcd_comm,Nat.mul_div_assoc _ (Nat.gcd_dvd_left e d)]
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hk.symm ▸ Nat.lcm_pos hd he)
  let F (n : ℕ) := hits d h n * loss e h n
  have hF : Function.Periodic F L :=
    (multiple_period hdL (hits_period d h)).mul (multiple_period heL (loss_period e h))
  have hs : (∑ n ∈ range L, loss d h n * loss e h n) = ∑ n ∈ range L, F n := by
    simp only [show ∀ n, loss d h n = hits d h n - (h:ℚ)/d from fun _ => rfl,
      sub_mul, sum_sub_distrib, ← mul_sum, loss_mean he heL, mul_zero, sub_zero, F]
  have proj : (k:ℚ) * (∑ n ∈ range L, F n) =
      ∑ n ∈ range L, hits d h n * loss (e.gcd d) h n := by
    calc
      _ = ∑ u ∈ range k, ∑ n ∈ range L, F (n + d*u) := by
        simp_rw [sum_translate hF]
        simp
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun n _ => ?_
        rw [← shift_loss hd he,mul_sum]
        refine sum_congr rfl fun u _ => ?_
        unfold F
        rw [multiple_period (dvd_mul_right d u) (hits_period d h) n]
  rw [hs]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < k)
  rw [← abs_of_pos (by positivity : (0:ℚ)<k), ← abs_mul,proj]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ range L, hits d h n := by
      refine sum_le_sum fun n _ => ?_
      have hn : 0 ≤ hits d h n := by rw [hits_count]; positivity
      rw [abs_mul,abs_of_nonneg hn]
      apply mul_le_of_le_one_right hn
      rw [loss,hits_count]
      exact Density.multiple_error n h (Nat.gcd_pos_of_pos_left d he)
    _ = _ := by
      rw [hits_mean hd hdL,← hk,Nat.cast_mul,abs_of_pos (by positivity : (0:ℚ)<k)]
      field_simp

private lemma transfer_rat {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℚ)
    {N B L : ℕ} (hB : 0 < B) (hL : 0 < L) (hsize : 6*B*N ≤ L)
    (hp : ∀ i ∈ S, ∃ p : ℕ, 0 < p ∧ p ∣ L ∧ B*p ≤ L ∧ Function.Periodic (f i) p)
    (hpos : ∀ n : ℕ, 0 ≤ ∑ i ∈ S, f i n) :
    (B : ℚ) * (∑ n ∈ range N, ∑ i ∈ S, f i n) ≤ 4 * (∑ n ∈ range L, ∑ i ∈ S, f i n) := by
  have ht := period_transfer S (fun i n => (f i n : ℝ)) hB hL hsize (by
    intro i hi
    obtain ⟨p,hp',hd,hs,hf⟩ := hp i hi
    exact ⟨p,hp',hd,hs,fun n => congrArg Rat.cast (hf n)⟩) (by
      intro n
      rw [← Rat.cast_sum]
      exact_mod_cast hpos n)
  simp_rw [← Rat.cast_sum] at ht
  exact_mod_cast ht

/-- A finite large-sieve estimate for weighted divisibility discrepancies
in moving intervals. No distribution hypothesis on the moduli is needed. -/
theorem shifted_mean_square {ι : Type*} (S : Finset ι)
    (d : ι → ℕ) (w : ι → ℚ) {Q : ℕ} (hQ : 0 < Q)
    (hd : ∀ i ∈ S, 0 < d i ∧ d i ≤ Q) (hw : ∀ i ∈ S, |w i| ≤ 1) (N h : ℕ) :
    (∑ n ∈ range N, (∑ i ∈ S, w i * loss (d i) h n)^2) ≤
      4*(6*(N:ℚ)+Q^2)*h*(∑ i ∈ S, ∑ j ∈ S, 1/(Nat.lcm (d i) (d j) : ℚ)) := by
  let B := (Q^2).factorial
  let L := B * (6*N+Q^2)
  have hB : 0 < B := Nat.factorial_pos _
  have hL : 0 < L := by unfold L; positivity
  have hsize : 6*B*N ≤ L := by unfold L; nlinarith
  let f (z : ι × ι) (n : ℕ) := (w z.1 * w z.2) * (loss (d z.1) h n * loss (d z.2) h n)
  have hex (n : ℕ) : (∑ i ∈ S, w i * loss (d i) h n)^2 = ∑ z ∈ S ×ˢ S, f z n := by
    rw [sq,sum_mul_sum,sum_product]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold f; ring
  have hp (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      0 < Nat.lcm (d i) (d j) ∧ Nat.lcm (d i) (d j) ≤ Q^2 ∧
        Nat.lcm (d i) (d j) ∣ L := by
    have hl := Nat.lcm_pos (hd i hi).1 (hd j hj).1
    have hle := (Nat.le_of_dvd (Nat.mul_pos (hd i hi).1 (hd j hj).1)
      (Nat.lcm_dvd_mul (d i) (d j))).trans (Nat.mul_le_mul (hd i hi).2 (hd j hj).2)
    rw [← sq] at hle
    exact ⟨hl,hle,dvd_mul_of_dvd_left (Nat.dvd_factorial hl hle) _⟩
  simp_rw [hex]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < B)
  refine (transfer_rat _ f hB hL hsize ?_ (fun n => (hex n).symm ▸ sq_nonneg _)).trans ?_
  · intro z hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    obtain ⟨hp0,hp1,hp2⟩ := hp z.1 hi z.2 hj
    refine ⟨_,hp0,hp2,Nat.mul_le_mul_left B (hp1.trans (Nat.le_add_left _ _)),?_⟩
    intro n
    unfold f
    rw [multiple_period (Nat.dvd_lcm_left _ _) (loss_period (d z.1) h) n,
      multiple_period (Nat.dvd_lcm_right _ _) (loss_period (d z.2) h) n]
  · have hs : (∑ n ∈ range L, ∑ z ∈ S ×ˢ S, f z n) ≤
        (L:ℚ)*h*(∑ i ∈ S, ∑ j ∈ S, 1/(Nat.lcm (d i) (d j) : ℚ)) := by
      rw [sum_comm, sum_product,mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      obtain ⟨_,_,hdL⟩ := hp i hi j hj
      unfold f
      rw [← mul_sum, ← mul_div_assoc, mul_one]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (((mul_le_of_le_one_left (abs_nonneg _) (hw i hi)).trans (hw j hj)))).trans (covariance (hd i hi).1 (hd j hj).1
          ((Nat.dvd_lcm_left _ _).trans hdL) ((Nat.dvd_lcm_right _ _).trans hdL) h)
    refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℚ) ≤ 4)).trans_eq ?_
    unfold L
    push_cast
    ring

end Legendre.Spectral
