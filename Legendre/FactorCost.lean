import Legendre.Aggregate

/-!
# Paying the accumulated divisor errors

At most 12496 shell extensions consume more than k bits apiece. Three
powers of the binary length per extension cover the fiber multiplicity,
the harmonic path and all the precision levels along its trunk.
-/

namespace Legendre.LinearSieve.Factor

private def scale (k t b : ℕ) := (t:ℚ)^(3*(b/(k)))

def cost (k t x b s : ℕ) := ((10241-s:ℕ):ℚ)*scale k t b * (2*(x/(t:ℚ)^40005))

theorem cost_nonneg (k t x b s : ℕ) : 0 ≤ cost k t x b s := by
  exact mul_nonneg (by unfold scale; positivity) (mul_nonneg (by norm_num)
    (div_nonneg (Nat.cast_nonneg x) (pow_nonneg (Nat.cast_nonneg _) _)))

theorem cost_base {s t : ℕ} (hs : s ≤ 10240) (ht : 1 ≤ t) (k x b : ℕ) :
    2*(x/(t:ℚ)^40005) ≤ cost k t x b s := by
  have hh : (1:ℚ) ≤ ((10241-s:ℕ):ℚ) := by exact_mod_cast (show 1 ≤ 10241-s by omega)
  have he : 1 ≤ scale k t b := one_le_pow₀ (by exact_mod_cast ht)
  exact le_mul_of_one_le_left (mul_nonneg (by norm_num)
    (div_nonneg (Nat.cast_nonneg x) (pow_nonneg (Nat.cast_nonneg _) _)))
    (one_le_mul_of_one_le_of_one_le hh he)

theorem cost_mono (k t x b s : ℕ) : cost k t x b (s+1) ≤ cost k t x b s := by
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by unfold scale;positivity))
    (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg x) (pow_nonneg (Nat.cast_nonneg _) _)))
  exact_mod_cast (show 10241-(s+1) ≤ 10241-s by omega)

private theorem depth {k b L : ℕ} (hk : 0 < k) (hL : k < L) (hb : L ≤ b) :
    3*((b-L)/(k))+3 ≤ 3*(b/(k)) := by
  have hl : (b-L)/(k)+1 ≤ b/(k) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (b-L) (k)
    omega
  omega

private theorem scale_step {k t b L : ℕ} (hk : 0 < k) (ht : 20482 ≤ t)
    (hL : k < L) (hLt : L ≤ t) (hb : L ≤ b) (j : ℕ) :
    ((L:ℚ)+1)*t*((10241-j:ℕ):ℚ)*scale k t (b-L) ≤ scale k t b := by
  have ht' : (20482:ℚ) ≤ t := by exact_mod_cast ht
  have h₁ : (L:ℚ)+1 ≤ 2*t := by exact_mod_cast (show L+1 ≤ 2*t by omega)
  have h₂ : ((10241-j:ℕ):ℚ) ≤ 10241 := by exact_mod_cast (Nat.sub_le 10241 j)
  have h₃ : ((L:ℚ)+1)*t*((10241-j:ℕ):ℚ) ≤ (t:ℚ)^3 := by
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) h₂
      (by positivity) (by positivity)) ?_
    linarith only [mul_le_mul_of_nonneg_right ht' (sq_nonneg (t:ℚ))]
  unfold scale
  refine (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans ?_
  rw [←pow_add,add_comm]
  exact pow_le_pow_right₀ (by linarith only [ht']) (depth hk hL hb)

theorem cost_step {k t b L s : ℕ} (hk : 0 < k) (ht : 20482 ≤ t)
    (hL : k < L) (hLt : L ≤ t) (hb : L ≤ b) (hs : s < 10240) (x : ℕ) :
    ((L:ℚ)+1)*(t * cost k t x (b-L) (s-320)) + cost k t x b (s+1) ≤ cost k t x b s := by
  have h := scale_step hk ht hL hLt hb (s-320)
  have he : ((10241-s:ℕ):ℚ) = ((10241-(s+1):ℕ):ℚ)+1 := by
    exact_mod_cast (show 10241-s = 10241-(s+1)+1 by omega)
  unfold cost
  conv_rhs => rw [he,add_mul,one_mul,add_mul,add_comm]
  refine add_le_add_left ?_ _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (mul_nonneg (by norm_num)
    (div_nonneg (Nat.cast_nonneg x) (pow_nonneg (Nat.cast_nonneg _) _))))
  simp only [mul_assoc]

theorem cost_last {k t b : ℕ} (hk : 0 < k) (ht : 20482 ≤ t)
    (hb : b ≤ 12497*k) {A : ℚ} (ha' : A ≤ (t:ℚ)^2) (x s : ℕ) :
    A * cost k t x b s ≤ x / (t:ℚ)^5 := by
  have ht' : (20482:ℚ) ≤ t := by exact_mod_cast ht
  have ht₁ : (1:ℚ) ≤ t := by linarith only [ht']
  have ht₀ : (0:ℚ) < t := by linarith only [ht']
  have hpow : b/(k) < 12500 := by
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega)
  have h₁ : ((10241-s:ℕ):ℚ)*2 ≤ (t:ℚ) := by
    exact_mod_cast (show (10241-s)*2 ≤ t by omega)
  have h₂ : A * (((10241-s:ℕ):ℚ)*2) * scale k t b ≤ (t:ℚ)^40000 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul ha' h₁ (by positivity) (by positivity)) (by unfold scale;positivity)) ?_
    rw [←pow_succ, scale,←pow_add]
    exact pow_le_pow_right₀ ht₁ (by omega)
  unfold cost
  let c := ((10241-s:ℕ):ℚ)
  calc
    _ = A * (c*2) * scale k t b * (x / (t:ℚ)^40005) := by
      unfold c
      generalize (x / (t:ℚ)^40005) = y
      ring
    _ ≤ (t:ℚ)^40000 * (x / (t:ℚ)^40005) := mul_le_mul_of_nonneg_right h₂ (div_nonneg (Nat.cast_nonneg x) (pow_nonneg (Nat.cast_nonneg _) _))
    _ = x / (t:ℚ)^5 := by
      rw [show 40005 = 5+40000 by rfl,pow_add,←div_div,mul_div_cancel₀ _ (by positivity)]

end Legendre.LinearSieve.Factor
