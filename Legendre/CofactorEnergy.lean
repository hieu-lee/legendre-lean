import Legendre.Oscillation
import Legendre.JointSelberg
import Legendre.FactorShell

/-!
# Rough cofactor mean square

Cauchy–Schwarz in the cofactor can retain logarithmic savings because
the cofactor is rough. We use a short Selberg square as a nonnegative
majorant, and absorb its prefix discrepancy by the oscillation lemma.
-/

open Finset
namespace Legendre.Oscillation
open Density Spectral

private lemma dyadic_root_mass {k : ℕ} (hk : 0 < k) (t : ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2^k < p ∧ p ≤ 4^t) :
    (k:ℚ) * (∑ p ∈ P, (p.sqrt:ℚ)/p) ≤ 8*2^t := by
  induction t generalizing P with
  | zero =>
    have hh : P = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      apply (hP p hp).1.one_lt.not_ge
      simpa using (hP p hp).2.2
    simp [hh]
  | succ t ih =>
    let A := P.filter (· ≤ 4^t)
    let B := P.filter (fun p => ¬ p ≤ 4^t)
    have ha := ih A (fun p hp => by
      obtain ⟨hl,hu⟩ := mem_filter.mp hp
      exact ⟨(hP p hl).1,(hP p hl).2.1,hu⟩)
    have hsplit : (∑ p ∈ P, (p.sqrt:ℚ)/p) = (∑ p ∈ A, (p.sqrt:ℚ)/p) +
        ∑ p ∈ B, (p.sqrt:ℚ)/p := (sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit,mul_add]
    by_cases hB : B.Nonempty
    · have h4 (t : ℕ) : (4:ℕ)^t = 2^(2*t) := by
        rw [pow_mul]; norm_num
      let l := max k (2*t)
      have hs (p : ℕ) (hp : p ∈ B) : p.Prime ∧ 2^l < p ∧ p ≤ 2^(2*t+2) := by
        obtain ⟨hl,hu⟩ := mem_filter.mp hp
        obtain ⟨h₁,h₂,h₃⟩ := hP p hl
        rw [h4] at hu h₃
        refine ⟨h₁,?_,by simpa [Nat.mul_add] using h₃⟩
        unfold l
        rcases le_total k (2*t) with h|h
        · rw [max_eq_right h]; exact lt_of_not_ge hu
        · rw [max_eq_left h]; exact h₂
      have hl : 0 < l := lt_of_lt_of_le hk (le_max_left _ _)
      have hl' : l ≤ 2*t+2 := by
        obtain ⟨p,hp⟩ := hB
        have hh := (hs p hp).2.1.trans_le (hs p hp).2.2
        exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh).le
      have hμ := FactorShell.reciprocal hl hl' hs
      rw [le_div_iff₀ (by exact_mod_cast hl : (0:ℚ)<l),mul_comm] at hμ
      have hμ' : (k:ℚ) * (∑ p ∈ B, 1/(p:ℚ)) ≤ 4 := by
        refine le_trans (mul_le_mul_of_nonneg_right
          (show (k:ℚ) ≤ l by exact_mod_cast le_max_left k (2*t)) (by positivity)) ?_
        exact hμ.trans (by exact_mod_cast (show 2*t+2-l+2 ≤ 4 by unfold l; omega))
      have hcmp : (∑ p ∈ B, (p.sqrt:ℚ)/p) ≤ 2^(t+1) * (∑ p ∈ B, 1/(p:ℚ)) := by
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        have hpp := (hP p (mem_filter.mp hp).1).2.2
        rw [h4,pow_mul' (2:ℕ) 2 (t+1),sq] at hpp
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (Nat.sqrt_le_sqrt hpp).trans_eq (Nat.sqrt_eq _)) (Nat.cast_nonneg _)
      have hh := mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg k)
      have hh' := mul_le_mul_of_nonneg_left hμ' (show (0:ℚ) ≤ 2^(t+1) by positivity)
      rw [pow_succ] at hh hh' ⊢
      linarith only [ha,hh,hh']
    · rw [not_nonempty_iff_eq_empty.mp hB,sum_empty,mul_zero,add_zero,pow_succ]
      linarith only [ha,show (0:ℚ) ≤ 2^t by positivity]

private lemma root_mass {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2^k < p ∧ p ≤ r) :
    (k:ℚ) * (∑ p ∈ P, (p.sqrt:ℚ)/p) ≤ 16*r.sqrt := by
  let t := Nat.log 4 r
  have hr' : r ≤ 4^(t+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 4) r).le
  have h := dyadic_root_mass hk (t+1) P (fun p hp =>
    ⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.trans hr'⟩)
  have he : (2:ℕ)^t * 2^t = 4^t := by rw [← mul_pow]; norm_num
  have hl : (2:ℚ)^t ≤ r.sqrt := by
    exact_mod_cast ((Nat.sqrt_eq _).symm.le.trans
      (Nat.sqrt_le_sqrt (he.le.trans (Nat.pow_log_le_self _ hr.ne'))))
  rw [pow_succ] at h
  linarith

private lemma root_pos {p : ℕ} (hp : 0 < p) : 0 < p.sqrt :=
  Nat.pos_of_ne_zero fun he => hp.ne' (Nat.sqrt_eq_zero.mp he)

private lemma root_cap {p : ℕ} (hp : 0 < p) : p ≤ 4*p.sqrt^2 := by
  have hs := root_pos hp
  have hh : p.sqrt.succ ≤ 2*p.sqrt := by omega
  exact ((Nat.lt_succ_sqrt p).le.trans (Nat.mul_le_mul hh hh)).trans_eq (by ring)

/-- The mask read at mesh index ⌊g√m⌋. -/
def mark (w : ℕ → ℚ) (g m : ℕ) := label w (g^2*m)

private def kernel (u T g : ℕ) (w : ℕ → ℚ) (r p : ℕ) : ℚ :=
  ∑ q ∈ range (4*T^2), majorant u (q+1) *
    (mark w g (r*(q+1)) * mark w g (p*(q+1)))

private lemma kernel_symm (u T g : ℕ) (w : ℕ → ℚ) (r p : ℕ) :
    kernel u T g w r p = kernel u T g w p r := by
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (mul_comm _ _)

private lemma kernel_bound {w : ℕ → ℚ} {K : ℚ} {D : ℕ} (hw : Sparse w K D) {u T p r g : ℕ} (hg : 0 < g)
    (hu : 4 ≤ u) (hT : 0 < T) (hD : D ≤ T) (hp : 0 < p) (hpr : p ≤ r) :
    (D:ℚ)*|kernel u T g w r p| ≤
      744*K^2*T^2*(p.sqrt:ℚ)/((u:ℚ)*r.sqrt) + 31*K^2*g*D*4^u*r.sqrt*T := by
  have hr := hp.trans_le hpr
  have hr' := root_pos hr
  have h₀ : (4:ℚ) ≤ u := by exact_mod_cast hu
  have h₁ : 1 ≤ mass (2^u) := by linarith [mass_lower hu]
  have hm : 0 < mass (2^u) := by linarith
  have h₂ : (1:ℚ) / mass (2^u) ≤ 4^u :=
    (div_le_one_of_le₀ h₁ hm.le).trans (one_le_pow₀ (by norm_num))
  have h₃ : (1:ℚ) / mass (2^u) ≤ 2/u := by
    rw [div_le_div_iff₀ hm (by linarith)]
    linarith [mass_lower hu]
  have scale (m : ℕ) (h : 0 < m) : g^2*m ≤ 4*(g*m.sqrt)^2 :=
    (Nat.mul_le_mul_left _ (root_cap h)).trans_eq (by ring)
  have hlo : (g*r.sqrt)^2 ≤ g^2*r := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le' r)
  have hf := correlation hw (show (0:ℚ) ≤ 1/mass (2^u) by positivity) h₂
    (majorant_bias hu) hD (Nat.mul_pos hg (root_pos hp))
    (Nat.mul_le_mul_left g (Nat.sqrt_le_sqrt hpr)) hT (scale p hp) hlo (scale r hr)
  have hmain : (D:ℚ)*|kernel u T g w r p| ≤
      372*K^2*(1/mass (2^u))*T^2*(p.sqrt:ℚ)/r.sqrt + 31*K^2*g*D*4^u*r.sqrt*T := by
    unfold kernel mark
    simp only [Nat.mul_assoc] at hf
    refine hf.trans_eq ?_
    have hg' : 0 < (g:ℚ) := by exact_mod_cast hg
    push_cast
    congr 1
    · rw [← mul_assoc,mul_comm (g:ℚ) (r.sqrt:ℚ)]
      field_simp
    · ring
  refine hmain.trans (add_le_add_left ?_ _)
  calc
    _ ≤ 372*K^2*(2/(u:ℚ))*T^2*(p.sqrt:ℚ)/r.sqrt := by gcongr
    _ = _ := by ring

/-- Prime-weighted square mask sampled at a cofactor. -/
def profile (w : ℕ → ℚ) (g : ℕ) (P : Finset ℕ) (q : ℕ) : ℚ :=
  ∑ p ∈ P, mark w g (p*q) / p

/-- Harmonic mass of an arbitrary finite support. -/
def size (P : Finset ℕ) : ℚ := ∑ p ∈ P, 1/(p:ℚ)

private lemma row_bound {w : ℕ → ℚ} {K : ℚ} {D : ℕ} (hw : Sparse w K D) {g : ℕ} (hg : 0 < g) {u k T r : ℕ}
    (hu : 4 ≤ u) (hk : 0 < k) (hT : 0 < T) (hr : 0 < r)
    (hcut : 4^u * r.sqrt * u * k * g * D ≤ T) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2^k < p ∧ p ≤ r) {C : ℚ} (hC : 1 ≤ C) (hm : size P ≤ C) :
    (u:ℚ)*k*D * (∑ p ∈ P, |kernel u T g w r p| / p) ≤ 12000*K^2*T^2*C := by
  let A := 744*K^2*T^2/((u:ℚ)*r.sqrt)
  let B := 31*K^2*g*D*4^u*r.sqrt*T
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hD : D ≤ T := (Nat.le_mul_of_pos_left D (show 0 < 4^u*r.sqrt*u*k*g by
    have := root_pos hr
    have : 0 < u := by omega
    positivity)).trans hcut
  have hh : (D:ℚ)*(∑ p ∈ P, |kernel u T g w r p|/p) ≤
      A*(∑ p ∈ P, (p.sqrt:ℚ)/p) + B*size P := by
    rw [size,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hl := kernel_bound hw hg hu hT hD (hP p hp).1.pos (hP p hp).2.2
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)).trans_eq (by unfold A B; ring)
  rw [mul_assoc ((u:ℚ)*k) (D:ℚ)]
  refine (mul_le_mul_of_nonneg_left hh (show (0:ℚ) ≤ u*k by positivity)).trans ?_
  have h₁ : (u:ℚ)*k * (A*(∑ p ∈ P, (p.sqrt:ℚ)/p)) ≤ 11904*K^2*T^2 := by
    have hu' : 0 < (u:ℚ) := by exact_mod_cast (show 0 < u by omega)
    have hr' : 0 < (r.sqrt:ℚ) := by exact_mod_cast root_pos hr
    calc
      _ = (u:ℚ)*A*(k*(∑ p ∈ P, (p.sqrt:ℚ)/p)) := by ring
      _ ≤ (u:ℚ)*A*(16*r.sqrt) :=
        mul_le_mul_of_nonneg_left (root_mass hk hr P hP) (by positivity)
      _ = _ := by unfold A; field_simp; ring
  have h₂ : (u:ℚ)*k * (B*size P) ≤ 31*K^2*T^2*C := by
    have hcut' : (4:ℚ)^u * r.sqrt * u * k * g * D ≤ T := by exact_mod_cast hcut
    calc
      _ ≤ (u:ℚ)*k * (B*C) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm hb) (by positivity)
      _ = 31*K^2*T*C * (4^u * r.sqrt * u * (k:ℚ) * g * D) := by unfold B; ring
      _ ≤ 31*K^2*T*C * T := mul_le_mul_of_nonneg_left hcut' (by positivity)
      _ = _ := by ring
  have hx : (0:ℚ) ≤ K^2*T^2 := by positivity
  linarith only [h₁,h₂,hx,mul_le_mul_of_nonneg_left hC hx]

private lemma kernel_sum (w : ℕ → ℚ) (P : Finset ℕ) (u T g : ℕ) :
    (∑ q ∈ range (4*T^2), majorant u (q+1) * (profile w g P (q+1))^2) =
      ∑ r ∈ P, ∑ p ∈ P, kernel u T g w r p / p / r := by
  simp only [profile, sq (∑ _ ∈ _, _),sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  unfold kernel
  simp only [div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

private lemma half_triangle (w : ℕ → ℚ) (P : Finset ℕ) (u T g : ℕ) :
    (∑ r ∈ P, ∑ p ∈ P, kernel u T g w r p / p / r) ≤
      2 * ∑ r ∈ P, (∑ p ∈ P with p ≤ r, |kernel u T g w r p|/p) / r := by
  let F (r p : ℕ) : ℚ := if p ≤ r then |kernel u T g w r p|/p/r else 0
  have hf (r : ℕ) : (∑ p ∈ P, F r p) = (∑ p ∈ P with p ≤ r, |kernel u T g w r p|/p)/r := by
    unfold F
    simp only [div_eq_mul_inv,sum_mul,sum_filter,ite_mul,zero_mul]
  calc
    _ ≤ ∑ r ∈ P, ∑ p ∈ P, (F r p + F p r) := by
      refine sum_le_sum fun r _ => sum_le_sum fun p _ => ?_
      have hl := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (le_abs_self (kernel u T g w r p)) (Nat.cast_nonneg (α:=ℚ) p))
        (Nat.cast_nonneg (α:=ℚ) r)
      refine hl.trans ?_
      unfold F
      rcases le_total p r with h|h
      · rw [if_pos h]
        exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · rw [if_pos h,kernel_symm u T g w p r,div_right_comm _ (r:ℚ) (p:ℚ)]
        exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun r p => F p r),← two_mul]
      simp_rw [hf]

/-- Every rough cofactor up to 4T² is controlled at once. The spacing
condition prevents the larger multiplier from exceeding the resolution
of the cofactor sieve. -/
theorem cofactor_energy {w : ℕ → ℚ} {K : ℚ} {D : ℕ} (hw : Sparse w K D) {g : ℕ} (hg : 0 < g) {u k T : ℕ}
    (hu : 4 ≤ u) (huk : u ≤ k) (hT : 0 < T) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2^k < p ∧ 4^u*p.sqrt*u*k*g*D ≤ T)
    {C : ℚ} (hC : 1 ≤ C) (hm : size P ≤ C) :
    (u:ℚ)*k*D *
      (∑ q ∈ Rough.sift (Rough.through (2^k)) 0 (4*T^2), (profile w g P q)^2) ≤
      24000*K^2*T^2*C*size P := by
  let S := Rough.sift (Rough.through (2^k)) 0 (4*T^2)
  have hk : 0 < k := by omega
  have hmaj (q : ℕ) (hq : q ∈ S) : majorant u q = 1 := by
    have hr : ∀ p ∈ Rough.through (2^u), ¬p ∣ q := by
      intro p hp
      obtain ⟨hl,hu'⟩ := mem_filter.mp hp
      obtain ⟨hp',h₂⟩ := mem_Ioc.mp hl
      refine (mem_filter.mp hq).2 p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp',?_⟩,hu'⟩)
      exact h₂.trans (Nat.pow_le_pow_right (by decide : 0 < 2) huk)
    have hpos : 0 < mass (2^u) := lt_of_lt_of_le (by positivity) (mass_lower hu)
    rw [majorant,score_rough (Nat.one_le_pow _ _ (by decide)) hr,
      div_self (pow_ne_zero _ hpos.ne')]
  have hle : (∑ q ∈ S, (profile w g P q)^2) ≤
      ∑ q ∈ range (4*T^2), majorant u (q+1) * (profile w g P (q+1))^2 := by
    calc
      _ = ∑ q ∈ S, majorant u q * (profile w g P q)^2 := by
        exact sum_congr rfl fun q hq => by rw [hmaj q hq,one_mul]
      _ ≤ ∑ q ∈ Ioc 0 (4*T^2), majorant u q * (profile w g P q)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by
          unfold majorant; positivity
      _ = _ := by
        symm
        refine sum_nbij' (·+1) (·-1) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
          simp only [mem_range,mem_Ioc] <;> intros <;> omega
  rw [kernel_sum] at hle
  refine (mul_le_mul_of_nonneg_left (hle.trans (half_triangle w P u T g))
    (show (0:ℚ) ≤ u*k*D by positivity)).trans ?_
  rw [size,← mul_assoc,mul_sum, mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr',_,hc⟩ := hP r hr
  have hs : size {p ∈ P | p ≤ r} ≤ C := (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun _ _ _ => by positivity)).trans hm
  have h := row_bound hw hg hu hk hT hr'.pos hc {p ∈ P | p ≤ r}
    (fun p hp => by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      exact ⟨(hP p h₁).1,(hP p h₁).2.1,h₂⟩) hC hs
  convert mul_le_mul_of_nonneg_right h (show (0:ℚ) ≤ 2/(r:ℚ) by positivity) using 1 <;> ring

end Legendre.Oscillation
