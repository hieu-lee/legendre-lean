import Legendre.P2.Fourier.HalfStrips
import Mathlib.Analysis.Real.Pi.Bounds

/-! Reciprocal phase spacing on an affine lattice, including stride two. -/

namespace Legendre.P2.Fourier

open Finset
open Vaaler (character character_add)
noncomputable section

private def label (s r : ℝ) (i : ℕ) : ℝ := s*i+r

private def increment (s r G : ℝ) (i : ℕ) : ℝ := s*G/(label s r i * (label s r i+s))

private theorem bounds {M s r G : ℝ} (hM : 0 < M) (hs : 0 < s) (hG : 0 < G)
    {i : ℕ} (hi : M/2 < label s r i) (hj : label s r i+s ≤ M) :
    s*G/M^2 ≤ increment s r G i ∧ increment s r G i ≤ 4*s*G/M^2 := by
  have hx : 0 < label s r i := by linarith
  unfold increment
  constructor
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [sq]
    exact mul_le_mul (by linarith) hj (by positivity) hM.le
  · rw [show 4*s*G/M^2 = s*G/(M/2)^2 by ring]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [sq]
    exact mul_le_mul hi.le (by linarith) (by positivity) hx.le

private theorem separated {M s r G : ℝ} (hs : 0 < s) (hG : 0 < G)
    {i j : ℕ} (hi : 0 < label s r i) (hij : i < j) (hj : label s r j+s ≤ M) :
    (2*s^2*G/M^3)*((j : ℝ)-i) ≤ increment s r G i - increment s r G j := by
  let u := label s r i
  let v := label s r j
  change 0 < u at hi
  change v+s ≤ M at hj
  have hdiff : v-u = s*((j : ℝ)-i) := by dsimp [v, u, label]; ring
  have hj' : (i : ℝ) < j := by exact_mod_cast hij
  have huv : u < v := by linarith [mul_pos hs (sub_pos.mpr hj')]
  have hv := hi.trans huv
  have huM : u+s ≤ M := by linarith
  have hM : 0 < M := by linarith
  have h₁ : 1/M^3 ≤ 1/(u*v*(u+s)) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ, sq]
    gcongr <;> linarith
  have h₂ : 1/M^3 ≤ 1/(v*(u+s)*(v+s)) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ, sq]
    gcongr
    linarith
  calc
    _ = s*G*(v-u)*(1/M^3+1/M^3) := by rw [hdiff]; ring
    _ ≤ s*G*(v-u)*(1/(u*v*(u+s))+1/(v*(u+s)*(v+s))) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = _ := by
      change _ = s*G/(u*(u+s)) - s*G/(v*(v+s))
      field_simp
      ring

private theorem strip_cost {lam : ℝ} (hlam : 0 < lam)
    (hsmall : Real.sqrt lam < 1/10) :
    let δ := Real.sqrt lam / Real.sqrt Real.pi
    0 < δ ∧ 2*(3/2 + δ/lam + 1/(Real.pi*δ)) ≤ 2.7/Real.sqrt lam := by
  dsimp only
  let x := Real.sqrt lam
  let y := Real.sqrt Real.pi
  have hx : 0 < x := Real.sqrt_pos.2 hlam
  have hy : 0 < y := Real.sqrt_pos.2 Real.pi_pos
  have hxx : x^2 = lam := Real.sq_sqrt hlam.le
  have hyy : y^2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hyl : 7/4 < y := by
    by_contra! hh
    nlinarith [Real.pi_gt_d2, mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 7/4+y by positivity)]
  change x < 1/10 at hsmall
  refine ⟨div_pos hx hy, ?_⟩
  change 2*(3/2 + x/y/lam+1/(Real.pi*(x/y))) ≤ 2.7/x
  have he : x/y/lam = 1/(y*x) := by rw [← hxx]; field_simp
  have hf : 1/(Real.pi*(x/y)) = 1/(y*x) := by rw [← hyy]; field_simp
  rw [he, hf]
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ 1/10-x by linarith) hy.le]

/-- Reciprocal phase bound on any nonempty segment of an affine lattice in
`(M/2,M]`. Empty segments satisfy the same inequality. -/
theorem reciprocal_sum_le (p q : ℕ) (M s r G : ℝ) (hM : 0 < M) (hs : 0 < s)
    (hG : 0 < G) (hp : M/2 < s*p+r) (hq : s*q+r ≤ M) :
    ‖∑ i ∈ Ico p (q+1), character (-G/(s*i+r))‖ ≤
      5/2 + M^2/(Real.pi*s*G) + 8*Real.sqrt (G/M) := by
  let z (i : ℕ) := character (-G/(label s r i))
  let a := s*G/M^2
  let b := 4*s*G/M^2
  let lam := 2*s^2*G/M^3
  let V := Real.sqrt (G/M)
  have hz (i : ℕ) : ‖z i‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hVV : V^2 = G/M := Real.sq_sqrt (by positivity)
  have hsqrt : Real.sqrt lam = (s/M)*Real.sqrt 2*V := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hlam.le]
    dsimp only [lam]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hVV]
    field_simp
  have hrw : 1/(Real.pi*a) = M^2/(Real.pi*s*G) := by
    dsimp [a]
    field_simp
  rw [← hrw]
  change ‖∑ i ∈ Ico p (q+1), z i‖ ≤ 5/2 + 1/(Real.pi*a) + 8*V
  by_cases hpq : p ≤ q
  swap
  · rw [Ico_eq_empty_of_le (by omega : q+1 ≤ p), sum_empty, norm_zero]
    positivity
  have hr₂ : Real.sqrt 2 < 3/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hr₈ : 2.7*2*Real.sqrt 2 ≤ 8 := by
    have h : Real.sqrt 2 < 10/7 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  by_cases hlarge : 1/10 ≤ Real.sqrt lam
  · have hcard : ((Ico p (q+1)).card : ℝ) ≤ M/(2*s)+1 := by
      rw [Nat.card_Ico, Nat.cast_sub (by omega : p ≤ q+1), Nat.cast_add, Nat.cast_one]
      rw [add_sub_right_comm]
      apply add_le_add_left
      apply (le_div_iff₀ (by positivity : 0 < 2*s)).2
      nlinarith only [hp, hq]
    have hpay : M/(2*s) ≤ 8*V := by
      rw [hsqrt] at hlarge
      have h₁ : M/(2*s) ≤ 5*Real.sqrt 2*V := by
        apply (div_le_iff₀ (by positivity : 0 < 2*s)).2
        rw [show s/M*Real.sqrt 2*V = (s*Real.sqrt 2*V)/M by ring,
          le_div_iff₀ hM] at hlarge
        linarith only [show 5*Real.sqrt 2*V*(2*s) = 10*(s*Real.sqrt 2*V) by ring, hlarge]
      exact h₁.trans (by nlinarith [mul_nonneg hV.le (sub_nonneg.mpr hr₂.le)])
    calc
      _ ≤ ∑ i ∈ Ico p (q+1), ‖z i‖ := norm_sum_le _ _
      _ = ((Ico p (q+1)).card : ℝ) := by simp [hz]
      _ ≤ _ := by linarith [hcard, hpay, show 0 ≤ 1/(Real.pi*a) by positivity]
  · have hends {i : ℕ} (hi : i ∈ Ico p q) :
        M/2 < label s r i ∧ label s r i+s ≤ M := by
      obtain ⟨hip, hiq⟩ := mem_Ico.mp hi
      have hip' : (p : ℝ) ≤ i := by exact_mod_cast hip
      have hiq' : (i : ℝ)+1 ≤ q := by exact_mod_cast (show i+1 ≤ q by omega)
      dsimp [label]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hip' hs.le,
        mul_le_mul_of_nonneg_left hiq' hs.le]
    have hstep (i : ℕ) (hi : i ∈ Ico p q) : z (i+1) = z i * character (increment s r G i) := by
      have hi' : 0 < label s r i := by linarith [(hends hi).1]
      have he : label s r (i+1) = label s r i+s := by simp [label, Nat.cast_add]; ring
      dsimp only [z]
      rw [he, ← character_add]
      congr 1
      unfold increment
      field_simp
      ring
    let δ := Real.sqrt lam / Real.sqrt Real.pi
    obtain ⟨hδ, hcost⟩ := strip_cost hlam (lt_of_not_ge hlarge)
    have hsum := halfStrip_sum_le p q z (increment s r G) a b lam δ ha hb.le hlam hδ hz hstep
      (fun _ hi => bounds hM hs hG (hends hi).1 (hends hi).2)
      (fun _ hi _ hj hij => separated hs hG (by linarith [(hends hi).1]) hij (hends hj).2)
    have hr : b / Real.sqrt lam = 2*Real.sqrt 2*V := by
      rw [hsqrt]
      apply (div_eq_iff (by positivity)).2
      dsimp [b]
      rw [show 2*Real.sqrt 2*V*(s/M*Real.sqrt 2*V) =
        2*s/M*(Real.sqrt 2)^2*V^2 by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hVV]
      ring
    have hpay : (2*b)*(3/2 + δ/lam + 1/(Real.pi*δ)) ≤ 8*V := by
      calc
        _ = b*(2*(3/2 + δ/lam + 1/(Real.pi*δ))) := by ring
        _ ≤ b*(2.7/Real.sqrt lam) := mul_le_mul_of_nonneg_left hcost hb.le
        _ = 2.7*(b/Real.sqrt lam) := by ring
        _ = (2.7*2*Real.sqrt 2)*V := by rw [hr]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hr₈ hV.le
    rw [sum_Ico_succ_top hpq]
    linarith only [norm_add_le (∑ i ∈ Ico p q, z i) (z q), hz q, hsum, hpay]

end
end Legendre.P2.Fourier
