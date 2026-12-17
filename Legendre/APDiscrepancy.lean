import Legendre.Dyadic
import Legendre.AggregateError
import Mathlib.Data.Nat.ModEq

/-!
# Cofactor distribution in a translated progression

Write the lifted starting point as q b = c + J. On every invertible
label m dividing J, the fractional part of (b+t)/m is the fractional
part of (c/q+t)/m shifted by ((J/m) mod q)/q. This shift depends only
on m mod q, even when b is much larger than the endpoints c and c+qx.
The completed periodic estimate costs no additional term in the level:
the elementary constraint xq ≤ 2n puts q inside the allowed range.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Reciprocal

private theorem lifted_phase {q b c : ℕ} (hq : 0 < q) (hbc : c ≤ q*b) :
    ∃ θ : ℕ → ℝ, ∀ m : ℕ, 0 < m → Nat.Coprime m q → m ∣ q*b-c → ∀ t : ℝ,
      Int.fract (((b:ℝ)+t)/m) = Int.fract (((c:ℝ)/q+t)/m+θ (m%q)) := by
  classical
  let J := q*b-c
  let f (i : ℕ) := if h : ∃ z, i*z ≡ J [MOD q] then h.choose else 0
  refine ⟨fun i => ((f i % q : ℕ):ℝ)/q,?_⟩
  intro m hm hc hd t
  obtain ⟨z,hz⟩ := hd
  have he : m*z = J := hz.symm
  have hi : ∃ w, m%q*w ≡ J [MOD q] := ⟨z,by simp only [Nat.ModEq,Nat.mod_mul_mod,he]⟩
  have hf : f (m%q)%q = z%q := by
    apply Nat.ModEq.cancel_left_of_coprime hc.symm
    rw [show f (m%q) = hi.choose by unfold f; rw [dif_pos hi]]
    simpa only [Nat.ModEq,Nat.mod_mul_mod,he] using hi.choose_spec
  have h₁ : (q:ℝ)*b=c+(m:ℝ)*z := by
    exact_mod_cast (show q*b=c+m*z by omega)
  have h₂ : (z:ℝ)=((z%q:ℕ):ℝ)+q*((z/q:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div z q).symm
  have h₃ : ((b:ℝ)+t)/m = ((c:ℝ)/q+t)/m+((z%q:ℕ):ℝ)/q+((z/q:ℕ):ℝ) := by
    rw [h₂] at h₁
    field_simp
    linarith only [h₁]
  rw [h₃,Int.fract_add_natCast,←hf]

/-- The level of distribution on a lifted progression. Only the
cofactor divisors coprime to its step are charged. -/
theorem ap_divisor_remainder_at {scale u v n k r a x q b c : ℕ} (hs : 0 < scale)
    (hm : 40 ≤ k)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x*q ≤ n^2+2*n) (hx : n ≤ x*2^r)
    (hq : 0 < q) (hc : c ≤ a) (hc' : a < c+q) (hbc : c ≤ q*b)
    (hdiv : ∀ d : ℕ, 0 < d → d ≤ 2^(2*Nat.log 2 n) → Nat.Coprime d q → d ∣ q*b-c)
    (ht : 1024*(Nat.log 2 n+2048)*(Nat.log 2 n+1)^2*scale ≤ 2^k)
    (h : boxRange (Nat.log 2 n) k r u v)
    {P : Finset ℕ} (hp : ∀ p ∈ P, 1 < p ∧ p ≤ 2^u ∧ Nat.Coprime p q)
    {w : ℕ → ℚ} (hw : ∀ p ∈ P, |w p| ≤ 1) :
    (∑ d ∈ Icc 1 (2^v) with Nat.Coprime d q, |B b x P w d ∅ - X x P w/d|) ≤
      x / (scale:ℚ) := by
  let t := Nat.log 2 n
  let D := (Icc 1 (2^v)).filter fun d => Nat.Coprime d q
  let R := ∑ d ∈ D, |B b x P w d ∅ - X x P w/d|
  have ht0 : 0 < t := by unfold boxRange at h; unfold t; omega
  have hqs : q ≤ 2^(r+1) := by
    have hx₀ : 0 < x := by
      by_contra! h
      rw [show x=0 by omega,zero_mul] at hx
      omega
    apply Nat.le_of_mul_le_mul_left _ hx₀
    rw [pow_succ,←mul_assoc]
    have := Nat.mul_le_mul_right 2 hx
    omega
  have hn₁ : 2^t ≤ n := Nat.pow_log_le_self _ hn.ne'
  have hn₂ : n+1 ≤ 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hlo : (2:ℝ)^(2*t-1) ≤ (c:ℝ)/q*q := by
    rw [div_mul_cancel₀ _ (by positivity)]
    suffices 2^(2*t-1) ≤ c by exact_mod_cast this
    have hh : q ≤ 2^(2*t-1) :=
      hqs.trans (Nat.pow_le_pow_right (by decide) (by unfold boxRange at h; unfold t; omega))
    have ht' : 2^(2*t) ≤ a := by
      rw [mul_comm 2 t,pow_mul]
      exact (Nat.pow_le_pow_left hn₁ 2).trans ha
    rw [show 2*t=2*t-1+1 by omega,pow_succ] at ht'
    omega
  have hhi : ((c:ℝ)/q+x)*q ≤ 2^(2*t+5) := by
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    suffices c+x*q ≤ 2^(2*t+5) by exact_mod_cast this
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : (t+1)*2 ≤ 2*t+5))
    rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left hn₂ 2)
    nlinarith only [hc,hb]
  have hwid : (2:ℝ)^(t-r) ≤ (c:ℝ)/q+x-(c:ℝ)/q := by
    rw [add_sub_cancel_left]
    suffices 2^(t-r) ≤ x by exact_mod_cast this
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2^r)
    rw [←pow_add,Nat.sub_add_cancel (by unfold boxRange at h; unfold t; omega : r ≤ t)]
    exact hn₁.trans hx
  obtain ⟨θ,hθ⟩ := lifted_phase hq hbc
  obtain ⟨β,hβ,hR⟩ := aggregate_discrepancy b x D P w
  have hw' : ∀ p ∈ P, |(w p:ℝ)| ≤ 1 := fun p hp => by exact_mod_cast hw p hp
  have hsum := dyadic_sum_bound θ hm ht hq hqs hlo hhi hwid h
    (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) (filter_subset _ _ : D ⊆ Icc 1 (2^v)) hw' hβ
  rw [add_sub_cancel_left] at hsum
  have he : (R:ℝ) = ∑ p ∈ P, ∑ d ∈ D, (w p:ℝ)*β d*
      (Int.fract (((c:ℝ)/q+x)/((p:ℝ)*d)+θ ((p*d)%q)) -
        Int.fract (((c:ℝ)/q)/((p:ℝ)*d)+θ ((p*d)%q))) := by
    unfold R
    rw [hR]
    refine sum_congr rfl fun p hmem => sum_congr rfl fun d hd => ?_
    obtain ⟨hp₁,hp₂,hp₃⟩ := hp p hmem
    obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
    obtain ⟨hd₃,hd₄⟩ := mem_Icc.mp hd₁
    have hm' : 0 < p*d := Nat.mul_pos (by omega) hd₃
    have hpd : p*d ≤ 2^(2*Nat.log 2 n) := by
      refine (Nat.mul_le_mul hp₂ hd₄).trans ?_
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold boxRange at h; omega)
    have hcp := hp₃.mul_left hd₂
    have hshift := hθ (p*d) hm' hcp (hdiv _ hm' hpd hcp)
    rw [←Nat.cast_mul,hshift x,show Int.fract ((b:ℝ)/(p*d:ℕ)) =
      Int.fract (((c:ℝ)/q)/(p*d:ℕ)+θ ((p*d)%q)) by simpa only [add_zero] using hshift 0]
  have he' : (R:ℝ) * (scale:ℝ) ≤ x := by
    rw [he,mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans hsum
  exact (le_div_iff₀ (by positivity : 0 < (scale:ℚ))).mpr (by exact_mod_cast he')

theorem ap_divisor_remainder_power {z u v n k r a x q b c : ℕ} (hm : 279 ≤ k)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x*q ≤ n^2+2*n) (hx : n ≤ x*2^r)
    (hq : 0 < q) (hc : c ≤ a) (hc' : a < c+q) (hbc : c ≤ q*b)
    (hdiv : ∀ d : ℕ, 0 < d → d ≤ 2^(2*Nat.log 2 n) → Nat.Coprime d q → d ∣ q*b-c)
    (ht : 2049*(Nat.log 2 n+1)^(z+4) ≤ 2^(k/3-1))
    (h : admissible (Nat.log 2 n) (k+r) u v)
    {P : Finset ℕ} (hp : ∀ p ∈ P, 1 < p ∧ p ≤ 2^u ∧ Nat.Coprime p q)
    {w : ℕ → ℚ} (hw : ∀ p ∈ P, |w p| ≤ 1) :
    (∑ d ∈ Icc 1 (2^v) with Nat.Coprime d q, |B b x P w d ∅ - X x P w/d|) ≤
      x / ((Nat.log 2 n:ℚ)^z) := by
  have ht0 : 0 < Nat.log 2 n := by unfold admissible at h; omega
  simpa only [Nat.cast_pow] using ap_divisor_remainder_at
    (by positivity : 0 < Nat.log 2 n ^ z) (by omega : 40 ≤ k/3-1) hn ha hb hx hq hc hc' hbc hdiv
    (cost_of_power hm h ht) (box_of_admissible hm h) hp hw

/-- The fifth-power saving used by the large-index schedules. -/
theorem ap_divisor_remainder {u v n k r a x q b c : ℕ} (hm : 800 ≤ k)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x*q ≤ n^2+2*n) (hx : n ≤ x*2^r)
    (hq : 0 < q) (hc : c ≤ a) (hc' : a < c+q) (hbc : c ≤ q*b)
    (hdiv : ∀ d : ℕ, 0 < d → d ≤ 2^(2*Nat.log 2 n) → Nat.Coprime d q → d ∣ q*b-c)
    (ht : Nat.log 2 n ≤ 11000*k)
    (h : admissible (Nat.log 2 n) (k+r) u v)
    {P : Finset ℕ} (hp : ∀ p ∈ P, 1 < p ∧ p ≤ 2^u ∧ Nat.Coprime p q)
    {w : ℕ → ℚ} (hw : ∀ p ∈ P, |w p| ≤ 1) :
    (∑ d ∈ Icc 1 (2^v) with Nat.Coprime d q, |B b x P w d ∅ - X x P w/d|) ≤
      x / ((Nat.log 2 n:ℚ)^5) := by
  exact ap_divisor_remainder_power (by omega) hn ha hb hx hq hc hc' hbc hdiv
    (Reciprocal.exponential hm ht) h hp hw

end Legendre.LinearSieve
