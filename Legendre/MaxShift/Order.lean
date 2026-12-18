import Legendre.MaxShift.Far
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

def loCut (A P : ℝ) (k m : ℕ) : ℤ := center A k m-(tangentRadius P m:ℤ)
def hiCut (A P : ℝ) (k m : ℕ) : ℤ := center A k m+(tangentRadius P m:ℤ)
def before (A P : ℝ) (k m u : ℕ) : Prop := m=0 ∨ (u:ℤ) < loCut A P k m
def nearPred (A P : ℝ) (k m u : ℕ) : Prop := loCut A P k m ≤ (u:ℤ) ∧ (u:ℤ) ≤ hiCut A P k m

lemma strip_order {A P : ℝ} {k m R : ℕ} (hA : 0 < A) (hP : 0 < P) (hk : 0 < k)
    (hm : 0 < m) (hmR : m+1 ≤ R) (hspace : 144*(R:ℝ)^3*(P^5300+1)^2 ≤ A*k) :
    hiCut A P k (m+1) < loCut A P k m := by
  let T := P^5300
  let c (j : ℕ) := Real.sqrt (A/j)*Real.sqrt k
  have ht : 0 < T := by dsimp [T]; positivity
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmr : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hR : (m:ℝ)+1 ≤ R := by exact_mod_cast hmR
  have hR' : 0 < (R:ℝ) := by linarith
  have hc (j : ℕ) (hj : 0 < j) : 0 < c j := by
    have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    dsimp [c]; positivity
  have hcs (j : ℕ) (hj : 0 < j) : (j:ℝ)*(c j)^2 = A*k := by
    have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
    dsimp [c]; rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]; field_simp
  let x := c m
  let y := c (m+1)
  have hx : 0 < x := hc m hm
  have hy : 0 < y := hc (m+1) (by omega)
  have hr : ((m:ℝ)+1)*y^2 = (m:ℝ)*x^2 := by
    trans A*k
    · simpa only [Nat.cast_succ] using hcs (m+1) (by omega)
    · exact (hcs m hm).symm
  have hxy : y ≤ x := by
    by_contra! h
    have := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hx.le (by decide : 2 ≠ 0)) hm'
    nlinarith only [this,hr,sq_nonneg y]
  have hx2 : x ≤ 2*y := by
    by_contra! h
    have := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h (by positivity : 0 ≤ 2*y) (by decide : 2 ≠ 0)) hm'
    nlinarith only [this,hr,mul_nonneg (sub_nonneg.mpr hmr) (sq_nonneg y),sq_nonneg y]
  have hlarge : 12*R*(T+1) ≤ y := by
    by_contra! h
    have h₁ := pow_lt_pow_left₀ h hy.le (by decide : 2 ≠ 0)
    have h₂ := mul_lt_mul_of_pos_left h₁ (by positivity : 0 < (m:ℝ)+1)
    have h₃ := mul_le_mul_of_nonneg_right hR (sq_nonneg (12*(R:ℝ)*(T+1)))
    change 144*(R:ℝ)^3*(T+1)^2 ≤ A*k at hspace
    nlinarith only [hspace,h₂,h₃,hr,hcs m hm]
  have hsharp : y ≤ 3*m*(x-y) := by
    apply le_of_mul_le_mul_right ?_ hy
    nlinarith only [hr,mul_nonneg (mul_nonneg hm'.le (sub_nonneg.mpr hxy)) (sub_nonneg.mpr hx2)]
  have hsep : 4*(T+1) ≤ x-y := by
    apply le_of_mul_le_mul_left ?_ (show 0 < 3*(m:ℝ) by positivity)
    nlinarith only [hsharp,hlarge,mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ R by linarith) (show 0 ≤ T+1 by positivity)]
  have hw (j : ℕ) (hj : 0 < j) : (tangentRadius P j:ℝ) ≤ T :=
    (Nat.floor_le (show 0 ≤ T/(j:ℝ) by positivity)).trans (div_le_self ht.le (by exact_mod_cast hj))
  have hF : (center A k (m+1):ℝ) ≤ y := Int.floor_le y
  have hF' : x < (center A k m:ℝ)+1 := Int.lt_floor_add_one x
  unfold hiCut loCut
  exact_mod_cast (show (center A k (m+1):ℝ)+(tangentRadius P (m+1):ℝ) <
      (center A k m:ℝ)-(tangentRadius P m:ℝ) by linarith only [hsep,hF,hF',hw m hm,hw (m+1) (by omega),ht])

lemma not_before_last {A P : ℝ} {U R u k : ℕ} (hA : 0 < A) (hR : 0 < R) (hu : U ≤ u)
    (hmax : A*k ≤ (R:ℝ)*U^2) : ¬before A P k R u := by
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  let c := Real.sqrt (A/R)*Real.sqrt k
  have hcs : (R:ℝ)*c^2 = A*k := by
    dsimp [c]; rw [mul_pow,Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp
  have hc : c ≤ (U:ℝ) := by
    by_contra! hh
    exact (not_lt_of_ge hmax) (hcs ▸ mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hh (Nat.cast_nonneg _) (by decide : 2 ≠ 0)) hr)
  have hf : (center A k R:ℝ) ≤ c := Int.floor_le c
  have ht : center A k R ≤ (u:ℤ) := by exact_mod_cast hf.trans (hc.trans (Nat.cast_le.mpr hu))
  unfold before loCut
  omega

open scoped Classical in
private theorem split_point {A P : ℝ} {k m u : ℕ} (w : ℂ)
    (horder : m≠0 → hiCut A P k (m+1) < loCut A P k m) :
    (if before A P k m u then w else 0) = (if nearPred A P k (m+1) u then w else 0)+
      (if farPred A P k m u then w else 0)+(if before A P k (m+1) u then w else 0) := by
  classical
  have hcd : loCut A P k (m+1) ≤ hiCut A P k (m+1) := by unfold loCut hiCut; omega
  by_cases hb : before A P k m u
  · by_cases hn : before A P k (m+1) u
    · have hlt : (u:ℤ) < loCut A P k (m+1) := hn.resolve_left (by omega)
      have hn' : ¬ nearPred A P k (m+1) u := fun h => (not_le_of_gt hlt) h.1
      have hf' : ¬ farPred A P k m u := fun h => (not_lt_of_ge ((hlt.le).trans hcd)) h.1
      simp [hb,hn,hn',hf']
    · have hle : loCut A P k (m+1) ≤ (u:ℤ) := le_of_not_gt (fun h => hn (Or.inr h))
      by_cases hp : nearPred A P k (m+1) u
      · have hf' : ¬ farPred A P k m u := fun h => (not_lt_of_ge hp.2) h.1
        simp [hb,hn,hp,hf']
      · have hh : hiCut A P k (m+1) < (u:ℤ) := lt_of_not_ge (fun h => hp ⟨hle,h⟩)
        have hf : farPred A P k m u := ⟨hh,hb⟩
        simp [hb,hn,hp,hf]
  · have hm : m≠0 := fun h => hb (Or.inl h)
    have hle : loCut A P k m ≤ (u:ℤ) := le_of_not_gt (fun h => hb (Or.inr h))
    have hhi := (horder hm).trans_le hle
    have hn' : ¬nearPred A P k (m+1) u := fun h => (not_le_of_gt hhi) h.2
    have hf' : ¬farPred A P k m u := fun h => hb h.2
    have hn : ¬before A P k (m+1) u := fun h =>
      (not_lt_of_ge (hcd.trans hhi.le)) (h.resolve_left (by omega))
    simp [hb,hn',hf',hn]

open scoped Classical in
theorem point_partition {A P : ℝ} {k R u : ℕ} (w : ℂ)
    (ho : ∀ m < R, m≠0 → hiCut A P k (m+1) < loCut A P k m)
    (hno : ¬before A P k R u) :
    w = ∑ m ∈ range R, ((if nearPred A P k (m+1) u then w else 0)+(if farPred A P k m u then w else 0)) := by
  classical
  have hi (r : ℕ) (hr : r ≤ R) : w = (∑ m ∈ range r, ((if nearPred A P k (m+1) u then w else 0)+
    (if farPred A P k m u then w else 0)))+(if before A P k r u then w else 0) := by
    induction r with
    | zero => simp [before]
    | succ r ih =>
      rw [sum_range_succ,add_assoc,←split_point w (ho r (by omega))]
      exact ih (by omega)
  simpa only [ite_eq_right hno,add_zero] using hi R le_rfl

end
end Legendre.SquareShift
