import Legendre.Dyadic

/-!
A rectangular discrepancy estimate for arbitrary bounded separated masks
survives a diagonal restriction at no cost and a triangular restriction
at one factor per bit. No Fourier-analytic or probabilistic input is needed.
-/

open Finset
namespace Legendre.PrimeTransfer

variable {A B : Type*}

def Box (P : Finset A) (D : Finset B) (E : ℝ) (F : A → B → ℝ) : Prop :=
  ∀ (a : A → ℝ) (b : B → ℝ), (∀ i ∈ P, |a i| ≤ 1) → (∀ j ∈ D, |b j| ≤ 1) →
    |∑ i ∈ P, ∑ j ∈ D, a i * b j * F i j| ≤ E

namespace Box
variable {P : Finset A} {D : Finset B} {E : ℝ} {F : A → B → ℝ}

theorem swap (h : Box P D E F) : Box D P E (fun j i => F i j) := by
  intro b a hb ha
  rw [sum_comm]
  simpa only [mul_comm (b _) (a _)] using h a b ha hb

private theorem bisect (h : Box P D E F) (s : A → Prop) (t : B → Prop)
    [DecidablePred s] [DecidablePred t] :
    Box P D E (fun i j => if s i ↔ t j then F i j else 0) := by
  intro a b ha hb
  let c i := if s i then a i else -a i
  let d j := if t j then b j else -b j
  have hc : ∀ i ∈ P, |c i| ≤ 1 := by
    intro i hi
    unfold c
    split <;> simpa only [abs_neg] using ha i hi
  have hd : ∀ j ∈ D, |d j| ≤ 1 := by
    intro j hj
    unfold d
    split <;> simpa only [abs_neg] using hb j hj
  have he : (∑ i ∈ P, ∑ j ∈ D, a i*b j*(if s i ↔ t j then F i j else 0)) =
      ((∑ i ∈ P, ∑ j ∈ D, a i*b j*F i j) + (∑ i ∈ P, ∑ j ∈ D, c i*d j*F i j))/2 := by
    rw [←sum_add_distrib, Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [←sum_add_distrib, Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    by_cases hi : s i <;> by_cases hj : t j <;> simp [c,d,hi,hj]
  rw [he, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), div_le_iff₀ (by norm_num)]
  exact (abs_add_le _ _).trans ((add_le_add (h a b ha hb) (h c d hc hd)).trans_eq (by ring))

theorem diagonal (h : Box P D E F) (u : A → ℕ) (v : B → ℕ) :
    Box P D E (fun i j => if u i = v j then F i j else 0) := by
  classical
  have hs (S : Finset ℕ) :
      Box P D E (fun i j => if ∀ x ∈ S, u i = x ↔ v j = x then F i j else 0) := by
    induction S using Finset.induction_on with
    | empty => simpa using h
    | @insert x S _ ih =>
      simpa only [Finset.forall_mem_insert, ite_and] using
        ih.bisect (fun i => u i = x) (fun j => v j = x)
  intro a b ha hb
  refine Eq.trans_le (congrArg abs ?_) (hs (P.image u) a b ha hb)
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
  have hi' : (∀ x ∈ P.image u, u i = x ↔ v j = x) ↔ u i = v j :=
    ⟨fun H => ((H _ (mem_image_of_mem u hi)).mp rfl).symm, fun e _ _ => by rw [e]⟩
  simp only [hi']

/-- The mask bound loses only the bit length of the left rank, even
if the right rank is arbitrarily large. -/
theorem triangle (h : Box P D E F) (u : A → ℕ) (v : B → ℕ) {l : ℕ}
    (hu : ∀ i ∈ P, u i < 2^l) :
    Box P D (((l:ℝ)+1)*E) (fun i j => if u i ≤ v j then F i j else 0) := by
  induction l generalizing u v with
  | zero =>
    intro a b ha hb
    simp only [Nat.cast_zero,zero_add,one_mul]
    refine Eq.trans_le (congrArg abs ?_) (h a b ha hb)
    refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
    rw [ite_eq_left (show u i ≤ v j from (Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (by simpa using hu i hi))) ▸ Nat.zero_le _)]
  | succ l ih =>
    intro a b ha hb
    let s i := u i/2
    let t j := v j/2
    have hu' : ∀ i ∈ P, s i < 2^l := by
      intro i hi
      have := hu i hi
      rw [pow_succ] at this
      unfold s
      omega
    let c i := if u i%2 = 1 then a i else 0
    let d j := if v j%2 = 0 then b j else 0
    have hc : ∀ i ∈ P, |c i| ≤ 1 := by
      intro i hi
      unfold c
      split
      · exact ha i hi
      · norm_num
    have hd : ∀ j ∈ D, |d j| ≤ 1 := by
      intro j hj
      unfold d
      split
      · exact hb j hj
      · norm_num
    have he : (∑ i ∈ P, ∑ j ∈ D, a i*b j*(if u i ≤ v j then F i j else 0)) =
        (∑ i ∈ P, ∑ j ∈ D, a i*b j*(if s i ≤ t j then F i j else 0)) -
          ∑ i ∈ P, ∑ j ∈ D, c i*d j*(if s i = t j then F i j else 0) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold c d s t
      split_ifs <;> first | omega | ring
    rw [he, Nat.cast_succ]
    exact (abs_sub _ _).trans ((add_le_add (ih s t hu' a b ha hb)
      (h.diagonal s t c d hc hd)).trans_eq (by ring))

end Box
end Legendre.PrimeTransfer
