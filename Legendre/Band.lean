import Legendre.HyperbolaCount

/-!
# Central divisors of rough square-window labels

Each dyadic box is counted by the two-coordinate Selberg estimate.
An integer may have several representations; passing to the image
of multiplication only decreases the count.
-/

open Finset Legendre.Rough
namespace Legendre.Strip

def band (n l L U : ℕ) :=
  (sift (through (2^l)) (n^2) (n^2+2*n)).filter (fun w => ∃ d ∈ Ioc L U, d ∣ w)

/-- Count rough labels with a divisor in one dyadic interval. The parameter
`t` may be adjusted to the available sieve depth. -/
theorem block {n l t U : ℕ} (ht : 100000 ≤ t) (hv : t ≤ 135*(l/16))
    (h₁ : 2^(132*(l/16)) ≤ U) (h₂ : U ≤ n) :
    t^2 * (band n l U (2*U)).card ≤ 210*n := by
  let R := (PairSieve.strip n U).filter (fun z =>
    ∀ p ∈ through (2^l), ¬p ∣ z.1*z.2)
  have hc : band n l U (2*U) ⊆ R.image (fun z => z.1*z.2) := by
    intro w hw
    obtain ⟨hg,d,hd,hdv⟩ := mem_filter.mp hw
    obtain ⟨q,rfl⟩ := hdv
    obtain ⟨hI,hg⟩ := mem_filter.mp hg
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
    exact mem_image.mpr ⟨⟨d,q⟩,mem_filter.mpr
      ⟨PairSieve.mem_strip.mpr ⟨hl,hu,mem_Ioc.mp hI⟩,hg⟩,rfl⟩
  refine (Nat.mul_le_mul_left _ ((card_le_card hc).trans card_image_le)).trans ?_
  refine PairSieve.convert_bound (by omega) hv
    (PairSieve.rough_box (by omega) h₁ h₂ (filter_subset _ _) ?_)
  intro z hz p hp
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have he := (mem_filter.mp hz).2 p (mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨hl,hu.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩,hp⟩)
  exact ⟨fun h => he (dvd_mul_of_dvd_left h _),fun h => he (dvd_mul_of_dvd_right h _)⟩

private theorem join (n l L H U : ℕ) :
    (band n l L U).card ≤ (band n l L H).card + (band n l H U).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro w hw
  obtain ⟨h0,d,hd,hdv⟩ := mem_filter.mp hw
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
  rcases le_or_gt d H with he|he
  · exact mem_union_left _ (mem_filter.mpr ⟨h0,d,mem_Ioc.mpr ⟨hl,he⟩,hdv⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨h0,d,mem_Ioc.mpr ⟨he,hu⟩,hdv⟩)

private theorem shells {n l t j : ℕ} (ht : 100000 ≤ t) (hv : t ≤ 135*(l/16))
    (hj : 132*(l/16) ≤ j) (J : ℕ) (hn : 2^(j+J) ≤ n) :
    t^2 * (band n l (2^j) (2^(j+J+1))).card ≤ 210*(J+1)*n := by
  induction J with
  | zero =>
    rw [add_zero,pow_succ' (2:ℕ) j,zero_add,mul_one]
    exact block ht hv (Nat.pow_le_pow_right (by decide) hj) hn
  | succ J ih =>
    have h₁ := ih ((Nat.pow_le_pow_right (by decide) (by omega)).trans hn)
    have h₂ := block (n:=n) (U:=2^(j+(J+1))) ht hv
      (Nat.pow_le_pow_right (by decide) (by omega)) hn
    rw [←pow_succ'] at h₂
    have hc := Nat.mul_le_mul_left (t^2)
      (join n l (2^j) (2^(j+J+1)) (2^(j+(J+1)+1)))
    rw [←Nat.add_assoc j J 1] at h₂ hc ⊢
    linarith only [hc,h₁,h₂]

/-- At most 210 (J+1) n / t² labels avoiding all primes through 2^l
have an integer divisor in (n/2^J,n]. No primality or squarefreeness
assumption is needed on that divisor or its cofactor. -/
theorem count {n l J t : ℕ} (ht : 100000 ≤ t) (hv : t ≤ 135*(l/16))
    (h : 2^(J+132*(l/16)) ≤ n) :
    t^2 * (band n l (n/2^J) n).card ≤ 210*(J+1)*n := by
  let j := Nat.log 2 n-J
  have hn := (Nat.pow_pos (by decide : 0 < 2)).trans_le h
  have hk := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  have he : j+J = Nat.log 2 n := by unfold j; omega
  have h₁ : 2^(j+J) ≤ n := by rw [he]; exact Nat.pow_log_le_self _ hn.ne'
  have h₂ : n < 2^(j+J+1) := by rw [he]; exact Nat.lt_pow_succ_log_self (by decide) _
  have hl : 2^j ≤ n/2^J := by
    rw [Nat.le_div_iff_mul_le (by positivity),←pow_add]
    exact h₁
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    (shells ht hv (by omega : 132*(l/16) ≤ j) J h₁)
  intro w hw
  obtain ⟨hg,d,hd,hdv⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hg,d,Ioc_subset_Ioc hl h₂.le hd,hdv⟩

end Legendre.Strip
