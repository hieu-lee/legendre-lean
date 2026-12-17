import Legendre.StairWindow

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

private theorem labeled {n l U : ℕ} :
    ∃ R : Finset (Σ _ : ℕ, ℕ), R ⊆ PairSieve.strip n U ∧
      (∀ z ∈ R, ∀ p ∈ through (2^l), ¬p ∣ z.1 ∧ ¬p ∣ z.2) ∧
      (band n l U (2*U)).card ≤ R.card := by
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
  refine ⟨R,filter_subset _ _,?_,(card_le_card hc).trans card_image_le⟩
  intro z hz p hp
  have he := (mem_filter.mp hz).2 p hp
  exact ⟨fun h => he (dvd_mul_of_dvd_left h _),fun h => he (dvd_mul_of_dvd_right h _)⟩

/-- With both coordinates sieved to depth 1023r, the staircase
uses overlapping rectangles whose cutoff products are at most 2^(1024r). -/
theorem stair_block {r t n U : ℕ} (hr : 1024 ≤ r) (ht : t ≤ 4102*r)
    (hn : 2^(4100*r) ≤ n) (hu : 2^(2047*r) ≤ U) (hu' : U ≤ n) :
    t^2 * (band n (1023*r) U (2*U)).card ≤ 93*n := by
  obtain ⟨R,hs,hR,hc⟩ := labeled (n:=n) (l:=1023*r) (U:=U)
  exact (Nat.mul_le_mul_left _ hc).trans (PairSieve.staircase_box hr ht hn hu hu' hs hR)

/-- Count rough labels with a divisor in one dyadic interval. The parameter
`t` may be adjusted to the available sieve depth. -/
theorem block {n l t U : ℕ} (ht : 100000 ≤ t) (hv : t ≤ 135*(l/16))
    (h₁ : 2^(132*(l/16)) ≤ U) (h₂ : U ≤ n) :
    t^2 * (band n l U (2*U)).card ≤ 210*n := by
  obtain ⟨R,hs,hR,hc⟩ := labeled (n:=n) (l:=l) (U:=U)
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  refine PairSieve.convert_bound (by omega) hv
    (PairSieve.rough_box (by omega) (h₁.trans h₂)
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans h₁) h₂ hs ?_)
  intro z hz p hp
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  exact hR z hz p (mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨hl,hu.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩,hp⟩)

private theorem join (n l L H U : ℕ) :
    (band n l L U).card ≤ (band n l L H).card + (band n l H U).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro w hw
  obtain ⟨h0,d,hd,hdv⟩ := mem_filter.mp hw
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
  rcases le_or_gt d H with he|he
  · exact mem_union_left _ (mem_filter.mpr ⟨h0,d,mem_Ioc.mpr ⟨hl,he⟩,hdv⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨h0,d,mem_Ioc.mpr ⟨he,hu⟩,hdv⟩)

private theorem shells {n l t j c : ℕ}
    (h : ∀ U, 2^j ≤ U → U ≤ n → t^2*(band n l U (2*U)).card ≤ c*n)
    (J : ℕ) (hn : 2^(j+J) ≤ n) :
    t^2 * (band n l (2^j) (2^(j+J+1))).card ≤ c*(J+1)*n := by
  induction J with
  | zero =>
    rw [add_zero,pow_succ' (2:ℕ) j,zero_add,mul_one]
    exact h _ le_rfl hn
  | succ J ih =>
    have h₁ := ih ((Nat.pow_le_pow_right (by decide) (by omega)).trans hn)
    have h₂ := h (2^(j+(J+1)))
      (Nat.pow_le_pow_right (by decide) (by omega)) hn
    rw [←pow_succ'] at h₂
    have hc := Nat.mul_le_mul_left (t^2)
      (join n l (2^j) (2^(j+J+1)) (2^(j+(J+1)+1)))
    rw [←Nat.add_assoc j J 1] at h₂ hc ⊢
    linarith only [hc,h₁,h₂]

private theorem summed {n l t J c : ℕ}
    (hn : 0 < n) (hJ : J ≤ Nat.log 2 n)
    (h : ∀ U, 2^(Nat.log 2 n-J) ≤ U → U ≤ n → t^2*(band n l U (2*U)).card ≤ c*n) :
    t^2 * (band n l (n/2^J) n).card ≤ c*(J+1)*n := by
  let j := Nat.log 2 n-J
  have he : j+J = Nat.log 2 n := by unfold j; omega
  have h₁ : 2^(j+J) ≤ n := by rw [he]; exact Nat.pow_log_le_self _ hn.ne'
  have h₂ : n < 2^(j+J+1) := by rw [he]; exact Nat.lt_pow_succ_log_self (by decide) _
  have hl : 2^j ≤ n/2^J := by
    rw [Nat.le_div_iff_mul_le (by positivity),←pow_add]
    exact h₁
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    (shells h J h₁)
  intro w hw
  obtain ⟨hg,d,hd,hdv⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hg,d,Ioc_subset_Ioc hl h₂.le hd,hdv⟩

/-- At most 210 (J+1) n / t² labels avoiding all primes through 2^l
have an integer divisor in (n/2^J,n]. No primality or squarefreeness
assumption is needed on that divisor or its cofactor. -/
theorem count {n l J t : ℕ} (ht : 100000 ≤ t) (hv : t ≤ 135*(l/16))
    (h : 2^(J+132*(l/16)) ≤ n) :
    t^2 * (band n l (n/2^J) n).card ≤ 210*(J+1)*n := by
  have hn := (Nat.pow_pos (by decide : 0 < 2)).trans_le h
  have hk := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  refine summed hn (by omega) fun U hu hu' => block ht hv ?_ hu'
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hu

/-- At the deeper P₂ mask, staircase weights reduce the coefficient to 93. -/
theorem stair_count {n J : ℕ} (ht : 16000000 ≤ Nat.log 2 n)
    (hJ : 2*J ≤ Nat.log 2 n) :
    (Nat.log 2 n)^2 * (band n (1023*(Nat.log 2 n/4100)) (n/2^J) n).card ≤
      93*(J+1)*n := by
  let r := Nat.log 2 n/4100
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at ht)
  have h₁ : 2^(4100*r) ≤ n := Nat.pow_le_of_le_log hn.ne' (by unfold r; omega)
  refine summed hn (by omega) fun U hu hu' => stair_block (r:=r)
    (by unfold r; omega) (by unfold r; omega) h₁ ?_ hu'
  exact (Nat.pow_le_pow_right (by decide) (by unfold r; omega)).trans hu

end Legendre.Strip
