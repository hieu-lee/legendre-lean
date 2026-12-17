import Legendre.Band
import Legendre.Mertens

/-!
# A fixed power saving on the central divisor band

With k = ⌊log₂ n⌋, choose the full-window radius 2^⌊k/10000⌋.
The shell bound controls the loss by an amount linear in the depth.
For any subinterval at least half the window length, this loss costs
at most 1/425 of the Euler mass used by the two-almost-prime extraction.
-/

open Finset Legendre.Rough
namespace Legendre.Strip

/-- The multiplicative radius for a budget of x positions in the window. -/
def radius (n x : ℕ) := 2^(x * Nat.log 2 n / (n*20000))

theorem full_radius {n : ℕ} (hn : 0 < n) :
    radius n (2*n) = 2^(Nat.log 2 n / 10000) := by
  rw [radius,show n*20000=2*n*10000 by ring,Nat.mul_div_mul_left _ _ (by positivity)]

/-- The full-window radius exceeds a fixed positive power of n. -/
theorem power_radius {n : ℕ} (hn : 0 < n) (hl : 10000000000 ≤ Nat.log 2 n) :
    n < radius n (2*n) ^ 10001 := by
  rw [full_radius hn,←pow_mul]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- No integer divisor lies in this central band. -/
def separated (n x w : ℕ) : Prop :=
  ∀ d ∈ Ioc (n / radius n x) (radius n x * n), ¬d ∣ w

instance (n x w : ℕ) : Decidable (separated n x w) := by
  unfold separated
  infer_instance

def retain (n x : ℕ) (S : Finset ℕ) := S.filter (separated n x)

/-- Count every label surviving the small sieve but with an integer
divisor in (n/C,n], for C the radius at x positions. -/
theorem balanced_loss {n x : ℕ} (hn : 0 < n) (hlarge : 10000000000 ≤ Nat.log 2 n)
    (hx₀ : n ≤ x) (hx : x ≤ 2*n) :
    200 * Nat.log 2 n *
      (band n (1023*(Nat.log 2 n/4100)) (n/radius n x) n).card ≤ x := by
  let k := Nat.log 2 n
  let J := x*k/(n*20000)
  have hk : 10000000000 ≤ k := hlarge
  have hj : J*(n*20000) ≤ x*k := Nat.div_mul_le_self _ _
  have hcap : J*10000 ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*n by positivity)
    linarith only [hj,Nat.mul_le_mul_right k hx]
  have hcount : k^2 * (band n (1023*(k/4100)) (n/2^J) n).card ≤ 93*(J+1)*n :=
    stair_count (by omega) (by omega)
  change 200*k*(band n (1023*(k/4100)) (n/2^J) n).card ≤ x
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
  linarith only [hcount,hj,Nat.mul_le_mul hx₀ hk,Nat.zero_le n]

private theorem central {n x w : ℕ} (lo : n^2 < w) (hi : w ≤ n^2+2*n)
    (h : ∀ d ∈ Ioc (n/radius n x) n, ¬d ∣ w) : separated n x w := by
  let C := radius n x
  intro d hd hdv
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
  rcases le_or_gt d n with hdn | hdn
  · exact h d (mem_Ioc.mpr ⟨hl,hdn⟩) hdv
  obtain ⟨q,rfl⟩ := hdv
  apply h q _ (dvd_mul_left _ _)
  refine mem_Ioc.mpr ⟨?_,?_⟩
  · by_contra! hq
    have hh := Nat.mul_le_mul hu hq
    linarith only [lo,hh,Nat.mul_le_mul_left n (Nat.mul_div_le n C)]
  · by_contra! hq
    have hu := Nat.mul_le_mul hdn hq
    linarith only [hi,hu]

/-- The loss of labels to the central divisor band is independent of
the other conditions imposed by the sieve finding S. -/
theorem retain_loss {n x : ℕ} (hn : 0 < n) (hl : 10000000000 ≤ Nat.log 2 n)
    (hx₀ : n ≤ x) (hx : x ≤ 2*n) (S : Finset ℕ)
    (hS : S ⊆ sift (through (2^(1023*(Nat.log 2 n/4100)))) (n^2) (n^2+2*n)) :
    200 * Nat.log 2 n * (S.card-(retain n x S).card) ≤ x := by
  let U := band n (1023*(Nat.log 2 n/4100)) (n/radius n x) n
  have hsub : S ⊆ retain n x S ∪ U := by
    intro w hw
    by_cases hg : separated n x w
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,hg⟩)
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp (hS hw)).1
    have hh := mt (central lo hi (x:=x)) hg
    push Not at hh
    exact mem_union_right _ (mem_filter.mpr ⟨hS hw,hh⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr hcard)).trans
    (balanced_loss hn hl hx₀ hx)

/-- Euler-mass charge for removing the central divisor band. The
quarter- and cube-root cutoffs allow denominators 630 and 425. -/
theorem clean_loss {l b : ℕ} (hlow : 2501 ≤ l) (hpay : 101*b*l ≤ 160000000) :
    ∀ k n a x : ℕ, 1000000 ≤ k → 2^(10000*k) ≤ n → n < 2^(10001*k) →
      n^2 ≤ a → a+x ≤ n^2+2*n → n ≤ x →
      let A := (sift (through (2^(l*k))) a (a+x)).filter Squarefree
      (b:ℚ) * ((A.card:ℚ) - (retain n x A).card) ≤
        (x:ℚ)*density (through (2^(l*k))) := by
  intro k n a x hk hn hu ha hb hx
  let A := (sift (through (2^(l*k))) a (a+x)).filter Squarefree
  let t := Nat.log 2 n
  let D := density (through (2^(l*k)))
  have ht : 10000*k ≤ t := Nat.le_log_of_pow_le (by decide) hn
  have ht' : t < 10001*k := Nat.log_lt_of_lt_pow
    ((Nat.pow_pos (by decide : 0 < 2)).trans_le hn).ne' hu
  have hn0 := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  have hlarge : 10000000000 ≤ Nat.log 2 n := by unfold t at ht; omega
  have hlk : 2501*k ≤ l*k := Nat.mul_le_mul_right k hlow
  have hs : A ⊆ sift (through (2^(1023*(t/4100)))) (n^2) (n^2+2*n) := by
    intro w hw
    obtain ⟨hI,hg⟩ := mem_filter.mp (mem_filter.mp hw).1
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha.trans_lt (mem_Ioc.mp hI).1,(mem_Ioc.mp hI).2.trans hb⟩,?_⟩
    intro p hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    obtain ⟨hpos,hmax⟩ := mem_Ioc.mp hi
    exact hg p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,hmax.trans
      (Nat.pow_le_pow_right (by decide) (by omega))⟩,hp'⟩)
  have hl := retain_loss hn0 hlarge hx (by omega) A hs
  have hcount := card_le_card (show retain n x A ⊆ A from filter_subset _ _)
  have hq := Nat.cast_le (α:=ℚ) |>.mpr hl
  push_cast [Nat.cast_sub hcount] at hq
  have hd : 1 ≤ (101/80:ℚ)*((l*k:ℕ):ℚ)*D := Mertens.euler_lower (by omega)
  have hd' : 0 ≤ D := (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have he : (b:ℚ) ≤ 200*t*D := by
    have hh : (101:ℚ)*b*((l*k:ℕ):ℚ) ≤ 16000*t := by
      exact_mod_cast (show 101*b*(l*k) ≤ 16000*t by
        linarith only [Nat.mul_le_mul_right k hpay,ht])
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℚ) b),
      mul_le_mul_of_nonneg_right hh hd']
  have hc : (0:ℚ) ≤ A.card - ((retain n x A).card:ℚ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr hcount)
  change (b:ℚ)*((A.card:ℚ) - (retain n x A).card) ≤ (x:ℚ)*D
  unfold t at he
  linarith only [mul_le_mul_of_nonneg_right he hc, mul_le_mul_of_nonneg_right hq hd']

end Legendre.Strip
