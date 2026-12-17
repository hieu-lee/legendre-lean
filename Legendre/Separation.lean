import Legendre.Band
import Legendre.Mertens
import Legendre.Repeated

/-!
# A fixed power saving on the central divisor band

With k = ⌊log₂ n⌋, choose the full-window radius 2^⌊k/42500⌋.
The shell bound controls the loss by an amount linear in the depth.
The full-window loss costs at most one thousandth of the Euler mass
used by the two-almost-prime extraction.
-/

open Finset Legendre.Rough
namespace Legendre.Strip

/-- The multiplicative radius for a budget of x positions in the window. -/
def radius (n x : ℕ) := 2^(x * Nat.log 2 n / (n*85000))

theorem full_radius {n : ℕ} (hn : 0 < n) :
    radius n (2*n) = 2^(Nat.log 2 n / 42500) := by
  rw [radius,show n*85000=2*n*42500 by ring,Nat.mul_div_mul_left _ _ (by positivity)]

/-- The full-window radius exceeds a fixed positive power of n. -/
theorem power_radius {n : ℕ} (hn : 0 < n) (hl : 10000000000 ≤ Nat.log 2 n) :
    n < radius n (2*n) ^ 42501 := by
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
    400 * Nat.log 2 n *
      (band n (16*(Nat.log 2 n/134)) (n/radius n x) n).card ≤ x := by
  let k := Nat.log 2 n
  let J := x*k/(n*85000)
  have hk : 10000000000 ≤ k := hlarge
  have hj : J*(n*85000) ≤ x*k := Nat.div_mul_le_self _ _
  have hcap : J*42500 ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*n by positivity)
    linarith only [hj,Nat.mul_le_mul_right k hx]
  have hcount : k^2 * (band n (16*(k/134)) (n/2^J) n).card ≤ 210*(J+1)*n :=
    count (by omega) (by omega) ((Nat.pow_le_pow_right (by decide)
      (show J+132*(16*(k/134)/16) ≤ k by omega)).trans (Nat.pow_log_le_self _ hn.ne'))
  change 400*k*(band n (16*(k/134)) (n/2^J) n).card ≤ x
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
    (hS : S ⊆ sift (through (2^(16*(Nat.log 2 n/134)))) (n^2) (n^2+2*n)) :
    400 * Nat.log 2 n * (S.card-(retain n x S).card) ≤ x := by
  let U := band n (16*(Nat.log 2 n/134)) (n/radius n x) n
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

open Legendre.Repeated

/-- At the P₂ level the loss of central divisors is at most one
thousandth of the full Euler mass. -/
theorem clean_loss :
    ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → 2^(10000*k) ≤ n → n < 2^(10001*k) →
      let A := clean n (2^(2858*k))
      1000 * ((A.card:ℚ) - (retain n (2*n) A).card) ≤
        (2:ℚ)*n*density (through (2^(2858*k))) := by
  refine ⟨10000000000,?_⟩
  intro k n hk hn hu
  let A := clean n (2^(2858*k))
  let t := Nat.log 2 n
  let D := density (through (2^(2858*k)))
  have ht : 10000*k ≤ t := Nat.le_log_of_pow_le (by decide) hn
  have ht' : t < 10001*k := Nat.log_lt_of_lt_pow
    ((Nat.pow_pos (by decide : 0 < 2)).trans_le hn).ne' hu
  have hn0 := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  have hlarge : 10000000000 ≤ Nat.log 2 n := hk.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans ht)
  have hs : A ⊆ sift (through (2^(16*(t/134)))) (n^2) (n^2+2*n) := by
    intro w hw
    obtain ⟨hI,hg⟩ := mem_filter.mp (mem_filter.mp hw).1
    refine mem_filter.mpr ⟨hI,?_⟩
    intro p hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    obtain ⟨hpos,hmax⟩ := mem_Ioc.mp hi
    exact hg p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,hmax.trans
      (Nat.pow_le_pow_right (by decide) (by omega))⟩,hp'⟩)
  have hl := retain_loss hn0 hlarge (by omega) (le_refl (2*n)) A hs
  have hcount := card_le_card (show retain n (2*n) A ⊆ A from filter_subset _ _)
  have hq := Nat.cast_le (α:=ℚ) |>.mpr hl
  push_cast [Nat.cast_sub hcount] at hq
  have hd : 1 ≤ (139/100:ℚ)*((2858*k:ℕ):ℚ)*D := Mertens.euler_lower (by omega)
  have hd' : 0 ≤ D := (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have he : (1000:ℚ) ≤ 400*t*D := by
    have hh : (1390:ℚ)*((2858*k:ℕ):ℚ) ≤ 400*t := by
      exact_mod_cast (show 1390*(2858*k) ≤ 400*t by omega)
    linarith only [hd,mul_le_mul_of_nonneg_right hh hd']
  have hc : (0:ℚ) ≤ A.card - ((retain n (2*n) A).card:ℚ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr hcount)
  change 1000*((A.card:ℚ) - (retain n (2*n) A).card) ≤ 2*(n:ℚ)*D
  unfold t at he
  linarith only [mul_le_mul_of_nonneg_right he hc, mul_le_mul_of_nonneg_right hq hd']

end Legendre.Strip
