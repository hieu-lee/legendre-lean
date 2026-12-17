import Legendre.P2Weights
import Legendre.Separation

/-!
# Many squarefree two-almost-primes in every large square window

The dyadic bilinear discrepancy estimate allows the cofactor sieve to
work beyond the length of one quotient interval. The resulting signed
profile pays for every label with at least three prime factors. This
leaves primes and products of two distinct primes, both with least prime
factor greater than the two-sevenths power of the index. The
independent strip count removes all central divisors without reducing
the guaranteed number of retained labels.
-/

open Finset
namespace Legendre.Two
open Rough WeightedLabels

/-- At most two prime factors counted with multiplicity, no repeats,
all factors strictly above the two-sevenths power of n, and no integer divisor
in (n/C,C n] with C = 2^⌊⌊log₂ n⌋/42500⌋. -/
def IsRoughP2 (n m : ℕ) : Prop :=
  Squarefree m ∧ m.primeFactorsList.length ≤ 2 ∧ n^2 < m.minFac ^ 7 ∧
    Strip.separated n (2*n) m

instance instDecidableRoughP2 (n m : ℕ) : Decidable (IsRoughP2 n m) := by
  unfold IsRoughP2
  infer_instance

/-- All qualifying integers strictly between the two squares. -/
def good (n : ℕ) := (Ioo (n^2) ((n+1)^2)).filter (IsRoughP2 n)

/-- Candidates with no prime from P dividing them. -/
def avoiding (n : ℕ) (P : Finset ℕ) := (good n).filter (fun m => ∀ p ∈ P, ¬p ∣ m)

/-- The normalized price of a prime family, in binary logarithmic units. -/
def logMass (P : Finset ℕ) : ℚ := ∑ p ∈ P, (Nat.log 2 p : ℚ)/p

private theorem cover {k n : ℕ} (hn : 0 < n) (hu : n < 2^(10001*k))
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^(7501*k))
    {A : Finset ℕ} (ha : ∀ m ∈ A, n^2 < m ∧ m < (n+1)^2 ∧ Squarefree m ∧
      Strip.separated n (2*n) m ∧ ∀ p ∈ through (2^(2858*k)), ¬p ∣ m) :
    9*8678*k*A.card ≤ 9 * (∑ m ∈ A, loss (2858*k) (9560*k) m) +
      8 * (∑ p ∈ P, Nat.log 2 p * (A.filter (p ∣ ·)).card) +
      9*8678*k*(avoiding n P).card := by
  let charge (m : ℕ) := ∑ p ∈ P.filter (· ∣ m), Nat.log 2 p
  have he : (∑ m ∈ A, charge m) = ∑ p ∈ P, Nat.log 2 p * (A.filter (p ∣ ·)).card := by
    simp only [charge,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  calc
    _ = ∑ _m ∈ A, 9*8678*k := by rw [sum_const,Nat.nsmul_eq_mul,mul_comm]
    _ ≤ ∑ m ∈ A, (9 * loss (2858*k) (9560*k) m + 8 * charge m +
          if m ∈ avoiding n P then 9*8678*k else 0) := by
      apply sum_le_sum
      intro m h
      obtain ⟨hl,hh,hs,hsep,hav⟩ := ha m h
      by_cases hbad : 3 ≤ m.primeFactorsList.length
      · have hm : m ≤ 2^(20002*k) := by
          rw [show 20002*k=10001*k*2 by omega,pow_mul]
          exact hh.le.trans (Nat.pow_le_pow_left hu 2)
        have := bad_cost (b := 9560*k) hs hav hm hbad
        omega
      by_cases hfree : ∀ p ∈ P, ¬p ∣ m
      · have hmin : 2^(2858*k) < m.minFac := by
          have hm : 1 < m := (Nat.one_le_pow _ _ hn).trans_lt hl
          have hpr := Nat.minFac_prime hm.ne'
          by_contra! h
          exact hav _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos,h⟩,hpr⟩) (Nat.minFac_dvd m)
        have hmin' : n^2 < m.minFac^7 := by
          refine (Nat.pow_lt_pow_left hu (by decide : 2 ≠ 0)).trans_le
            (le_trans ?_ (Nat.pow_le_pow_left hmin.le 7))
          rw [← pow_mul,← pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have hg : m ∈ avoiding n P := mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl,hh⟩,hs,by omega,hmin',hsep⟩,hfree⟩
        rw [if_pos hg]
        omega
      push Not at hfree
      obtain ⟨p,hp',hd⟩ := hfree
      obtain ⟨hpr,hmax⟩ := hp p hp'
      have hlow : 2^(2858*k) < p := lt_of_not_ge fun h =>
        hav p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos,h⟩,hpr⟩) hd
      have hh' : p ≤ 2^(9560*k) :=
        hmax.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hf : 9560*k-Nat.log 2 p ≤ loss (2858*k) (9560*k) m := by
        exact single_le_sum (f := WeightedShell.fee (9560*k)) (fun _ _ => Nat.zero_le _)
          (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlow,hh'⟩,hpr⟩,hd⟩)
      have hc : Nat.log 2 p ≤ charge m := single_le_sum (f := Nat.log 2)
        (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hp',hd⟩)
      have ht : Nat.log 2 p ≤ 7501*k :=
        (Nat.log_mono_right hmax).trans_eq (Nat.log_pow (by decide) _)
      omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,he,
        ← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_comm _ (9*8678*k)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _
        (card_le_card (fun _ h => (mem_filter.mp h).2))) _

private theorem incidence_cost : ∃ K : ℕ, ∀ k n : ℕ, K ≤ k →
    2^(10000*k) ≤ n → Nat.log 2 n ≤ 10001*k →
    let S := through (2^(2858*k))
    let A := (sift S (n^2) (n^2+2*n)).filter Squarefree
    let M := (2:ℚ)*n*density S
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ 2^(7501*k)) →
      ((∑ p ∈ P, Nat.log 2 p * (A.filter (p ∣ ·)).card : ℕ) : ℚ) ≤
        (263/100)*M*logMass P + k*M/10 := by
  obtain ⟨K,h⟩ := LinearSieve.calibrated
  refine ⟨K+800,?_⟩
  intro k n hk hn hu S A M P hp
  have hk0 : 0 < (k:ℚ) := by exact_mod_cast (by omega : 0 < k)
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hM : 0 ≤ M := mul_nonneg (by positivity) (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  let w (p : ℕ) := (Nat.log 2 p:ℚ)/(7501*k)
  have hw (p : ℕ) (h : p ∈ P) : |w p| ≤ 1 := by
    have hl : Nat.log 2 p ≤ 7501*k :=
      (Nat.log_mono_right (hp _ h).2).trans_eq (Nat.log_pow (by decide) _)
    unfold w
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hl
  have had : Reciprocal.admissible (Nat.log 2 n) k (7501*k) (3997*k) := by
    left
    constructor <;> omega
  have hh := (h k n (by omega) hn 2858 (by decide) (by decide)).2 55 3997 (by decide) (by decide) P w
    (fun p h => ⟨(hp p h).1.pos,by unfold w; positivity⟩)
    (LinearSieve.divisor_remainder (by omega) (lt_of_lt_of_le (by positivity) hn)
      hu had (fun p h => ⟨(hp p h).1.one_lt,(hp p h).2⟩) hw)
  have he : ((∑ p ∈ P, Nat.log 2 p * (A.filter (p ∣ ·)).card : ℕ) : ℚ) =
      7501*k * ∑ p ∈ P, w p*(A.filter (p ∣ ·)).card := by
    rw [Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [Nat.cast_mul]
    unfold w
    field_simp
  have he' : (7501:ℚ)*k*(∑ p ∈ P, w p/p) = logMass P := by
    rw [mul_sum,logMass]
    refine sum_congr rfl fun p h => ?_
    have hp0 : 0 < (p:ℚ) := by exact_mod_cast (hp p h).1.pos
    unfold w
    field_simp
  rw [he]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (7501:ℚ)*k)).trans ?_
  have hprice : 1+LinearSieve.fee false 55 ≤ (263/100:ℚ) := by decide +kernel
  have hmass : 0 ≤ logMass P := by unfold logMass; exact sum_nonneg (fun _ _ => by positivity)
  have haux := mul_le_mul_of_nonneg_right hprice (mul_nonneg hM hmass)
  have hm := congrArg (fun y => (1+LinearSieve.fee false 55)*M*y) he'
  dsimp only [A,M,S] at haux hm hM ⊢
  linarith only [hm,haux,mul_nonneg hk0.le hM]

private theorem yield_bound {n k t G : ℕ} (hk : 0 < k)
    (hu : t ≤ 10001*k)
    {A B C : ℕ} {M L : ℚ} (hm : 0 ≤ M) (hl : 0 ≤ L)
    (h₁ : (962/1000:ℚ)*M ≤ A)
    (h₂ : (B:ℚ) ≤ (9560:ℚ)*k*(337/400)*M)
    (h₃ : (C:ℚ) ≤ (263/100)*M*L + k*M/10)
    (hcov : 9*8678*k*A ≤ 9*B + 8*C + 9*8678*k*G)
    (hden : (10000:ℚ)*n ≤ 1987*t*M) :
    (n:ℚ)*(t-80*L) ≤ 6*(t:ℚ)^2*G := by
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have hcov' : (9:ℚ)*8678*k*A ≤ 9*B + 8*C + 9*8678*k*G := by exact_mod_cast hcov
  have hpay : (293:ℚ)*k*M ≤ 8678*k*G + (526/225)*M*L := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hk'.le,h₂,h₃,hcov',mul_nonneg hk'.le hm]
  have hu' : (t:ℚ) ≤ 10001*k := by exact_mod_cast hu
  have hb : (293:ℚ)*M*(t-80*L) ≤ 8678*t*G := by
    apply le_of_mul_le_mul_left _ hk'
    linarith only [mul_le_mul_of_nonneg_left hpay (Nat.cast_nonneg (α:=ℚ) t),
      mul_le_mul_of_nonneg_right hu' (mul_nonneg hm hl),
      mul_nonneg hk'.le (mul_nonneg hm hl)]
  by_cases hpos : 0 ≤ (t:ℚ)-80*L
  · linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℚ) t),
      mul_le_mul_of_nonneg_right hden hpos, mul_nonneg (Nat.cast_nonneg (α:=ℚ) n) hpos]
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hpos)).trans
      (by positivity)

/-- A family of forbidden prime factors may depend on the window itself.
The same numerical bound applies to all families at once, with a penalty
of 80 times their binary log mass. -/
theorem avoiding_squarefree_P2 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p^4 ≤ n^3) →
      let t := (Nat.log 2 n : ℚ)
      (n:ℚ)*(t-80*logMass P) ≤ 6*t^2*(avoiding n P).card := by
  obtain ⟨K,h⟩ := weighted_labels
  obtain ⟨J,g⟩ := incidence_cost
  obtain ⟨R,f⟩ := Strip.clean_loss
  refine ⟨2^(10000*(K+J+R+1000000000)),?_⟩
  intro n hn P hp t
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  let k := Nat.log 2 n / 10000
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hk : K+J+R+1000000000 ≤ k := by unfold k; omega
  have ht₁ : 10000*k ≤ Nat.log 2 n := by unfold k; omega
  have ht₂ : Nat.log 2 n+1 ≤ 10001*k := by unfold k; omega
  have hl : 2^(10000*k) ≤ n := Nat.pow_le_of_le_log hn0.ne' ht₁
  have hu : n < 2^(10001*k) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le (Nat.pow_le_pow_right (by decide) ht₂)
  let S := through (2^(2858*k))
  let A := Repeated.clean n (2^(2858*k))
  let T := Strip.retain n (2*n) A
  let M := (2:ℚ)*n*density S
  have hP (p : ℕ) (h : p ∈ P) : p.Prime ∧ p ≤ 2^(7501*k) := by
    refine ⟨(hp p h).1,(Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp ?_⟩
    refine ((hp p h).2.trans (Nat.pow_le_pow_left hu.le 3)).trans ?_
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨h₁,h₂⟩ := h k n (by omega) hl hu
  have hmass : (962/1000:ℚ)*M ≤ T.card := by
    have hg : 1000*((A.card:ℚ)-T.card) ≤ M := f k n (by omega) hl hu
    change (963/1000:ℚ)*M ≤ A.card at h₁
    linarith only [hg,h₁]
  have hfee : ((∑ m ∈ T, loss (2858*k) (9560*k) m : ℕ):ℚ) ≤
      (9560:ℚ)*k*(337/400)*M := by
    refine le_trans ?_ h₂
    exact Nat.cast_le.mpr (sum_le_sum_of_subset_of_nonneg
      (show T ⊆ A from filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have h₃ : ((∑ p ∈ P, Nat.log 2 p * (T.filter (p ∣ ·)).card : ℕ) : ℚ) ≤
      (263/100)*M*logMass P + k*M/10 := by
    refine le_trans ?_ (g k n (by omega) hl (by omega) P hP)
    apply Nat.cast_le.mpr
    refine sum_le_sum fun p _ => Nat.mul_le_mul_left _ (card_le_card ?_)
    exact filter_subset_filter _ (show T ⊆ A from filter_subset _ _)
  have hS : 0 ≤ density S := (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have hM : 0 ≤ M := mul_nonneg (by positivity) hS
  have hL : 0 ≤ logMass P := by unfold logMass; exact sum_nonneg (fun _ _ => by positivity)
  refine yield_bound (n := n) (k := k) (t := Nat.log 2 n) (by omega) (by omega)
    hM hL hmass hfee h₃ (cover hn0 hu hP (A := T) ?_) ?_
  · intro m h
    obtain ⟨h0,hsep⟩ := mem_filter.mp h
    obtain ⟨hh,hs⟩ := mem_filter.mp h0
    obtain ⟨hl,hav⟩ := mem_filter.mp hh
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hl
    exact ⟨hl,by rw [show (n+1)^2=n^2+2*n+1 by ring]; omega,hs,hsep,hav⟩
  · have he : 1 ≤ (139/100:ℚ)*(2858*(k:ℚ))*density S := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        Mertens.euler_lower (by omega : 1000000000 ≤ 2858*k)
    have ht' : (10000:ℚ)*k ≤ Nat.log 2 n := by exact_mod_cast ht₁
    dsimp only [M]
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) n),
      mul_le_mul_of_nonneg_right ht' (mul_nonneg (Nat.cast_nonneg (α:=ℚ) n) hS),
      Nat.cast_nonneg (α:=ℚ) n]

/-- Every sufficiently large square window contains at least
n/(6 floor(log₂ n)) distinct squarefree integers with at most two
prime factors, all of which satisfy p⁷ > n². None of these integers has
an integer divisor in the central band excluded by `Strip.separated`. -/
theorem many_squarefree_P2 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ≤ 6 * Nat.log 2 n * (good n).card := by
  obtain ⟨N,h⟩ := avoiding_squarefree_P2
  refine ⟨N+2,?_⟩
  intro n hn
  have ht : 0 < Nat.log 2 n := Nat.log_pos (by decide) (by omega)
  have he := h n (by omega) ∅ (by simp)
  have ha : avoiding n ∅ = good n := by simp [avoiding]
  simp only [logMass,sum_empty,mul_zero,sub_zero,ha] at he
  apply Nat.le_of_mul_le_mul_right _ ht
  have hh : n * Nat.log 2 n ≤ 6 * (Nat.log 2 n)^2 * (good n).card := by exact_mod_cast he
  exact hh.trans_eq (by ring)

/-- A freely chosen dyadic band of prime factors, of width up to
floor(log₂ n)/162 in the exponent, can be removed at the cost of at most
a factor of two in the lower bound. The upper endpoint may reach n^(3/4). -/
theorem avoiding_band_P2 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ l u : ℕ, l ≤ u →
      4*u ≤ 3*Nat.log 2 n → 162*(u-l) ≤ Nat.log 2 n →
      n ≤ 12 * Nat.log 2 n * (avoiding n (shell l u)).card := by
  obtain ⟨N,h⟩ := avoiding_squarefree_P2
  refine ⟨N+2^26000,?_⟩
  intro n hn l u hlu hu hw
  have hn' : 2^26000 ≤ n := (Nat.le_add_left _ _).trans hn
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn'
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hn'
  have hp (p : ℕ) (h : p ∈ shell l u) : p.Prime ∧ 2^l < p ∧ p ≤ 2^u :=
    ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩
  have hmass : 160*logMass (shell l u) ≤ Nat.log 2 n := by
    have hlim : 160*(u-l+2) ≤ Nat.log 2 n := by omega
    have hlim' : (160:ℚ)*((u:ℚ)-l+2) ≤ Nat.log 2 n := by
      rw [← Nat.cast_sub hlu]
      exact_mod_cast hlim
    unfold logMass
    linarith only [FactorShell.log_mass hlu hp,hlim']
  have he := h n ((Nat.le_add_right _ _).trans hn) (shell l u) (by
    intro p h
    obtain ⟨hpr,_,hpu⟩ := hp p h
    refine ⟨hpr, (Nat.pow_le_pow_left hpu 4).trans ?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn0.ne') 3)
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < Nat.log 2 n)
  have hh : (n:ℚ) * Nat.log 2 n ≤
      12 * (Nat.log 2 n:ℚ) * (avoiding n (shell l u)).card * Nat.log 2 n := by
    linarith only [he,mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α:=ℚ) n)]
  exact_mod_cast hh

/-- A direct strict-interval consequence of the quantitative result. -/
theorem eventual_squarefree_P2 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ IsRoughP2 n m := by
  obtain ⟨N,h⟩ := many_squarefree_P2
  refine ⟨N+1,?_⟩
  intro n hn
  have hc : 0 < (good n).card := by
    by_contra! he
    have hh := h n (by omega)
    rw [show (good n).card = 0 by omega,mul_zero] at hh
    omega
  obtain ⟨m,hm⟩ := card_pos.mp hc
  obtain ⟨hI,hg⟩ := mem_filter.mp hm
  exact ⟨m,(mem_Ioo.mp hI).1,(mem_Ioo.mp hI).2,hg⟩

end Legendre.Two
