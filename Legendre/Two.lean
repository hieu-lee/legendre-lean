import Legendre.P2Weights
import Legendre.Separation

/-!
# Many squarefree two-almost-primes in every large square window

The dyadic bilinear discrepancy estimate allows the cofactor sieve to
work beyond the length of one quotient interval. The resulting signed
profile pays for every label with at least three prime factors. This
leaves primes and products of two distinct primes, both with least prime
factor greater than the cube root of the index. The
independent strip count removes all central divisors without reducing
the guaranteed number of retained labels.
-/

open Finset
namespace Legendre.Two
open Rough WeightedLabels

/-- At most two prime factors counted with multiplicity, no repeats,
all factors strictly above the cube root of n, and no integer divisor
in (n/C,C n] with C = 2^⌊⌊log₂ n⌋/10000⌋. -/
def IsRoughP2 (n m : ℕ) : Prop :=
  Squarefree m ∧ m.primeFactorsList.length ≤ 2 ∧ n < m.minFac ^ 3 ∧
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
    {P Q : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^(7501*k))
    (hq : ∀ p ∈ Q, p.Prime ∧ p ≤ 2^(3847*k))
    {A : Finset ℕ} (ha : ∀ m ∈ A, n^2 < m ∧ m < (n+1)^2 ∧ Squarefree m ∧
      Strip.separated n (2*n) m ∧ ∀ p ∈ through (2^(3334*k)), ¬p ∣ m) :
    120*8108*k*A.card ≤ 120 * (∑ m ∈ A, loss (3334*k) (9370*k) m) +
      100 * (∑ p ∈ P, Nat.log 2 p * (A.filter (p ∣ ·)).card) +
      81 * (∑ p ∈ Q, Nat.log 2 p * (A.filter (p ∣ ·)).card) +
      120*8108*k*(avoiding n (P ∪ Q)).card := by
  let charge (P : Finset ℕ) (m : ℕ) := ∑ p ∈ P.filter (· ∣ m), Nat.log 2 p
  have he (P : Finset ℕ) : (∑ m ∈ A, charge P m) = ∑ p ∈ P, Nat.log 2 p * (A.filter (p ∣ ·)).card := by
    simp only [charge,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  calc
    _ = ∑ _m ∈ A, 120*8108*k := by rw [sum_const,Nat.nsmul_eq_mul,mul_comm]
    _ ≤ ∑ m ∈ A, (120 * loss (3334*k) (9370*k) m + 100 * charge P m + 81 * charge Q m +
          if m ∈ avoiding n (P ∪ Q) then 120*8108*k else 0) := by
      apply sum_le_sum
      intro m h
      obtain ⟨hl,hh,hs,hsep,hav⟩ := ha m h
      by_cases hbad : 3 ≤ m.primeFactorsList.length
      · have hm : m ≤ 2^(20002*k) := by
          rw [show 20002*k=10001*k*2 by omega,pow_mul]
          exact hh.le.trans (Nat.pow_le_pow_left hu 2)
        have := bad_cost (b := 9370*k) hs hav hm hbad
        omega
      by_cases hfree : ∀ p ∈ P ∪ Q, ¬p ∣ m
      · have hmin : 2^(3334*k) < m.minFac := by
          have hm : 1 < m := (Nat.one_le_pow _ _ hn).trans_lt hl
          have hpr := Nat.minFac_prime hm.ne'
          by_contra! h
          exact hav _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos,h⟩,hpr⟩) (Nat.minFac_dvd m)
        have hmin' : n < m.minFac^3 := by
          refine hu.trans_le (le_trans ?_ (Nat.pow_le_pow_left hmin.le 3))
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have hg : m ∈ avoiding n (P ∪ Q) := mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl,hh⟩,hs,by omega,hmin',hsep⟩,hfree⟩
        rw [if_pos hg]
        omega
      push Not at hfree
      obtain ⟨p,hp',hd⟩ := hfree
      have hpr : p.Prime := (mem_union.mp hp').elim (fun h => (hp p h).1) (fun h => (hq p h).1)
      have hmax : p ≤ 2^(7501*k) := (mem_union.mp hp').elim (fun h => (hp p h).2)
        (fun h => (hq p h).2.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      have hlow : 2^(3334*k) < p := lt_of_not_ge fun h =>
        hav p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos,h⟩,hpr⟩) hd
      have hh' : p ≤ 2^(9370*k) :=
        hmax.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hf : 9370*k-Nat.log 2 p ≤ loss (3334*k) (9370*k) m := by
        exact single_le_sum (f := WeightedShell.fee (9370*k)) (fun _ _ => Nat.zero_le _)
          (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlow,hh'⟩,hpr⟩,hd⟩)
      have hc (S : Finset ℕ) (h : p ∈ S) : Nat.log 2 p ≤ charge S m :=
        single_le_sum (f := Nat.log 2) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨h,hd⟩)
      rcases mem_union.mp hp' with h|h
      · have ht : Nat.log 2 p ≤ 7501*k :=
          (Nat.log_mono_right hmax).trans_eq (Nat.log_pow (by decide) _)
        have := hc _ h
        omega
      · have ht : Nat.log 2 p ≤ 3847*k :=
          (Nat.log_mono_right (hq p h).2).trans_eq (Nat.log_pow (by decide) _)
        have := hc _ h
        omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,he,he,
        ← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_comm _ (120*8108*k)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _
        (card_le_card (fun _ h => (mem_filter.mp h).2))) _

private theorem incidence_cost : ∀ k n : ℕ, 1000000 ≤ k →
    2^(10000*k) ≤ n → Nat.log 2 n ≤ 10001*k →
    let S := through (2^(3334*k))
    let A := (sift S (n^2) (n^2+2*n)).filter Squarefree
    let M := (2:ℚ)*n*density S
    ∀ u s v : ℕ, ∀ r : ℚ, u ≤ 7501 → 2 ≤ s → 3334*s + 80 ≤ 80*v →
    1+LinearSieve.fee false s ≤ r → Reciprocal.admissible (Nat.log 2 n) k (u*k) (v*k) →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ 2^(u*k)) →
      ((∑ p ∈ P, Nat.log 2 p * (A.filter (p ∣ ·)).card : ℕ) : ℚ) ≤
        r*M*logMass P + k*M/10 := by
  have h := LinearSieve.calibrated
  intro k n hk hn hu S A M u s v r hu' hs hv hprice had P hp
  have hk0 : 0 < (k:ℚ) := by exact_mod_cast (by omega : 0 < k)
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hM : 0 ≤ M := mul_nonneg (by positivity) (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  let w (p : ℕ) := (Nat.log 2 p:ℚ)/(7501*k)
  have hw (p : ℕ) (h : p ∈ P) : |w p| ≤ 1 := by
    have hl : Nat.log 2 p ≤ 7501*k :=
      (Nat.log_mono_right (hp _ h).2).trans
        ((Nat.log_pow (by decide) _).le.trans (Nat.mul_le_mul_right _ hu'))
    unfold w
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hl
  have hh := (h k n (by omega) hn 3334 (by decide) (by decide)).2 s v hs hv P w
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
  have hmass : 0 ≤ logMass P := by unfold logMass; exact sum_nonneg (fun _ _ => by positivity)
  have haux := mul_le_mul_of_nonneg_right hprice (mul_nonneg hM hmass)
  have hm := congrArg (fun y => (1+LinearSieve.fee false s)*M*y) he'
  dsimp only [A,M,S] at haux hm hM ⊢
  linarith only [hm,haux,mul_nonneg hk0.le hM]

private theorem yield_bound {n k t G : ℕ} (hk : 0 < k)
    (hu : t ≤ 10001*k)
    {A B C D : ℕ} {M L U : ℚ} (hm : 0 ≤ M) (hl : 0 ≤ L) (hU : 0 ≤ U)
    (h₁ : (91162/100000:ℚ)*M ≤ A)
    (h₂ : (B:ℚ) ≤ (9370:ℚ)*k*(73767/100000)*M)
    (h₃ : (C:ℚ) ≤ (276/100)*M*L + k*M/10)
    (h₄ : (D:ℚ) ≤ (149/100)*M*U + k*M/10)
    (hcov : 120*8108*k*A ≤ 120*B + 100*C + 81*D + 120*8108*k*G)
    (hden : (10000:ℚ)*n ≤ 2318*t*M) :
    (n:ℚ)*(t-48*L-21*U) ≤ 4*(t:ℚ)^2*G := by
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have hcov' : (120:ℚ)*8108*k*A ≤ 120*B + 100*C + 81*D + 120*8108*k*G := by exact_mod_cast hcov
  have hpay : (1917/4:ℚ)*k*M ≤ 8108*k*G + (23/10)*M*L + (4023/4000)*M*U := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hk'.le,h₂,h₃,h₄,hcov',mul_nonneg hk'.le hm]
  have hu' : (t:ℚ) ≤ 10001*k := by exact_mod_cast hu
  have hb : (1917/4:ℚ)*M*(t-48*L-21*U) ≤ 8108*t*G := by
    apply le_of_mul_le_mul_left _ hk'
    linarith only [mul_le_mul_of_nonneg_left hpay (Nat.cast_nonneg (α:=ℚ) t),
      mul_le_mul_of_nonneg_right hu' (mul_nonneg hm hl),
      mul_le_mul_of_nonneg_right hu' (mul_nonneg hm hU),
      mul_nonneg hk'.le (mul_nonneg hm hl),mul_nonneg hk'.le (mul_nonneg hm hU)]
  by_cases hpos : 0 ≤ (t:ℚ)-48*L-21*U
  · linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℚ) t),
      mul_le_mul_of_nonneg_right hden hpos, mul_nonneg (Nat.cast_nonneg (α:=ℚ) n) hpos]
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hpos)).trans
      (by positivity)

/-- Sufficient threshold for the binary logarithm, not the number itself. -/
def effective : ℕ := 10^10

private theorem index_pos {n : ℕ} (hn : effective ≤ Nat.log 2 n) : 0 < n := by
  by_contra! h
  have he : n = 0 := by omega
  rw [he,Nat.log_zero_right] at hn
  exact (by decide : ¬effective ≤ 0) hn

/-- The excluded prime families may depend on the window itself.
The charge falls from 48 to 21 times the binary log mass for primes
up to n^(5/13), where more cofactor depth is available. -/
theorem avoiding_squarefree_P2 (n : ℕ) (hn : effective ≤ Nat.log 2 n) :
    ∀ P Q : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p^4 ≤ n^3) →
      (∀ p ∈ Q, p.Prime ∧ p^13 ≤ n^5) →
      let t := (Nat.log 2 n : ℚ)
      (n:ℚ)*(t-48*logMass P-21*logMass Q) ≤ 4*t^2*(avoiding n (P ∪ Q)).card := by
  intro P Q hp hq t
  have hn0 := index_pos hn
  let k := Nat.log 2 n / 10000
  have hk : 1000000 ≤ k := by unfold k; unfold effective at hn; omega
  have ht₁ : 10000*k ≤ Nat.log 2 n := by unfold k; omega
  have ht₂ : Nat.log 2 n+1 ≤ 10001*k := by unfold k; omega
  have hl : 2^(10000*k) ≤ n := Nat.pow_le_of_le_log hn0.ne' ht₁
  have hu : n < 2^(10001*k) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le (Nat.pow_le_pow_right (by decide) ht₂)
  let S := through (2^(3334*k))
  let A := Repeated.clean n (2^(3334*k))
  let T := Strip.retain n (2*n) A
  let M := (2:ℚ)*n*density S
  have hP (p : ℕ) (h : p ∈ P) : p.Prime ∧ p ≤ 2^(7501*k) := by
    refine ⟨(hp p h).1,(Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp ?_⟩
    refine ((hp p h).2.trans (Nat.pow_le_pow_left hu.le 3)).trans ?_
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hQ (p : ℕ) (h : p ∈ Q) : p.Prime ∧ p ≤ 2^(3847*k) := by
    refine ⟨(hq p h).1,(Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp ?_⟩
    refine ((hq p h).2.trans (Nat.pow_le_pow_left hu.le 5)).trans ?_
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨h₁,h₂⟩ := weighted_labels k n hk hl hu
  have hmass : (91162/100000:ℚ)*M ≤ T.card := by
    have hg : 425*((A.card:ℚ)-T.card) ≤ M := Strip.clean_loss k n (by omega) hl hu
    change (91398/100000:ℚ)*M ≤ A.card at h₁
    linarith only [hg,h₁]
  have hfee : ((∑ m ∈ T, loss (3334*k) (9370*k) m : ℕ):ℚ) ≤
      (9370:ℚ)*k*(73767/100000)*M := by
    refine le_trans ?_ h₂
    exact Nat.cast_le.mpr (sum_le_sum_of_subset_of_nonneg
      (show T ⊆ A from filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have hsub (W : Finset ℕ) : (∑ p ∈ W, Nat.log 2 p * (T.filter (p ∣ ·)).card) ≤
      ∑ p ∈ W, Nat.log 2 p * (A.filter (p ∣ ·)).card := by
    refine sum_le_sum fun p _ => Nat.mul_le_mul_left _ (card_le_card ?_)
    exact filter_subset_filter _ (show T ⊆ A from filter_subset _ _)
  have hc := incidence_cost k n hk hl (by omega)
  have h₃ : ((∑ p ∈ P, Nat.log 2 p * (T.filter (p ∣ ·)).card : ℕ) : ℚ) ≤
      (276/100)*M*logMass P + k*M/10 := by
    exact le_trans (Nat.cast_le.mpr (hsub P)) (hc 7501 104 4370 _ (by decide) (by decide)
      (by decide) (by decide +kernel) (Or.inl ⟨by omega,by omega⟩) P hP)
  have h₄ : ((∑ p ∈ Q, Nat.log 2 p * (T.filter (p ∣ ·)).card : ℕ) : ℚ) ≤
      (149/100)*M*logMass Q + k*M/10 := by
    exact le_trans (Nat.cast_le.mpr (hsub Q)) (hc 3847 193 8075 _ (by decide) (by decide)
      (by decide) (by decide +kernel) (Or.inr ⟨by omega,by omega⟩) Q hQ)
  have hS : 0 ≤ density S := (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have hM : 0 ≤ M := mul_nonneg (by positivity) hS
  have hL : 0 ≤ logMass P := by unfold logMass; exact sum_nonneg (fun _ _ => by positivity)
  have hU : 0 ≤ logMass Q := by unfold logMass; exact sum_nonneg (fun _ _ => by positivity)
  refine yield_bound (n := n) (k := k) (t := Nat.log 2 n) (by omega) (by omega)
    hM hL hU hmass hfee h₃ h₄ (cover hn0 hu hP hQ (A := T) ?_) ?_
  · intro m h
    obtain ⟨h0,hsep⟩ := mem_filter.mp h
    obtain ⟨hh,hs⟩ := mem_filter.mp h0
    obtain ⟨hl,hav⟩ := mem_filter.mp hh
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hl
    exact ⟨hl,by rw [show (n+1)^2=n^2+2*n+1 by ring]; omega,hs,hsep,hav⟩
  · have he : 1 ≤ (139/100:ℚ)*(3334*(k:ℚ))*density S := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        Mertens.euler_lower (by omega : 800000000 ≤ 3334*k)
    have ht' : (10000:ℚ)*k ≤ Nat.log 2 n := by exact_mod_cast ht₁
    dsimp only [M]
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) n),
      mul_le_mul_of_nonneg_right ht' (mul_nonneg (Nat.cast_nonneg (α:=ℚ) n) hS),
      Nat.cast_nonneg (α:=ℚ) n]

/-- Every square window with floor(log₂ n) ≥ 10¹⁰ contains at least
n/(4 floor(log₂ n)) distinct squarefree integers with at most two
prime factors, all of which satisfy p³ > n. None of these integers has
an integer divisor in the central band excluded by `Strip.separated`. -/
theorem many_squarefree_P2 (n : ℕ) (hn : effective ≤ Nat.log 2 n) :
    n ≤ 4 * Nat.log 2 n * (good n).card := by
  have ht : 0 < Nat.log 2 n := lt_of_lt_of_le (by decide) hn
  have he := avoiding_squarefree_P2 n hn ∅ ∅ (by simp) (by simp)
  have ha : avoiding n ∅ = good n := by simp [avoiding]
  simp only [logMass,sum_empty,mul_zero,sub_zero,ha,union_empty] at he
  apply Nat.le_of_mul_le_mul_right _ ht
  have hh : n * Nat.log 2 n ≤ 4 * (Nat.log 2 n)^2 * (good n).card := by exact_mod_cast he
  exact hh.trans_eq (by ring)

/-- A freely chosen dyadic band of prime factors, of width up to
floor(log₂ n)/97 in the exponent, can be removed at the cost of at most
a factor of two in the lower bound. Below n^(5/13) the width can be
increased to floor(log₂ n)/43. -/
theorem avoiding_band_P2 (n : ℕ) (hn : effective ≤ Nat.log 2 n) :
    ∀ l u : ℕ, l ≤ u →
      4*u ≤ 3*Nat.log 2 n → (97*(u-l) ≤ Nat.log 2 n ∨
        13*u ≤ 5*Nat.log 2 n ∧ 43*(u-l) ≤ Nat.log 2 n) →
      n ≤ 8 * Nat.log 2 n * (avoiding n (shell l u)).card := by
  intro l u hlu hu hw
  have hn0 := index_pos hn
  have ht : 50000 ≤ Nat.log 2 n := le_trans (by decide) hn
  have hp (p : ℕ) (h : p ∈ shell l u) : p.Prime ∧ 2^l < p ∧ p ≤ 2^u :=
    ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩
  have hmass : logMass (shell l u) ≤ (u:ℚ)-l+2 := by
    unfold logMass
    linarith only [FactorShell.log_mass hlu hp]
  have hx (b c : ℕ) (hb : b*u ≤ c*Nat.log 2 n) :
      ∀ p ∈ shell l u, p.Prime ∧ p^b ≤ n^c := by
    intro p h
    obtain ⟨hpr,_,hpu⟩ := hp p h
    refine ⟨hpr, (Nat.pow_le_pow_left hpu b).trans ?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn0.ne') c)
    rw [← pow_mul,← pow_mul,mul_comm u,mul_comm (Nat.log 2 n)]
    exact Nat.pow_le_pow_right (by decide) hb
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < Nat.log 2 n)
  have hh : (n:ℚ) * Nat.log 2 n ≤
      8 * (Nat.log 2 n:ℚ) * (avoiding n (shell l u)).card * Nat.log 2 n := by
    rcases hw with hw|⟨hs,hw⟩
    · have hlim : (96:ℚ)*((u:ℚ)-l+2) ≤ Nat.log 2 n := by
        rw [← Nat.cast_sub hlu]
        exact_mod_cast (show 96*(u-l+2) ≤ Nat.log 2 n by omega)
      have he := avoiding_squarefree_P2 n hn _ ∅ (hx 4 3 hu) (by simp)
      simp only [union_empty,show logMass ∅ = 0 by simp [logMass],mul_zero,sub_zero] at he
      linarith only [he,mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α:=ℚ) n),
        mul_le_mul_of_nonneg_left hlim (Nat.cast_nonneg (α:=ℚ) n)]
    · have hlim : (42:ℚ)*((u:ℚ)-l+2) ≤ Nat.log 2 n := by
        rw [← Nat.cast_sub hlu]
        exact_mod_cast (show 42*(u-l+2) ≤ Nat.log 2 n by omega)
      have he := avoiding_squarefree_P2 n hn ∅ _ (by simp) (hx 13 5 hs)
      simp only [empty_union,show logMass ∅ = 0 by simp [logMass],mul_zero,sub_zero] at he
      linarith only [he,mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α:=ℚ) n),
        mul_le_mul_of_nonneg_left hlim (Nat.cast_nonneg (α:=ℚ) n)]
  exact_mod_cast hh

/-- A direct strict-interval consequence of the quantitative result. -/
theorem eventual_squarefree_P2 (n : ℕ) (hn : effective ≤ Nat.log 2 n) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ IsRoughP2 n m := by
  have hn0 := index_pos hn
  have hc : 0 < (good n).card := by
    by_contra! he
    have hh := many_squarefree_P2 n hn
    rw [show (good n).card = 0 by omega,mul_zero] at hh
    omega
  obtain ⟨m,hm⟩ := card_pos.mp hc
  obtain ⟨hI,hg⟩ := mem_filter.mp hm
  exact ⟨m,(mem_Ioo.mp hI).1,(mem_Ioo.mp hI).2,hg⟩

end Legendre.Two
