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
in the central band with multiplicative radius `Strip.radius n x`. -/
def separatedP2 (n x m : ℕ) (K : ℕ := 10000) : Prop :=
  Squarefree m ∧ m.primeFactorsList.length ≤ 2 ∧ n < m.minFac ^ 3 ∧
    Strip.separated n x m K

instance instDecidableRoughP2 (n x m K : ℕ) : Decidable (separatedP2 n x m K) := by
  unfold separatedP2
  infer_instance

/-- Full-window specialization, with radius 2^⌊⌊log₂ n⌋/10000⌋. -/
abbrev IsRoughP2 (n m : ℕ) : Prop := separatedP2 n (2*n) m

/-- Qualifying integers in the segment (a,a+x]. -/
def segmentGood (n a x : ℕ) := (Ioc a (a+x)).filter (fun m => separatedP2 n x m)

/-- Keep only labels coprime to the selected family of primes. -/
def segmentAvoiding (n a x : ℕ) (P : Finset ℕ) :=
  (segmentGood n a x).filter (fun m => ∀ p ∈ P, ¬p ∣ m)

/-- All qualifying integers strictly between the two squares. -/
def good (n : ℕ) (K : ℕ := 10000) :=
  (Ioo (n^2) ((n+1)^2)).filter (fun m => separatedP2 n (2*n) m K)

/-- Candidates with no prime from P dividing them. -/
def avoiding (n : ℕ) (P : Finset ℕ) := (good n).filter (fun m => ∀ p ∈ P, ¬p ∣ m)

/-- The normalized price of a prime family, in binary logarithmic units. -/
def logMass (P : Finset ℕ) : ℚ := ∑ p ∈ P, (Nat.log 2 p : ℚ)/p

/-- A common residual charge for the quarter- and cube-root cutoffs. -/
theorem cover {k n a x l d : ℕ} (seg : LinearSieve.Segment k n a x 0) (hu : n < 2^(10001*k))
    {P Q R G : Finset ℕ} (hld : 10001 ≤ l*d)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ p ∈ Q, p.Prime) (hr : ∀ p ∈ R, p.Prime)
    {A : Finset ℕ} (ha : ∀ m ∈ A, m ∈ Ioc a (a+x) ∧ Squarefree m ∧
      Strip.separated n x m ∧ ∀ p ∈ through (2^(l*k)), ¬p ∣ m)
    (qualify : ∀ m ∈ Ioc a (a+x), Squarefree m → m.primeFactorsList.length ≤ 2 →
      n < m.minFac^d → Strip.separated n x m → (∀ p ∈ P ∪ Q ∪ R, ¬p ∣ m) → m ∈ G) :
    9992*k*A.card ≤ (∑ m ∈ A, loss (l*k) (9998*k) m) +
      (∑ p ∈ P, Nat.log 2 p * (A.filter (p ∣ ·)).card) +
      (∑ p ∈ Q, Nat.log 2 p * (A.filter (p ∣ ·)).card) +
      (∑ p ∈ R, Nat.log 2 p * (A.filter (p ∣ ·)).card) +
      9992*k*G.card := by
  let charge (P : Finset ℕ) (m : ℕ) := ∑ p ∈ P.filter (· ∣ m), Nat.log 2 p
  have he (P : Finset ℕ) : (∑ m ∈ A, charge P m) = ∑ p ∈ P, Nat.log 2 p * (A.filter (p ∣ ·)).card := by
    simp only [charge,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  calc
    _ = ∑ _m ∈ A, 9992*k := by rw [sum_const,Nat.nsmul_eq_mul,mul_comm]
    _ ≤ ∑ m ∈ A, (loss (l*k) (9998*k) m + charge P m + charge Q m + charge R m +
          if m ∈ G then 9992*k else 0) := by
      apply sum_le_sum
      intro m h
      obtain ⟨hI,hs,hsep,hav⟩ := ha m h
      have hl := seg.left.trans_lt (mem_Ioc.mp hI).1
      have hh := (mem_Ioc.mp hI).2.trans seg.right
      by_cases hbad : 3 ≤ m.primeFactorsList.length
      · have hm : m ≤ 2^(20002*k) := by
          rw [show 20002*k=10001*k*2 by omega,pow_mul]
          refine hh.trans (le_trans ?_ (Nat.pow_le_pow_left (show n+1 ≤ 2^(10001*k) from hu) 2))
          rw [show (n+1)^2 = n^2+2*n+1 by ring]
          omega
        have := bad_cost (b := 9998*k) hs hav hm hbad
        omega
      by_cases hfree : ∀ p ∈ P ∪ Q ∪ R, ¬p ∣ m
      · have hmin : 2^(l*k) < m.minFac := by
          have hm : 1 < m := (Nat.one_le_pow _ _ seg.pos).trans_lt hl
          have hpr := Nat.minFac_prime hm.ne'
          by_contra! h
          exact hav _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos,h⟩,hpr⟩) (Nat.minFac_dvd m)
        have hmin' : n < m.minFac^d := by
          refine hu.trans_le (le_trans ?_ (Nat.pow_le_pow_left hmin.le d))
          rw [← pow_mul,mul_right_comm l k d]
          exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hld)
        have hg := qualify m hI hs (by omega) hmin' hsep hfree
        rw [if_pos hg]
        omega
      push Not at hfree
      obtain ⟨p,hp',hd⟩ := hfree
      have hpr : p.Prime := (mem_union.mp hp').elim
        (fun h => (mem_union.mp h).elim (hp p) (hq p)) (hr p)
      have hlow : 2^(l*k) < p := lt_of_not_ge fun h =>
        hav p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos,h⟩,hpr⟩) hd
      have hf : 9998*k-Nat.log 2 p ≤ loss (l*k) (9998*k) m := by
        rcases le_or_gt p (2^(9998*k)) with h|h
        · exact single_le_sum (f := WeightedShell.fee (9998*k)) (fun _ _ => Nat.zero_le _)
            (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlow,h⟩,hpr⟩,hd⟩)
        · rw [Nat.sub_eq_zero_of_le (Nat.le_log_of_pow_le (by decide) h.le)]
          exact Nat.zero_le _
      have hc (S : Finset ℕ) (h : p ∈ S) : Nat.log 2 p ≤ charge S m :=
        single_le_sum (f := Nat.log 2) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨h,hd⟩)
      rcases mem_union.mp hp' with h|h
      · rcases mem_union.mp h with h|h <;> have := hc _ h <;> omega
      · have := hc _ h
        omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,he,he,he,
        ← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_comm _ (9992*k)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _
        (card_le_card (fun _ h => (mem_filter.mp h).2))) _

/-- Upper cost for any chosen prime mask, logarithmically weighted.
The same discrepancy is used at both the ordinary and high cutoff. -/
theorem incidence_cost : ∀ k n a x l : ℕ, 1000000 ≤ k → 1000 ≤ l → l ≤ 4500 →
    LinearSieve.Segment k n a x 0 →
    let S := through (2^(l*k))
    let A := (sift S a (a+x)).filter Squarefree
    let M := (x:ℚ)*density S
    ∀ u s v : ℕ, ∀ r : ℚ, u ≤ 10001*k → 2 ≤ s → l*s + 320 ≤ 320*v →
    1+LinearSieve.fine_fee false s ≤ r → Reciprocal.admissible (Nat.log 2 n) k u (v*k) →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ 2^u) →
      ((∑ p ∈ P, Nat.log 2 p * (A.filter (p ∣ ·)).card : ℕ) : ℚ) ≤
        r*M*logMass P + k*M/500 := by
  have h := LinearSieve.calibrated
  intro k n a x l hk hl₀ hl₁ seg S A M u s v r hu' hs hv hprice had P hp
  have hk0 : 0 < (k:ℚ) := by exact_mod_cast (by omega : 0 < k)
  have hM : 0 ≤ M := mul_nonneg (by positivity) (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  let w (p : ℕ) := (Nat.log 2 p:ℚ)/(10001*k)
  have hw (p : ℕ) (h : p ∈ P) : |w p| ≤ 1 := by
    have hl : Nat.log 2 p ≤ 10001*k :=
      (Nat.log_mono_right (hp _ h).2).trans
        ((Nat.log_pow (by decide) _).le.trans hu')
    unfold w
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hl
  have hh := (h k n _ _ _ (by omega) seg l hl₀ hl₁).2 s v hs hv P w
    (fun p h => ⟨(hp p h).1.pos,by unfold w; positivity⟩)
    (LinearSieve.divisor_remainder (by omega) seg had (fun p h => ⟨(hp p h).1.one_lt,(hp p h).2⟩) hw)
  have he : ((∑ p ∈ P, Nat.log 2 p * (A.filter (p ∣ ·)).card : ℕ) : ℚ) =
      10001*k * ∑ p ∈ P, w p*(A.filter (p ∣ ·)).card := by
    rw [Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [Nat.cast_mul]
    unfold w
    field_simp
  have he' : (10001:ℚ)*k*(∑ p ∈ P, w p/p) = logMass P := by
    rw [mul_sum,logMass]
    refine sum_congr rfl fun p h => ?_
    have hp0 : 0 < (p:ℚ) := by exact_mod_cast (hp p h).1.pos
    unfold w
    field_simp
  rw [he]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (10001:ℚ)*k)).trans ?_
  have hmass : 0 ≤ logMass P := by unfold logMass; exact sum_nonneg (fun _ _ => by positivity)
  have haux := mul_le_mul_of_nonneg_right hprice (mul_nonneg hM hmass)
  have hm := congrArg (fun y => (1+LinearSieve.fine_fee false s)*M*y) he'
  dsimp only [A,M,S] at haux hm hM ⊢
  linarith only [hm,haux,mul_nonneg hk0.le hM]

private theorem yield_bound {x k t G : ℕ} (hk : 0 < k)
    (hu : t ≤ 10001*k)
    {A B C D E : ℕ} {M L U V : ℚ} (hm : 0 ≤ M) (hl : 0 ≤ L) (hU : 0 ≤ U) (hv : 0 ≤ V)
    (h₁ : (94835/100000:ℚ)*M ≤ A)
    (h₂ : (B:ℚ) ≤ (9998:ℚ)*k*(82579/100000)*M)
    (h₃ : (C:ℚ) ≤ (2727/1000)*M*L + k*M/500)
    (h₄ : (D:ℚ) ≤ (15234/10000)*M*U + k*M/500)
    (h₅ : (E:ℚ) ≤ (4781/1000)*M*V + k*M/500)
    (hcov : 9992*k*A ≤ B+C+D+E+9992*k*G)
    (hden : (10000:ℚ)*x ≤ 4210*t*M) :
    (x:ℚ)*(2*t-46*L-25*U-80*V) ≤ 7*(t:ℚ)^2*G := by
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have hcov' : (9992:ℚ)*k*A ≤ B+C+D+E+9992*k*G := by exact_mod_cast hcov
  have hpay : (1219:ℚ)*k*M ≤ 9992*k*G + (2727/1000)*M*L + (15234/10000)*M*U +
      (4781/1000)*M*V := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hk'.le,h₂,h₃,h₄,h₅,hcov',mul_nonneg hk'.le hm]
  have hu' : (t:ℚ) ≤ 10001*k := by exact_mod_cast hu
  have hb : (1219:ℚ)*M*(2*t-46*L-25*U-80*V) ≤ 2*9992*t*G := by
    apply le_of_mul_le_mul_left _ hk'
    linarith only [mul_le_mul_of_nonneg_left hpay (Nat.cast_nonneg (α:=ℚ) t),
      mul_le_mul_of_nonneg_right hu' (mul_nonneg hm hl),
      mul_le_mul_of_nonneg_right hu' (mul_nonneg hm hU),
      mul_le_mul_of_nonneg_right hu' (mul_nonneg hm hv),
      mul_nonneg hk'.le (mul_nonneg hm hl),mul_nonneg hk'.le (mul_nonneg hm hU),
      mul_nonneg hk'.le (mul_nonneg hm hv)]
  by_cases hpos : 0 ≤ (2:ℚ)*t-46*L-25*U-80*V
  · linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℚ) t),
      mul_le_mul_of_nonneg_right hden hpos, mul_nonneg (Nat.cast_nonneg (α:=ℚ) x) hpos]
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hpos)).trans
      (by positivity)

/-- Sufficient threshold for the binary logarithm, not the number itself. -/
def effective : ℕ := 10^10

private theorem index_pos {n : ℕ} (hn : effective ≤ Nat.log 2 n) : 0 < n := by
  by_contra! h
  have he : n = 0 := by omega
  rw [he,Nat.log_zero_right] at hn
  exact (by decide : ¬effective ≤ 0) hn

theorem radius_cap {n : ℕ} (hn : 0 < n) {R : Finset ℕ}
    (hr : ∀ p ∈ R, p.Prime ∧ Strip.radius n (2*n)*p ≤ n) :
    ∀ p ∈ R, p.Prime ∧ p ≤ 2^(Nat.log 2 n+1-Nat.log 2 n/10000) := by
  intro p h
  obtain ⟨hp,hc⟩ := hr p h
  rw [Strip.full_radius hn] at hc
  refine ⟨hp,Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2^(Nat.log 2 n/10000))⟩
  rw [←pow_add,Nat.add_sub_of_le (by omega : Nat.log 2 n/10000 ≤ Nat.log 2 n+1)]
  exact hc.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

/-- Uniform in every segment covering at least half the square window.
The excluded prime families may depend on the segment itself.
Masks of primes through n^(31/75), n^(3/4) and n/C are charged
25/2, 23 and 40 times their binary log masses respectively, where C
is the radius for the full square window. -/
theorem avoiding_segment_P2 (n a x : ℕ) (hn : effective ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    ∀ P Q R : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p^4 ≤ n^3) →
      (∀ p ∈ Q, p.Prime ∧ p^75 ≤ n^31) →
      (∀ p ∈ R, p.Prime ∧ Strip.radius n (2*n)*p ≤ n) →
      let t := (Nat.log 2 n : ℚ)
      (x:ℚ)*(2*t-46*logMass P-25*logMass Q-80*logMass R) ≤
        7*t^2*(segmentAvoiding n a x (P ∪ Q ∪ R)).card := by
  intro P Q R hp hq hr t
  have hn0 := index_pos hn
  let k := Nat.log 2 n / 10000
  have hk : 1000000 ≤ k := by unfold k; unfold effective at hn; omega
  have ht₁ : 10000*k ≤ Nat.log 2 n := by unfold k; omega
  have ht₂ : Nat.log 2 n+1 ≤ 10001*k := by unfold k; omega
  have hl : 2^(10000*k) ≤ n := Nat.pow_le_of_le_log hn0.ne' ht₁
  have hu : n < 2^(10001*k) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le (Nat.pow_le_pow_right (by decide) ht₂)
  have seg : LinearSieve.Segment k n a x 0 := ⟨hn0,ha,hb,by simpa using hx,by omega,by omega⟩
  let S := through (2^(3334*k))
  let A := LinearSieve.clipped a x (2^(3334*k))
  let T := Strip.retain n x A
  let M := (x:ℚ)*density S
  have hP (p : ℕ) (h : p ∈ P) : p.Prime ∧ p ≤ 2^(7501*k) := by
    refine ⟨(hp p h).1,(Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp ?_⟩
    refine ((hp p h).2.trans (Nat.pow_le_pow_left hu.le 3)).trans ?_
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hQ (p : ℕ) (h : p ∈ Q) : p.Prime ∧ p ≤ 2^(4135*k) := by
    refine ⟨(hq p h).1,(Nat.pow_le_pow_iff_left (by decide : 75 ≠ 0)).mp ?_⟩
    refine ((hq p h).2.trans (Nat.pow_le_pow_left hu.le 31)).trans ?_
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨h₁,h₂⟩ := weighted_labels k n a x 0 hk seg
  have hmass : (94835/100000:ℚ)*M ≤ T.card := by
    have hg : 425*((A.card:ℚ)-T.card) ≤ M := by
      simpa only [Nat.cast_ofNat] using Strip.clean_loss (l:=3334) (b:=425) (by decide)
        (by decide) k n a x (by omega) hl hu ha hb hx
    change (95071/100000:ℚ)*M ≤ A.card at h₁
    linarith only [hg,h₁]
  have hfee : ((∑ m ∈ T, loss (3334*k) (9998*k) m : ℕ):ℚ) ≤
      (9998:ℚ)*k*(82579/100000)*M := by
    refine le_trans ?_ h₂
    exact Nat.cast_le.mpr (sum_le_sum_of_subset_of_nonneg
      (show T ⊆ A from filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have hsub (W : Finset ℕ) : (∑ p ∈ W, Nat.log 2 p * (T.filter (p ∣ ·)).card) ≤
      ∑ p ∈ W, Nat.log 2 p * (A.filter (p ∣ ·)).card := by
    refine sum_le_sum fun p _ => Nat.mul_le_mul_left _ (card_le_card ?_)
    exact filter_subset_filter _ (show T ⊆ A from filter_subset _ _)
  have hc := incidence_cost k n a x 3334 hk (by decide) (by decide) seg
  have h₃ : ((∑ p ∈ P, Nat.log 2 p * (T.filter (p ∣ ·)).card : ℕ) : ℚ) ≤
      (2727/1000)*M*logMass P + k*M/500 := by
    exact le_trans (Nat.cast_le.mpr (hsub P)) (hc (7501*k) 419 4372 _ (by omega) (by decide)
      (by decide) (by decide +kernel) (Or.inl ⟨by omega,by omega⟩) P hP)
  have h₄ : ((∑ p ∈ Q, Nat.log 2 p * (T.filter (p ∣ ·)).card : ℕ) : ℚ) ≤
      (15234/10000)*M*logMass Q + k*M/500 := by
    exact le_trans (Nat.cast_le.mpr (hsub Q)) (hc (4135*k) 750 7817 _ (by omega) (by decide)
      (by decide) (by decide +kernel) (Or.inr ⟨by omega,by omega⟩) Q hQ)
  have h₅ : ((∑ p ∈ R, Nat.log 2 p * (T.filter (p ∣ ·)).card : ℕ) : ℚ) ≤
      (4781/1000)*M*logMass R + k*M/500 := by
    exact le_trans (Nat.cast_le.mpr (hsub R)) (hc (Nat.log 2 n+1-k) 239 2498 _ (by omega)
      (by decide) (by decide) (by decide +kernel) (Or.inl ⟨by omega,by omega⟩) R (radius_cap hn0 hr))
  have hS : 0 ≤ density S := (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have hM : 0 ≤ M := mul_nonneg (by positivity) hS
  have hL : 0 ≤ logMass P := by unfold logMass; exact sum_nonneg (fun _ _ => by positivity)
  have hU : 0 ≤ logMass Q := by unfold logMass; exact sum_nonneg (fun _ _ => by positivity)
  have hV : 0 ≤ logMass R := by unfold logMass; exact sum_nonneg (fun _ _ => by positivity)
  refine yield_bound (x := x) (k := k) (t := Nat.log 2 n) (by omega) (by omega)
    hM hL hU hV hmass hfee h₃ h₄ h₅ (cover (l:=3334) (d:=3) seg hu (P := P) (Q := Q) (R := R) (by decide)
      (fun p h => (hp p h).1) (fun p h => (hq p h).1) (fun p h => (hr p h).1) (A := T) ?_ ?_) ?_
  · intro m h
    obtain ⟨h0,hsep⟩ := mem_filter.mp h
    obtain ⟨hh,hs⟩ := mem_filter.mp h0
    obtain ⟨hl,hav⟩ := mem_filter.mp hh
    exact ⟨hl,hs,hsep,hav⟩
  · intro m hI hs hsize hmin hsep hfree
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hI,hs,hsize,hmin,hsep⟩,hfree⟩
  · have he : 1 ≤ (101/80:ℚ)*(3334*(k:ℚ))*density S := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        Mertens.euler_lower (k:=3334*k) (by omega)
    have ht' : (10000:ℚ)*k ≤ Nat.log 2 n := by exact_mod_cast ht₁
    dsimp only [M]
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) x),
      mul_le_mul_of_nonneg_right ht' (mul_nonneg (Nat.cast_nonneg (α:=ℚ) x) hS),
      Nat.cast_nonneg (α:=ℚ) x]

/-- In particular, both half-windows and every translate of that length
contain at least 2n/(7 floor(log₂ n)) well-separated squarefree P₂ labels. -/
theorem many_segment_P2 (n a x : ℕ) (hn : effective ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    2*x ≤ 7 * Nat.log 2 n * (segmentGood n a x).card := by
  have ht : 0 < Nat.log 2 n := lt_of_lt_of_le (by decide) hn
  have he := avoiding_segment_P2 n a x hn ha hb hx ∅ ∅ ∅ (by simp) (by simp) (by simp)
  have he' : segmentAvoiding n a x ∅ = segmentGood n a x := by simp [segmentAvoiding]
  simp only [logMass,sum_empty,mul_zero,sub_zero,he',union_empty] at he
  apply Nat.le_of_mul_le_mul_right _ ht
  have hh : x * (2 * Nat.log 2 n) ≤ 7 * (Nat.log 2 n)^2 * (segmentGood n a x).card := by
    exact_mod_cast he
  linarith only [hh]

/-- The full square-window specialization.
Three simultaneous masks reach n^(3/4), n^(31/75) and n/C respectively. -/
theorem avoiding_squarefree_P2 (n : ℕ) (hn : effective ≤ Nat.log 2 n) :
    ∀ P Q R : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p^4 ≤ n^3) →
      (∀ p ∈ Q, p.Prime ∧ p^75 ≤ n^31) →
      (∀ p ∈ R, p.Prime ∧ Strip.radius n (2*n)*p ≤ n) →
      let t := (Nat.log 2 n : ℚ)
      2*(n:ℚ)*(2*t-46*logMass P-25*logMass Q-80*logMass R) ≤
        7*t^2*(avoiding n (P ∪ Q ∪ R)).card := by
  intro P Q R hp hq hr t
  have h := avoiding_segment_P2 n (n^2) (2*n) hn le_rfl le_rfl (by omega) P Q R hp hq hr
  have he : segmentAvoiding n (n^2) (2*n) (P ∪ Q ∪ R) = avoiding n (P ∪ Q ∪ R) := by
    unfold segmentAvoiding segmentGood avoiding good
    have hi : Ioc (n^2) (n^2+2*n) = Ioo (n^2) ((n+1)^2) := by
      ext m
      rw [mem_Ioc,mem_Ioo,show (n+1)^2=n^2+2*n+1 by ring]
      omega
    rw [hi]
  simp only [Nat.cast_mul,Nat.cast_ofNat,he] at h
  exact h

/-- Every square window with floor(log₂ n) ≥ 10¹⁰ contains at least
4n/(7 floor(log₂ n)) distinct squarefree integers with at most two
prime factors, all of which satisfy p³ > n. None of these integers has
an integer divisor in the central band excluded by `Strip.separated`. -/
theorem many_squarefree_P2 (n : ℕ) (hn : effective ≤ Nat.log 2 n) :
    4*n ≤ 7 * Nat.log 2 n * (good n).card := by
  have ht : 0 < Nat.log 2 n := lt_of_lt_of_le (by decide) hn
  have he := avoiding_squarefree_P2 n hn ∅ ∅ ∅ (by simp) (by simp) (by simp)
  have ha : avoiding n ∅ = good n := by simp [avoiding]
  simp only [logMass,sum_empty,mul_zero,sub_zero,ha,union_empty] at he
  apply Nat.le_of_mul_le_mul_right _ ht
  have hh : 2 * n * (2 * Nat.log 2 n) ≤ 7 * (Nat.log 2 n)^2 * (good n).card := by exact_mod_cast he
  linarith only [hh]

/-- A freely chosen dyadic band of prime factors, of width up to
floor(log₂ n)/47 in the exponent, can be removed at the cost of at most
a factor of two in the lower bound. Below n^(31/75) the width can be
increased to floor(log₂ n)/26. -/
theorem avoiding_band_P2 (n : ℕ) (hn : effective ≤ Nat.log 2 n) :
    ∀ l u : ℕ, l ≤ u →
      4*u ≤ 3*Nat.log 2 n → (47*(u-l) ≤ Nat.log 2 n ∨
        75*u ≤ 31*Nat.log 2 n ∧ 26*(u-l) ≤ Nat.log 2 n) →
      2*n ≤ 7 * Nat.log 2 n * (avoiding n (shell l u)).card := by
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
  have hh : 2*(n:ℚ) * Nat.log 2 n ≤
      7 * (Nat.log 2 n:ℚ) * (avoiding n (shell l u)).card * Nat.log 2 n := by
    rcases hw with hw|⟨hs,hw⟩
    · have hlim : (46:ℚ)*((u:ℚ)-l+2) ≤ Nat.log 2 n := by
        rw [← Nat.cast_sub hlu]
        exact_mod_cast (show 46*(u-l+2) ≤ Nat.log 2 n by omega)
      have he := avoiding_squarefree_P2 n hn _ ∅ ∅ (hx 4 3 hu) (by simp) (by simp)
      simp only [union_empty,show logMass ∅ = 0 by simp [logMass],mul_zero,sub_zero] at he
      linarith only [he,mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α:=ℚ) n),
        mul_le_mul_of_nonneg_left hlim (Nat.cast_nonneg (α:=ℚ) n)]
    · have hlim : (25:ℚ)*((u:ℚ)-l+2) ≤ Nat.log 2 n := by
        rw [← Nat.cast_sub hlu]
        exact_mod_cast (show 25*(u-l+2) ≤ Nat.log 2 n by omega)
      have he := avoiding_squarefree_P2 n hn ∅ _ ∅ (by simp) (hx 75 31 hs) (by simp)
      simp only [empty_union,union_empty,show logMass ∅ = 0 by simp [logMass],mul_zero,sub_zero] at he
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

/-- In a composite candidate the smaller prime is below the central
band, and the other prime is above it. -/
theorem factor_pair {n m K : ℕ} (hn : 0 < n) (hi : m ∈ Ioo (n^2) ((n+1)^2))
    (hsize : m.primeFactorsList.length ≤ 2) (hsep : Strip.separated n (2*n) m K) :
    m.Prime ∨ ∃ q : ℕ, q.Prime ∧ m.minFac*q=m ∧
      Strip.radius n (2*n) K*m.minFac ≤ n ∧ Strip.radius n (2*n) K*n < q := by
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
  have hm' : 1 < m := (Nat.one_le_pow _ _ hn).trans_lt hl
  have hm0 : 0 < m := by omega
  by_cases h : m.Prime
  · exact Or.inl h
  have hp := Nat.minFac_prime hm'.ne'
  have hd := Nat.minFac_dvd m
  have hp' : m.minFac ≤ n := by
    have hs := (Nat.minFac_sq_le_self hm0 h).trans_lt hu
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hs)
  let C := Strip.radius n (2*n) K
  have hc : 0 < C := by unfold C Strip.radius; positivity
  have hsmall : C*m.minFac ≤ n := by
    by_contra! h
    exact hsep _ (mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hc).mpr (by rwa [mul_comm]),
      hp'.trans (Nat.le_mul_of_pos_left _ hc)⟩) hd
  have hmem := (Nat.mem_primeFactorsList hm0.ne').mpr ⟨hp,hd⟩
  have he := List.prod_erase hmem
  rw [Nat.prod_primeFactorsList hm0.ne'] at he
  have hlen := List.length_erase_of_mem hmem
  cases hh : m.primeFactorsList.erase m.minFac with
  | nil =>
    rw [hh,List.prod_nil,mul_one] at he
    exact (h (he ▸ hp)).elim
  | cons q l =>
    rw [hh,List.length_cons] at hlen
    have hl0 : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hh,hl0,List.prod_cons,List.prod_nil,mul_one] at he
    have hq : q ∈ m.primeFactorsList :=
      List.erase_subset (a:=m.minFac) (by rw [hh]; exact List.mem_cons_self)
    refine Or.inr ⟨q,Nat.prime_of_mem_primeFactorsList hq,he,hsmall,?_⟩
    by_contra! hq'
    exact hl.not_ge (calc
      m = m.minFac*q := he.symm
      _ ≤ m.minFac*(C*n) := Nat.mul_le_mul_left _ hq'
      _ = C*m.minFac*n := by ring
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hsmall)

/-- Full-window specialization for any allowed central radius. -/
theorem split_label {n m K : ℕ} (hn : 0 < n) (hm : m ∈ good n K) :
    m.Prime ∨ ∃ q : ℕ, q.Prime ∧ m.minFac*q=m ∧
      Strip.radius n (2*n) K*m.minFac ≤ n ∧ Strip.radius n (2*n) K*n < q := by
  obtain ⟨hi,_,hsize,_,hsep⟩ := mem_filter.mp hm
  exact factor_pair hn hi hsize hsep

end Legendre.Two
