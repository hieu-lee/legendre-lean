import Legendre.SliceCost
import Legendre.CleanShort
import Legendre.WeightedLabels

/-!
# Squarefree three-almost-primes in short subintervals of every large square window

We use a dyadic version of Richert's logarithmic weights. Compare Campbell,
*On the Existence of Integers with at Most 3 Prime Factors Between Every Pair
of Consecutive Squares*, arXiv:2603.10356. No estimate from that paper is
assumed. We combine the project's finite translated sieve and its joint
second-layer estimate with an integral charge on each prime incidence.
The same sifted labels occur in all fourteen precision levels.
-/

namespace Legendre.Richert
set_option exponentiation.threshold 1024
open Finset Rough Repeated WeightedShell WeightedLabels PrecisionSieve

private theorem weighted_total {k : ℕ} (hk : 100000 ≤ k) {A : Finset ℕ}
    {M : ℚ} (hM : 0 < M) (hc : ∀ j p : ℕ, j ≤ 13 → p.Prime →
      p ≤ 2^((80-5*j)*k) → ((A.filter (p ∣ ·)).card : ℚ) ≤
        (1+4*(51/100:ℚ)^j)*M/p) :
    ((∑ m ∈ A, loss (10*k) (80*k) m : ℕ) : ℚ) ≤ (80:ℚ)*k*(317/250)*M := by
  let u := fun p : ℕ => ((A.filter (p ∣ ·)).card : ℚ)*p/M
  have hp : ∀ p ∈ shell (10*k) (80*k), p.Prime ∧ 2^(10*k) < p ∧ p ≤ 2^(80*k) := by
    intro p h
    obtain ⟨hl,hu⟩ := mem_filter.mp h
    exact ⟨hu,mem_Ioc.mp hl⟩
  have hu : ∀ p ∈ shell (10*k) (80*k), ∀ j : ℕ, j ≤ 13 → p ≤ 2^((80-5*j)*k) →
      u p ≤ 1 + 4*(51/100:ℚ)^j := by
    intro p h j hj hq
    have hpp : 0 < (p:ℚ) := by exact_mod_cast (hp p h).1.pos
    exact (div_le_iff₀ hM).mpr ((le_div_iff₀ hpp).mp (hc j p hj (hp p h).1 hq))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (weighted_budget hk hp hu) hM.le)
  rw [incidence, Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro p h
  have hpp : 0 < (p:ℚ) := by exact_mod_cast (hp p h).1.pos
  dsimp only [u]
  rw [Nat.cast_mul]
  field_simp

private theorem extract {k : ℕ} (hk : 100000 ≤ k) {A : Finset ℕ}
    {M : ℚ} (hM : 0 < M) (ha : (9989/10000:ℚ)*M ≤ A.card)
    (hc : ∀ j p : ℕ, j ≤ 13 → p.Prime → p ≤ 2^((80-5*j)*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤ (1+4*(51/100:ℚ)^j)*M/p)
    {R : ℕ} (hR : 25*R ≤ 5456*k)
    (h : ∀ m ∈ A, Squarefree m ∧ (∀ p ∈ through (2^(10*k)), ¬p ∣ m) ∧ m ≤ 2^R) :
    M ≤ 500 * ((A.filter (fun m => m.primeFactorsList.length ≤ 3)).card : ℚ) := by
  let B := A.filter (fun m => ¬m.primeFactorsList.length ≤ 3)
  have hb : 2544*k*B.card ≤ 25 * ∑ m ∈ A, loss (10*k) (80*k) m := by
    calc
      _ = ∑ _m ∈ B, 2544*k := by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
      _ ≤ ∑ m ∈ B, 25 * loss (10*k) (80*k) m := by
        apply sum_le_sum
        intro m hm
        obtain ⟨hA,hbad⟩ := mem_filter.mp hm
        obtain ⟨hs,hav,hmax⟩ := h m hA
        have := bad_cost (b := 80*k) (r := 4) hs hav hmax (by omega)
        omega
      _ ≤ ∑ m ∈ A, 25 * loss (10*k) (80*k) m :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
      _ = _ := by rw [mul_sum]
  have hb' : (2544:ℚ)*k*B.card ≤ 25 * ((∑ m ∈ A, loss (10*k) (80*k) m : ℕ) : ℚ) := by exact_mod_cast hb
  have hb'' : (2544:ℚ)*B.card ≤ 25*80*(317/250)*M := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast (by omega : 0 < k) : 0 < (k:ℚ))
    linarith only [hb',weighted_total hk hM hc]
  have he : ((A.filter (fun m => m.primeFactorsList.length ≤ 3)).card : ℚ) + B.card = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) (fun m => m.primeFactorsList.length ≤ 3)
  linarith only [he,hM,ha,hb'']



/-- The arithmetic target, independent of all sieve parameters. -/
def IsRoughP3 (n m : ℕ) : Prop :=
  Squarefree m ∧ m.primeFactorsList.length ≤ 3 ∧ n < m.minFac ^ 11

instance instDecidableRoughP3 (n m : ℕ) : Decidable (IsRoughP3 n m) := by
  unfold IsRoughP3
  infer_instance

/-- All qualifying integers in (a,a+x]. -/
def good (n a x : ℕ) := (Ioc a (a+x)).filter (IsRoughP3 n)

private def threshold (H : ℕ) := 2^(2*(H+109*(100000+1000*(H+109))))

private theorem scales {H n x : ℕ} (hn : threshold H ≤ n) (hx : x ≤ 2*n)
    (hw : n^1000 ≤ x^1001) :
    ∃ k R : ℕ, 100000 ≤ k ∧ 2^(H+109*k) ≤ x ∧ 109*k ≤ Nat.log 2 x ∧
      (2^(10*k))^3 ≤ n ∧ n ≤ x * 2^(5*k) ∧ n < 2^R ∧ 25*R ≤ 2728*k := by
  let B := H+109*(100000+1000*(H+109))
  have hl : 2^B ≤ x := by
    apply (Nat.pow_le_pow_iff_left (by decide : 1001 ≠ 0)).mp
    rw [← pow_mul]
    apply le_trans _ ((Nat.pow_le_pow_left hn 1000).trans hw)
    change 2^(B*1001) ≤ (2^(2*B))^1000
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let k := (Nat.log 2 x - H)/109
  have hb : B ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hl
  have hkb : 100000 + 1000*(H+109) ≤ k := by dsimp [k,B] at *; omega
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hl
  have hkl : H+109*k ≤ Nat.log 2 x := by dsimp [k]; omega
  have hku : Nat.log 2 x + 1 ≤ H+109*(k+1) := by dsimp [k]; omega
  have hlo : 2^(H+109*k) ≤ x := Nat.pow_le_of_le_log hp.ne' hkl
  let T := H+109*(k+1)
  have hhi : x < 2^T := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).trans_le
    (Nat.pow_le_pow_right (by decide) hku)
  let R := 1001*T/1000+1
  have hr : n < 2^R := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 1000 ≠ 0)).mp
    apply lt_of_lt_of_le (hw.trans_lt (Nat.pow_lt_pow_left hhi (by decide : 1001 ≠ 0)))
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [R]; omega)
  have hR : 25*R ≤ 2728*k := by dsimp [R,T]; omega
  refine ⟨k,R,by omega,hlo,by omega,?_,?_,hr,hR⟩
  · have hh : 2 * (2^(10*k))^3 ≤ 2*n := by
      rw [← pow_mul,← pow_succ']
      exact (Nat.pow_le_pow_right (by decide) (by omega : 10*k*3+1 ≤ H+109*k)).trans
        (hlo.trans hx)
    omega
  · apply hr.le.trans
    exact le_trans (b := 2^(H+109*k)*2^(5*k))
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.mul_le_mul_right _ hlo)

private theorem extract_count {n k R x : ℕ} {A B : Finset ℕ}
    (hk : 100000 ≤ k) (hx : 0 < x) (hlog : 109*k ≤ Nat.log 2 x)
    (hr : n < 2^R) (hR : 25*R ≤ 2728*k)
    (hlabel : ∀ m ∈ A, 1 < m ∧ m < (n+1)^2 ∧ Squarefree m ∧
      ∀ p ∈ through (2^(10*k)), ¬p ∣ m)
    (hB : ∀ m ∈ A, IsRoughP3 n m → m ∈ B)
    (ha : (9989/10000:ℚ) * (x * density (through (2^(10*k)))) ≤ A.card)
    (hc : ∀ j p : ℕ, j ≤ 13 → p.Prime → p ≤ 2^((80-5*j)*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤
        (1+4*(51/100:ℚ)^j)*(x * density (through (2^(10*k))))/p) :
    x ≤ 10000 * Nat.log 2 x * B.card := by
  let S := through (2^(10*k))
  let M := (x:ℚ) * density S
  have hd : 0 < density S := density_pos (fun _ hp => (mem_filter.mp hp).2)
  have hM : 0 < M := mul_pos (by exact_mod_cast hx) hd
  have hpay : M ≤ 500 * ((A.filter (fun m => m.primeFactorsList.length ≤ 3)).card : ℚ) := by
    apply extract hk hM ha hc (R := R*2) (by omega)
    intro m hm
    obtain ⟨_,hmax,hs,hav⟩ := hlabel m hm
    rw [pow_mul 2 R 2]
    exact ⟨hs,hav,hmax.le.trans (Nat.pow_le_pow_left hr _)⟩
  have hsub : A.filter (fun m => m.primeFactorsList.length ≤ 3) ⊆ B := by
    intro m hm
    obtain ⟨hA,hfew⟩ := mem_filter.mp hm
    obtain ⟨hmin,_,hs,hav⟩ := hlabel m hA
    apply hB m hA
    refine ⟨hs,hfew,?_⟩
    have hu : 2^(10*k) < m.minFac := by
      have hp := Nat.minFac_prime hmin.ne'
      by_contra! h
      exact hav _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,h⟩,hp⟩) (Nat.minFac_dvd m)
    apply hr.trans_le
    exact le_trans (b := (2^(10*k))^11)
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_left hu.le _)
  have hcost : M ≤ 500 * (B.card : ℚ) := hpay.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub) (by norm_num))
  have he : 1 ≤ 208 * (10*(k:ℚ)) * density S := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using euler_lower (by omega : 20 ≤ 10*k)
  have hq : (x:ℚ) ≤ 1040000 * k * B.card := by
    dsimp only [M] at hcost
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg x),
      mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg k)]
  exact le_trans (by exact_mod_cast hq : x ≤ 1040000*k*B.card)
    (Nat.mul_le_mul_right _ (by omega))

/-- Uniform quantitative P₃ result. In every sufficiently large square window,
*every* translated subinterval (a,a+x] of length x satisfying x^1001 ≥ n^1000
contains at least x/(10000 ⌊log₂ x⌋) squarefree numbers with at most three
prime factors, all of which are strictly larger than n^(1/11). -/
theorem short_squarefree_P3 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a x : ℕ, n^2 ≤ a → a+x ≤ n^2+2*n →
      n^1000 ≤ x^1001 → x ≤ 10000 * Nat.log 2 x * (good n a x).card := by
  obtain ⟨H,h⟩ := translated_slice_cost
  refine ⟨threshold H,?_⟩
  intro n hn a x ha hx hw
  obtain ⟨k,R,hk,hl,hlog,hsmall,hwide,hr,hR⟩ := scales hn (by omega : x ≤ 2*n) hw
  let S := through (2^(10*k))
  let A := sift S a (a+x)
  have hpos : 0 < x := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hroot,hchild⟩ := h k a x (by omega) hl
  have hclean := clean_translated (by omega : 128 ≤ 10*k) hsmall ha hx (by
    rw [show 10*k/2=5*k by omega]; exact hwide)
  apply extract_count (A := A.filter Squarefree) hk hpos hlog hr hR
  · intro m hm
    obtain ⟨hm,hs⟩ := mem_filter.mp hm
    obtain ⟨hI,hav⟩ := mem_filter.mp hm
    obtain ⟨hm1,hm2⟩ := mem_Ioc.mp hI
    have hn1 : 1 ≤ n := by omega
    exact ⟨((hn1.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)).trans ha).trans_lt hm1, by nlinarith only [hm2,hx], hs,hav⟩
  · intro m hm hg
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).1,hg⟩
  · dsimp only [A,S]
    linarith only [hroot,hclean]
  · intro j p hj hp hu
    apply le_trans _ (hchild j p hj hp hu)
    exact_mod_cast card_le_card (show (A.filter Squarefree).filter (p ∣ ·) ⊆ A.filter (p ∣ ·)
      from fun _ hm => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).1,(mem_filter.mp hm).2⟩)

/-- The full square interval in particular. -/
theorem many_squarefree_P3 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2*n ≤ 10000 * Nat.log 2 (2*n) * (good n (n^2) (2*n)).card := by
  obtain ⟨N,h⟩ := short_squarefree_P3
  refine ⟨N+1,?_⟩
  intro n hn
  exact h n (by omega) _ _ le_rfl le_rfl ((Nat.pow_le_pow_left
    (by omega : n ≤ 2*n) 1000).trans (Nat.pow_le_pow_right (by omega) (by decide)))

/-- Every sufficiently large open square window contains a squarefree integer
with at most three prime factors. This does not assert a prime witness. -/
theorem eventual_squarefree_P3 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ IsRoughP3 n m := by
  obtain ⟨N, hN⟩ := many_squarefree_P3
  refine ⟨N + 1, fun n hn => ?_⟩
  have hc := hN n (by omega : N ≤ n)
  have hpos : 0 < (good n (n ^ 2) (2 * n)).card := by
    by_contra! h
    have hz : (good n (n ^ 2) (2 * n)).card = 0 := by omega
    rw [hz, Nat.mul_zero] at hc
    omega
  obtain ⟨m, hm⟩ := card_pos.mp hpos
  obtain ⟨hb, hp⟩ := mem_filter.mp hm
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hb
  refine ⟨m, hl, ?_, hp⟩
  have hs : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  omega

end Legendre.Richert

