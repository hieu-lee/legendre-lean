import Legendre.AdaptiveClass
import Legendre.WeightedLabels

/-!
# Squarefree three-almost-primes in short subintervals of every large square window

We use a dyadic version of Richert's logarithmic weights. Compare Campbell,
*On the Existence of Integers with at Most 3 Prime Factors Between Every Pair
of Consecutive Squares*, arXiv:2603.10356. No estimate from that paper is
assumed. We combine the project's finite translated sieve and its joint
second-layer estimate with an integral charge on each prime incidence.
The same sifted labels occur in all thirty-one precision levels. A single CRT
translation handles every prescribed reduced residue class, including
moduli growing with the window index.
-/

namespace Legendre.Richert
open Finset Rough WeightedShell WeightedLabels LinearSieve

private theorem weighted_total {k : ℕ} (hk : 1000000000 ≤ k) {A : Finset ℕ}
    {M : ℚ} (hM : 0 < M) (hc : ∀ j p : ℕ, j ≤ 30 → p.Prime →
      p ≤ 2^((195-5*j)*k) → ((A.filter (p ∣ ·)).card : ℚ) ≤
        sliceRate j*M/p) :
    ((∑ m ∈ A, loss (40*k) (195*k) m : ℕ) : ℚ) ≤ (195:ℚ)*k*(283/250)*M := by
  let u := fun p : ℕ => ((A.filter (p ∣ ·)).card : ℚ)*p/M
  have hp : ∀ p ∈ shell (40*k) (195*k), p.Prime ∧ 2^(40*k) < p ∧ p ≤ 2^(195*k) := by
    intro p h
    obtain ⟨hl,hu⟩ := mem_filter.mp h
    exact ⟨hu,mem_Ioc.mp hl⟩
  have hu : ∀ p ∈ shell (40*k) (195*k), ∀ j : ℕ, j ≤ 30 → p ≤ 2^((195-5*j)*k) →
      u p ≤ sliceRate j := by
    intro p h j hj hq
    have hpp : 0 < (p:ℚ) := by exact_mod_cast (hp p h).1.pos
    exact (div_le_iff₀ hM).mpr ((le_div_iff₀ hpp).mp (hc j p hj (hp p h).1 hq))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (weighted_budget (by omega : 100000 ≤ k) hp hu) hM.le)
  rw [incidence, Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro p h
  have hpp : 0 < (p:ℚ) := by exact_mod_cast (hp p h).1.pos
  dsimp only [u]
  rw [Nat.cast_mul]
  field_simp

private theorem extract {k : ℕ} (hk : 1000000000 ≤ k) {A : Finset ℕ}
    {M : ℚ} (hM : 0 < M) (ha : (997/1000:ℚ)*M ≤ A.card)
    (hc : ∀ j p : ℕ, j ≤ 30 → p.Prime → p ≤ 2^((195-5*j)*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤ sliceRate j*M/p)
    {R : ℕ} (hR : R ≤ 556*k)
    (h : ∀ m ∈ A, Squarefree m ∧ (∀ p ∈ through (2^(40*k)), ¬p ∣ m) ∧ m ≤ 2^R) :
    M ≤ 87 * ((A.filter (fun m => m.primeFactorsList.length ≤ 3)).card : ℚ) := by
  let B := A.filter (fun m => ¬m.primeFactorsList.length ≤ 3)
  have hb : 224*k*B.card ≤ ∑ m ∈ A, loss (40*k) (195*k) m := by
    calc
      _ = ∑ _m ∈ B, 224*k := by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
      _ ≤ ∑ m ∈ B, loss (40*k) (195*k) m := by
        apply sum_le_sum
        intro m hm
        obtain ⟨hA,hbad⟩ := mem_filter.mp hm
        obtain ⟨hs,hav,hmax⟩ := h m hA
        have := bad_cost (b := 195*k) (r := 4) hs hav hmax (by omega)
        omega
      _ ≤ ∑ m ∈ A, loss (40*k) (195*k) m :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  have hb' : (224:ℚ)*k*B.card ≤ ((∑ m ∈ A, loss (40*k) (195*k) m : ℕ) : ℚ) := by exact_mod_cast hb
  have hb'' : (224:ℚ)*B.card ≤ 195*(283/250)*M := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast (by omega : 0 < k) : 0 < (k:ℚ))
    linarith only [hb',weighted_total hk hM hc]
  have he : ((A.filter (fun m => m.primeFactorsList.length ≤ 3)).card : ℚ) + B.card = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) (fun m => m.primeFactorsList.length ≤ 3)
  linarith only [he,hM,ha,hb'']

/-- The arithmetic target, independent of all sieve parameters. -/
def IsRoughP3 (n m : ℕ) : Prop :=
  Squarefree m ∧ m.primeFactorsList.length ≤ 3 ∧ n < m.minFac ^ 7

instance instDecidableRoughP3 (n m : ℕ) : Decidable (IsRoughP3 n m) := by
  unfold IsRoughP3
  infer_instance

/-- All qualifying integers in (a,a+x]. -/
def good (n a x : ℕ) := (Ioc a (a+x)).filter (IsRoughP3 n)

private def threshold (H : ℕ) := 2^(2*(H+202*(1000000000+1000*(H+202))))

private theorem scales {H n x : ℕ} (hn : threshold H ≤ n)
    (hw : n^8 ≤ x^11) :
    ∃ k R : ℕ, 1000000000 ≤ k ∧ 2^(H+202*k) ≤ x ∧ 202*k ≤ Nat.log 2 x ∧
      n ≤ x * 2^(76*k) ∧ n < 2^R ∧ R ≤ 278*k := by
  let B := H+202*(1000000000+1000*(H+202))
  have hl : 2^B ≤ x := by
    apply (Nat.pow_le_pow_iff_left (by decide : 11 ≠ 0)).mp
    rw [← pow_mul]
    apply le_trans _ ((Nat.pow_le_pow_left hn 8).trans hw)
    change 2^(B*11) ≤ (2^(2*B))^8
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let k := (Nat.log 2 x - H)/202
  have hb : B ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hl
  have hkb : 1000000000 + 1000*(H+202) ≤ k := by dsimp [k,B] at *; omega
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hl
  have hkl : H+202*k ≤ Nat.log 2 x := by dsimp [k]; omega
  have hku : Nat.log 2 x + 1 ≤ H+202*(k+1) := by dsimp [k]; omega
  have hlo : 2^(H+202*k) ≤ x := Nat.pow_le_of_le_log hp.ne' hkl
  let T := H+202*(k+1)
  have hhi : x < 2^T := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).trans_le
    (Nat.pow_le_pow_right (by decide) hku)
  let R := 11*T/8+1
  have hr : n < 2^R := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 8 ≠ 0)).mp
    apply lt_of_lt_of_le (hw.trans_lt (Nat.pow_lt_pow_left hhi (by decide : 11 ≠ 0)))
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [R]; omega)
  have hR : R ≤ 278*k := by dsimp [R,T]; omega
  refine ⟨k,R,by omega,hlo,by omega,?_,hr,hR⟩
  apply hr.le.trans
  exact le_trans (b := 2^(H+202*k)*2^(76*k))
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.mul_le_mul_right _ hlo)

private theorem extract_count {n k R x : ℕ} {A B : Finset ℕ}
    (hk : 1000000000 ≤ k) (hx : 0 < x) (hlog : 202*k ≤ Nat.log 2 x)
    (hr : n < 2^R) (hR : R ≤ 278*k)
    (hlabel : ∀ m ∈ A, 1 < m ∧ m < (n+1)^2 ∧ Squarefree m ∧
      ∀ p ∈ through (2^(40*k)), ¬p ∣ m)
    (hB : ∀ m ∈ A, IsRoughP3 n m → m ∈ B)
    (ha : (997/1000:ℚ) * (x * density (through (2^(40*k)))) ≤ A.card)
    (hc : ∀ j p : ℕ, j ≤ 30 → p.Prime → p ≤ 2^((195-5*j)*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤
        sliceRate j*(x * density (through (2^(40*k))))/p) :
    x ≤ 24 * Nat.log 2 x * B.card := by
  let S := through (2^(40*k))
  let M := (x:ℚ) * density S
  have hd : 0 < density S := density_pos (fun _ hp => (mem_filter.mp hp).2)
  have hM : 0 < M := mul_pos (by exact_mod_cast hx) hd
  have hpay : M ≤ 87 * ((A.filter (fun m => m.primeFactorsList.length ≤ 3)).card : ℚ) := by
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
    have hu : 2^(40*k) < m.minFac := by
      have hp := Nat.minFac_prime hmin.ne'
      by_contra! h
      exact hav _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,h⟩,hp⟩) (Nat.minFac_dvd m)
    apply hr.trans_le
    exact le_trans (b := (2^(40*k))^7)
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_left hu.le _)
  have hcost : M ≤ 87 * (B.card : ℚ) := hpay.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub) (by norm_num))
  have he : 1 ≤ (139/100:ℚ) * (40*(k:ℚ)) * density S := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using Mertens.euler_lower (by omega : 1000000000 ≤ 40*k)
  have hq : (x:ℚ) ≤ 4838 * k * B.card := by
    dsimp only [M] at hcost
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg x),
      mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg k),
      mul_nonneg (Nat.cast_nonneg (α := ℚ) k) (Nat.cast_nonneg B.card)]
  exact le_trans (by exact_mod_cast hq : x ≤ 4838*k*B.card)
    (Nat.mul_le_mul_right _ (by omega))

/-- The arithmetic target in one prescribed residue class. -/
def goodResidue (n a L q r : ℕ) :=
  (good n a L).filter fun m => m ≡ r [MOD q]

/-- Every reduced residue class in every admissible subinterval gets its
own quantitative lower bound. Here x counts *progression positions*, so
the physical length of the subinterval is x*q. -/
theorem short_squarefree_P3_mod :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a x q r : ℕ, 0 < q → Nat.Coprime r q →
      n^2 ≤ a → a+x*q ≤ n^2+2*n → n^8 ≤ x^11 →
      x ≤ 24 * Nat.log 2 x * (goodResidue n a (x*q) q r).card := by
  obtain ⟨H,h⟩ := adaptive_class_cost
  refine ⟨threshold H,?_⟩
  intro n hn a x q r hq hcop ha hx hw
  obtain ⟨k,R,hk,hl,hlog,hwide,hr,hR⟩ := scales hn hw
  obtain ⟨A,hA,hroot,hchild⟩ := h k n a x q r hk hl ha hx hwide hq hcop
  have hpos : 0 < x := lt_of_lt_of_le (by positivity) hl
  have hn1 : 1 ≤ n := lt_of_lt_of_le (by unfold threshold; positivity) hn
  refine extract_count hk hpos hlog hr hR ?_ ?_ hroot hchild
  · intro m hm
    obtain ⟨hI,_,hs,hav⟩ := hA m hm
    obtain ⟨hm1,hm2⟩ := mem_Ioc.mp hI
    exact ⟨((hn1.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)).trans ha).trans_lt hm1,
      by nlinarith only [hm2,hx], hs,hav⟩
  · intro m hm hg
    obtain ⟨hI,hmod,_⟩ := hA m hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hI,hg⟩,hmod⟩

/-- All reduced residues modulo any q with q^11 ≤ n^3 occur in the same
square window, each on at least n/(24 q ⌊log₂(2n)⌋) rough squarefree P₃s. -/
theorem residue_squarefree_P3 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q r : ℕ, 0 < q → q^11 ≤ n^3 → Nat.Coprime r q →
      n ≤ 24*q*Nat.log 2 (2*n) * (goodResidue n (n^2) (2*n) q r).card := by
  obtain ⟨N,h⟩ := short_squarefree_P3_mod
  refine ⟨N,?_⟩
  intro n hn q r hq hsmall hcop
  let x := 2*n/q
  have hqn : q ≤ n := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    ((Nat.pow_le_pow_right hq (by decide : 3 ≤ 11)).trans hsmall)
  have hn0 : 0 < n := hq.trans_le hqn
  have hxl : n ≤ x*q := by
    have := Nat.lt_div_mul_add (a := 2*n) hq
    unfold x
    omega
  have hxu : x*q ≤ 2*n := Nat.div_mul_le_self _ _
  have hx : x ≤ 2*n := (Nat.le_mul_of_pos_right _ hq).trans hxu
  have hw : n^8 ≤ x^11 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < n^3)
    rw [← pow_add]
    have he := Nat.pow_le_pow_left hxl 11
    rw [mul_pow] at he
    exact he.trans (Nat.mul_le_mul_left _ hsmall)
  have hc := h n hn (n^2) x q r hq hcop le_rfl (Nat.add_le_add_left hxu _) hw
  have hsub : goodResidue n (n^2) (x*q) q r ⊆ goodResidue n (n^2) (2*n) q r := by
    intro m hm
    obtain ⟨hm,hmod⟩ := mem_filter.mp hm
    obtain ⟨hm,hgood⟩ := mem_filter.mp hm
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,
      hhi.trans (Nat.add_le_add_left hxu _)⟩,hgood⟩,hmod⟩
  calc
    _ ≤ x*q := hxl
    _ ≤ (24*Nat.log 2 (2*n)*(goodResidue n (n^2) (2*n) q r).card)*q :=
      Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.log_mono_right hx)) (card_le_card hsub)))
    _ = _ := by ring

/-- A direct witness statement, including the factor bound for every prime
divisor, with no reference to sieve counts or private parameters. -/
theorem eventual_squarefree_P3_mod :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q r : ℕ, 0 < q → q^11 ≤ n^3 → Nat.Coprime r q →
      ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ m ≡ r [MOD q] ∧ Squarefree m ∧
        m.primeFactorsList.length ≤ 3 ∧ ∀ p : ℕ, p.Prime → p ∣ m → n < p^7 := by
  obtain ⟨N,h⟩ := residue_squarefree_P3
  refine ⟨N+1,?_⟩
  intro n hn q r hq hsmall hcop
  have hc := h n (by omega) q r hq hsmall hcop
  obtain ⟨m,hm⟩ := card_pos.mp (Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (by omega : 0 < n) hc))
  obtain ⟨hm,hmod⟩ := mem_filter.mp hm
  obtain ⟨hm,hs,hfew,hfac⟩ := mem_filter.mp hm
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hm
  refine ⟨m,hlo,by nlinarith only [hhi],hmod,hs,hfew,?_⟩
  intro p hp hdiv
  exact hfac.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hdiv) _)

/-- Uniform quantitative P₃ result. In every sufficiently large square window,
*every* translated subinterval (a,a+x] of length x satisfying x^11 ≥ n^8
contains at least x/(24 ⌊log₂ x⌋) squarefree numbers with at most three
prime factors, all of which are strictly larger than n^(1/7). -/
theorem short_squarefree_P3 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a x : ℕ, n^2 ≤ a → a+x ≤ n^2+2*n →
      n^8 ≤ x^11 → x ≤ 24 * Nat.log 2 x * (good n a x).card := by
  obtain ⟨N,h⟩ := short_squarefree_P3_mod
  refine ⟨N,?_⟩
  intro n hn a x ha hx hw
  have hh := h n hn a x 1 1 (by decide) (by decide) ha (by simpa) hw
  rw [Nat.mul_one] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))

/-- The strict square-window witness with no auxiliary parameters. -/
theorem eventual_squarefree_P3 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ IsRoughP3 n m := by
  obtain ⟨N,h⟩ := eventual_squarefree_P3_mod
  refine ⟨N+1,?_⟩
  intro n hn
  obtain ⟨m,hlo,hhi,_,hs,hfew,hfac⟩ := h n (by omega) 1 1 (by decide)
    (by rw [one_pow]; exact one_le_pow₀ (by omega)) (by decide)
  have hm : 1 < m := ((show 1 ≤ n by omega).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) n)).trans_lt hlo
  exact ⟨m,hlo,hhi,hs,hfew,hfac _ (Nat.minFac_prime hm.ne') (Nat.minFac_dvd m)⟩

end Legendre.Richert
