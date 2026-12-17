import Legendre.AdaptiveClass
import Legendre.WeightedLabels

/-!
# Squarefree three-almost-primes in short subintervals of every large square window

We use a dyadic version of Richert's logarithmic weights. Compare Campbell,
*On the Existence of Integers with at Most 3 Prime Factors Between Every Pair
of Consecutive Squares*, arXiv:2603.10356. No estimate from that paper is
assumed. We combine the project's finite translated sieve and its joint
second-layer estimate with an integral charge on each prime incidence.
The same sifted labels occur in all 153 precision levels. A single CRT
translation handles every prescribed reduced residue class, including
moduli growing with the window index.
-/

namespace Legendre.Richert
open Finset Rough WeightedShell WeightedLabels LinearSieve

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prices :
    (∑ j ∈ range 153, sliceRate 197 j*(193*chord j-1))*(1000001/1000000) ≤
      (21597/100:ℚ) := by
  decide +kernel

/-- Charge each band at its own quotient precision, with the same
linear weight on both sides of the incidence identity. -/
private theorem weighted_total {k : ℕ} (hk : 20000000 ≤ k) {A : Finset ℕ}
    {M : ℚ} (hM : 0 < M) (hc : ∀ j p : ℕ, j < 153 → p.Prime →
      p ≤ 2^((j+41)*k) → ((A.filter (p ∣ ·)).card : ℚ) ≤
        sliceRate 197 j*M/p) :
    ((∑ m ∈ A, loss (40*k) (193*k) m : ℕ) : ℚ) ≤ (21597/100:ℚ)*k*M := by
  let P := shell (40*k) (193*k)
  let W := fun p : ℕ => ((A.filter (p ∣ ·)).card : ℚ)
  have hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^((153+40)*k) := fun p h =>
    ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have hz : ∀ p ∈ P, p ≤ 2^(40*k) → W p = 0 := by
    intro p h hu
    exact False.elim (not_le_of_gt (mem_Ioc.mp (mem_filter.mp h).1).1 hu)
  have hscale : 5 ≤ (1000001/1000000-1:ℚ)*k := by
    linarith only [show (20000000:ℚ) ≤ k by exact_mod_cast hk]
  have he := weighted_budget (i:=153) (A:=193) (B:=1) (F:=sliceRate 197) hscale
    (by norm_num) (by norm_num) (by norm_num) hM.le hp hz
    (fun j _ => add_nonneg zero_le_one (fee_nonneg false (2*(197-(j+41)))))
    (fun j hj p h => hc j p hj (hp p h).1)
  have hk0 : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [incidence, Nat.cast_sum]
  calc
    _ = k * ∑ p ∈ P, W p*(193-1/(k:ℚ)*Nat.log 2 p) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p h
      have hl : Nat.log 2 p ≤ 193*k :=
        (Nat.log_mono_right (hp p h).2).trans_eq (Nat.log_pow (by decide) _)
      dsimp only [W,WeightedShell.fee]
      rw [Nat.cast_mul,Nat.cast_sub hl,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
    _ ≤ k * ((21597/100:ℚ)*M) := mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_right prices hM.le)) hk0.le
    _ = _ := by ring

private theorem extract {k : ℕ} (hk : 20000000 ≤ k) {A : Finset ℕ}
    {M : ℚ} (hM : 0 < M) (ha : (99765/100000:ℚ)*M ≤ A.card)
    (hc : ∀ j p : ℕ, j < 153 → p.Prime → p ≤ 2^((j+41)*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤ sliceRate 197 j*M/p)
    {R : ℕ} (hR : 5*R ≤ 2759*k)
    (h : ∀ m ∈ A, Squarefree m ∧ (∀ p ∈ through (2^(40*k)), ¬p ∣ m) ∧ m ≤ 2^R) :
    M ≤ 60 * ((A.filter (fun m => m.primeFactorsList.length ≤ 3)).card : ℚ) := by
  let B := A.filter (fun m => ¬m.primeFactorsList.length ≤ 3)
  have hb : (772*k-R)*B.card ≤ ∑ m ∈ A, loss (40*k) (193*k) m :=
    excess (by omega) h
  have hb' : (1101:ℚ)*k*B.card ≤ 5*((∑ m ∈ A, loss (40*k) (193*k) m : ℕ) : ℚ) := by
    have hh := Nat.mul_le_mul_right B.card (by omega : 1101*k ≤ 5*(772*k-R))
    rw [Nat.mul_assoc 5] at hh
    exact_mod_cast hh.trans (Nat.mul_le_mul_left 5 hb)
  have hb'' : (1101:ℚ)*B.card ≤ 5*(21597/100)*M := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast (by omega : 0 < k) : 0 < (k:ℚ))
    linarith only [hb',weighted_total hk hM hc]
  have he : ((A.filter (fun m => m.primeFactorsList.length ≤ 3)).card : ℚ) + B.card = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) (fun m => m.primeFactorsList.length ≤ 3)
  linarith only [he,hM,ha,hb'']

/-- The arithmetic target, independent of all sieve parameters. -/
def IsRoughP3 (n m : ℕ) : Prop :=
  Squarefree m ∧ m.primeFactorsList.length ≤ 3 ∧ n^10 < m.minFac ^ 69

instance instDecidableRoughP3 (n m : ℕ) : Decidable (IsRoughP3 n m) := by
  unfold IsRoughP3
  infer_instance

/-- All qualifying integers in (a,a+x]. -/
def good (n a x : ℕ) := (Ioc a (a+x)).filter (IsRoughP3 n)

private theorem extract_count {n k x T : ℕ} {A B : Finset ℕ}
    (hk : 20000000 ≤ k) (hx : 0 < x) (hlog : 197*k ≤ Nat.log 2 x)
    (hr : n < 2^T) (hT : 10*T ≤ 2759*k)
    (hlabel : ∀ m ∈ A, 1 < m ∧ m < (n+1)^2 ∧ Squarefree m ∧
      ∀ p ∈ through (2^(40*k)), ¬p ∣ m)
    (hB : ∀ m ∈ A, IsRoughP3 n m → m ∈ B)
    (ha : (99765/100000:ℚ) * (x * density (through (2^(40*k)))) ≤ A.card)
    (hc : ∀ j p : ℕ, j < 153 → p.Prime → p ≤ 2^((j+41)*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤
        sliceRate 197 j*(x * density (through (2^(40*k))))/p) :
    x ≤ 16 * Nat.log 2 x * B.card := by
  let S := through (2^(40*k))
  let M := (x:ℚ) * density S
  have hd : 0 < density S := density_pos (fun _ hp => (mem_filter.mp hp).2)
  have hM : 0 < M := mul_pos (by exact_mod_cast hx) hd
  have hpay : M ≤ 60 * ((A.filter (fun m => m.primeFactorsList.length ≤ 3)).card : ℚ) := by
    apply extract hk hM ha hc (R := T*2) (by omega)
    intro m hm
    obtain ⟨_,hmax,hs,hav⟩ := hlabel m hm
    rw [pow_mul 2 T 2]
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
    apply (Nat.pow_lt_pow_left hr (by decide : 10 ≠ 0)).trans_le
    exact le_trans (b := (2^(40*k))^69)
      (by rw [← pow_mul,← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_left hu.le _)
  have hcost : M ≤ 60 * (B.card : ℚ) := hpay.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub) (by norm_num))
  exact Mertens.count_of_cost (z:=40) (k:=k) (d := 60) (by omega) hlog (by decide) (by exact_mod_cast hcost)

/-- The arithmetic target in one prescribed residue class. -/
def goodResidue (n a L q r : ℕ) :=
  (good n a L).filter fun m => m ≡ r [MOD q]

/-- Every reduced residue class in every admissible subinterval gets its
own quantitative lower bound. Here x counts *progression positions*, so
the physical length of the subinterval is x*q. -/
theorem short_squarefree_P3_mod :
    ∀ n : ℕ, 10^10 ≤ Nat.log 2 n → ∀ a x q r : ℕ, 0 < q → Nat.Coprime r q →
      n^2 ≤ a → a+x*q ≤ n^2+2*n → n^5 ≤ x^7 →
      x ≤ 16 * Nat.log 2 x * (goodResidue n a (x*q) q r).card := by
  have h := adaptive_class_cost 1000000 (by decide)
  intro n hn a x q r hq hcop ha hx hw
  obtain ⟨k,T,hk,hl,hlog,hwide,_,hxT,hT⟩ := choose_scale (s := 197) (b := 276) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hn hw
  have hr : n < 2^((7*T+4)/5) := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
    apply (hw.trans_lt (Nat.pow_lt_pow_left hxT (by decide : 7 ≠ 0))).trans_le
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨A,hA,hroot,hchild⟩ := h k 197 n a x q r hk (by decide) hl ha hx hwide hq hcop
  have hpos : 0 < x := lt_of_lt_of_le (by positivity) hl
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
  have hrate : (99765/100000:ℚ) ≤ 1 - LinearSieve.coarseFee true 197 - 1/10000 := by decide +kernel
  have hM : 0 ≤ (x:ℚ)*density (through (2^(40*k))) := mul_nonneg (Nat.cast_nonneg x)
    (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  refine extract_count hk hpos hlog hr (by omega) ?_ ?_
    ((mul_le_mul_of_nonneg_right hrate hM).trans hroot) ?_
  · intro m hm
    obtain ⟨hI,_,hs,hav⟩ := hA m hm
    obtain ⟨hm1,hm2⟩ := mem_Ioc.mp hI
    exact ⟨((hn1.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)).trans ha).trans_lt hm1,
      by nlinarith only [hm2,hx], hs,hav⟩
  · intro m hm hg
    obtain ⟨hI,hmod,_⟩ := hA m hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hI,hg⟩,hmod⟩
  · intro j p hj hp hu
    exact hchild (j+41) p (by omega) hp hu

/-- All reduced residues modulo any q with q^7 ≤ n^2 occur in the same
square window, each on at least n/(16 q ⌊log₂(2n)⌋) rough squarefree P₃s. -/
theorem residue_squarefree_P3 :
    ∀ n : ℕ, 10^10 ≤ Nat.log 2 n → ∀ q r : ℕ, 0 < q → q^7 ≤ n^2 → Nat.Coprime r q →
      n ≤ 16*q*Nat.log 2 (2*n) * (goodResidue n (n^2) (2*n) q r).card := by
  have h := short_squarefree_P3_mod
  intro n hn q r hq hsmall hcop
  let x := 2*n/q
  have hqn : q ≤ n := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.pow_le_pow_right hq (by decide : 2 ≤ 7)).trans hsmall)
  have hn0 : 0 < n := hq.trans_le hqn
  have hxl : n ≤ x*q := by
    have := Nat.lt_div_mul_add (a := 2*n) hq
    unfold x
    omega
  have hxu : x*q ≤ 2*n := Nat.div_mul_le_self _ _
  have hx : x ≤ 2*n := (Nat.le_mul_of_pos_right _ hq).trans hxu
  have hw : n^5 ≤ x^7 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < n^2)
    rw [← pow_add]
    have he := Nat.pow_le_pow_left hxl 7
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
    _ ≤ (16*Nat.log 2 (2*n)*(goodResidue n (n^2) (2*n) q r).card)*q :=
      Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.log_mono_right hx)) (card_le_card hsub)))
    _ = _ := by ring

/-- A direct witness statement, including the factor bound for every prime
divisor, with no reference to sieve counts or private parameters. -/
theorem eventual_squarefree_P3_mod :
    ∀ n : ℕ, 10^10 ≤ Nat.log 2 n → ∀ q r : ℕ, 0 < q → q^7 ≤ n^2 → Nat.Coprime r q →
      ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ m ≡ r [MOD q] ∧ Squarefree m ∧
        m.primeFactorsList.length ≤ 3 ∧ ∀ p : ℕ, p.Prime → p ∣ m → n^10 < p^69 := by
  have h := residue_squarefree_P3
  intro n hn q r hq hsmall hcop
  have hc := h n hn q r hq hsmall hcop
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
  obtain ⟨m,hm⟩ := card_pos.mp (Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (by omega : 0 < n) hc))
  obtain ⟨hm,hmod⟩ := mem_filter.mp hm
  obtain ⟨hm,hs,hfew,hfac⟩ := mem_filter.mp hm
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hm
  refine ⟨m,hlo,by nlinarith only [hhi],hmod,hs,hfew,?_⟩
  intro p hp hdiv
  exact hfac.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hdiv) _)

/-- Uniform quantitative P₃ result. In every sufficiently large square window,
*every* translated subinterval (a,a+x] of length x satisfying x^7 ≥ n^5
contains at least x/(16 ⌊log₂ x⌋) squarefree numbers with at most three
prime factors, all of which are strictly larger than n^(10/69). -/
theorem short_squarefree_P3 :
    ∀ n : ℕ, 10^10 ≤ Nat.log 2 n → ∀ a x : ℕ, n^2 ≤ a → a+x ≤ n^2+2*n →
      n^5 ≤ x^7 → x ≤ 16 * Nat.log 2 x * (good n a x).card := by
  have h := short_squarefree_P3_mod
  intro n hn a x ha hx hw
  have hh := h n hn a x 1 1 (by decide) (by decide) ha (by simpa) hw
  rw [Nat.mul_one] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))

end Legendre.Richert
