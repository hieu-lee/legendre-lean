import Legendre.FactorHits
import Legendre.Two

/-!
# Avoiding arbitrary dyadic prime-factor bins in a square window

For small primes, sum a cofactor Selberg bound over the chosen shell.
For large primes, use a joint Selberg bound on both coordinates of the
hyperbola. The estimates overlap at j/t = 201/215, where t = ⌊log₂ n⌋.
No restriction is imposed on the spacing between the bins.
-/

open Finset
namespace Legendre.Two
open Rough WeightedLabels

/-- A two-coordinate bound for arbitrary integer divisors, even when
the labels need not be squarefree or have a prescribed factor count. -/
theorem divisor_labels {n j : ℕ} (ht : 1000000 ≤ j) (hu : j ≤ Nat.log 2 n)
    {A : Finset ℕ} (h : ∀ m ∈ A, m ∈ Ioo (n^2) ((n+1)^2) ∧
      2^(16*(j/132)) < m.minFac ∧ ∃ d ∈ Ioc (2^j) (2^(j+1)), d ∣ m) :
    j^2 * A.card ≤ 201*n := by
  let l := 16*(j/132)
  let t := 135*(j/132)
  have hn : n ≠ 0 := by intro h; simp [h] at hu; omega
  have hb : t^2 * (Strip.band n l (2^j) (2*2^j)).card ≤ 210*n :=
    Strip.block (by unfold t; omega) (by unfold t l; omega)
      (Nat.pow_le_pow_right (by decide) (by unfold l; omega)) (Nat.pow_le_of_le_log hn hu)
  have hs : A ⊆ Strip.band n l (2^j) (2*2^j) := by
    intro m hm
    obtain ⟨hI,hp,d,hd,hdv⟩ := h m hm
    obtain ⟨hlo,hhi⟩ := mem_Ioo.mp hI
    rw [show (n+1)^2=n^2+2*n+1 by ring] at hhi
    rw [pow_succ'] at hd
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,by omega⟩,?_⟩,d,hd,hdv⟩
    exact fun p hp' hdiv => hp.not_ge ((Nat.minFac_le_of_dvd
      (mem_filter.mp hp').2.two_le hdiv).trans (mem_Ioc.mp (mem_filter.mp hp').1).2)
  have hc := (Nat.mul_le_mul_left (t^2) (card_le_card hs)).trans hb
  have he : 409*j ≤ 400*t := by unfold t; omega
  linarith only [Nat.mul_le_mul_right A.card (Nat.pow_le_pow_left he 2),hc,Nat.zero_le n]

/-- Rough labels with any prime divisor in the prescribed dyadic bin. -/
def shellHits (n j : ℕ) := (Ioo (n^2) ((n+1)^2)).filter
  (fun m => n^2 < m.minFac^7 ∧ ∃ p ∈ shell j (j+1), p ∣ m)

private theorem high_strip {n j : ℕ} (ht : 1000000 ≤ j) (hu : j ≤ Nat.log 2 n) :
    j^2 * (shellHits n j).card ≤ 201*n := by
  have hn : n ≠ 0 := by intro h; simp [h] at hu; omega
  refine divisor_labels ht hu fun m hm => ?_
  obtain ⟨hI,hp,p,hq,hd⟩ := mem_filter.mp hm
  refine ⟨hI,?_,p,(mem_filter.mp hq).1,hd⟩
  apply (Nat.pow_lt_pow_iff_left (by decide : 7 ≠ 0)).mp
  refine lt_of_le_of_lt (le_trans ?_ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn) 2)) hp
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem cofactor_mass {n j L : ℕ} (hn : 0 < n) (hL : 1000000 ≤ L)
    (hu : L+j ≤ Nat.log 2 n) (hz : 7*L ≤ 4*Nat.log 2 n) :
    j*L*(shellHits n j).card ≤ 14*n := by
  let P := shell j (j+1)
  let A := shellHits n j
  let F (p : ℕ) := A.filter (p ∣ ·)
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ 2^j < p ∧ p ≤ 2^(j+1) :=
    ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩
  have hsub : A ⊆ P.biUnion F := by
    intro m hm
    obtain ⟨p,hp,hd⟩ := (mem_filter.mp hm).2.2
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hm,hd⟩⟩
  have hpow := Nat.pow_log_le_self 2 hn.ne'
  have hz' : 2^(L*7) ≤ n^4 := by
    refine le_trans ?_ (Nat.pow_le_pow_left hpow 4)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he (p : ℕ) (h : p ∈ P) :
      (j:ℚ)*L*(F p).card ≤ (35/6)*n*((Nat.log 2 p:ℚ)/p) := by
    obtain ⟨hpr,hl,hh⟩ := hp p h
    have hw : 2^L*p ≤ 2*n := by
      refine (Nat.mul_le_mul_left (2^L) hh).trans (le_trans ?_ (Nat.mul_le_mul_left 2 hpow))
      rw [←pow_add,←pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hF : (L:ℚ)*(F p).card ≤ 35/6*((n:ℚ)/p) :=
      factor_hits hL hpr.pos hw hz' (fun _ hm =>
        ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.1⟩)
    have hj : (j:ℚ) ≤ Nat.log 2 p := by
      exact_mod_cast Nat.le_log_of_pow_le (by decide : 1 < 2) hl.le
    rw [mul_assoc]
    exact (mul_le_mul hj hF (by positivity) (by positivity)).trans_eq (by ring)
  have hh : (∑ p ∈ P, (Nat.log 2 p:ℚ)/p) ≤ 12/5 := by
    refine (FactorShell.log_mass (by omega : j ≤ j+1) hp).trans ?_
    push_cast
    linarith
  have hc : (A.card:ℚ) ≤ ∑ p ∈ P, ((F p).card:ℚ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hfinal : (j:ℚ)*L*A.card ≤ 14*n := by
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (j:ℚ)*L)).trans ?_
    rw [mul_sum]
    refine (sum_le_sum he).trans ?_
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℚ) n)]
  exact_mod_cast hfinal

/-- A single dyadic prime-factor bin can contain at most 230 n / t²
labels with least factor above n^(2/7), even without a P₂ assumption. -/
theorem square_strip {n j : ℕ} (ht : 16000000 ≤ Nat.log 2 n) (hu : j ≤ Nat.log 2 n) :
    (Nat.log 2 n)^2 * (shellHits n j).card ≤ 230*n := by
  let t := Nat.log 2 n
  let A := shellHits n j
  change t^2 * A.card ≤ 230*n
  have ht' : 16000000 ≤ t := ht
  by_cases hh : 201*t ≤ 215*j
  · have hb := high_strip (by omega) hu
    linarith only [Nat.mul_le_mul_right A.card (Nat.pow_le_pow_left hh 2),
      show j^2*A.card ≤ 201*n from hb,Nat.zero_le n]
  by_cases hem : A = ∅
  · simp [hem]
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at ht)
  have hlow : t ≤ 4*j := by
    obtain ⟨m,hm⟩ := nonempty_iff_ne_empty.mpr hem
    obtain ⟨_,hg,p,hp,hd⟩ := mem_filter.mp hm
    have hup := (Nat.minFac_le_of_dvd (mem_filter.mp hp).2.two_le hd).trans
      (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hs := (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn.ne') 2).trans_lt
      (hg.trans_le (Nat.pow_le_pow_left hup 7))
    rw [←pow_mul,←pow_mul] at hs
    have : t*2 < (j+1)*7 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hs
    omega
  let L := min (t/2) (t-j)
  have hc : j*L*A.card ≤ 14*n :=
    cofactor_mass hn (by unfold L; omega) (by unfold L; omega) (by unfold L; omega)
  have he : 14*t^2 ≤ 230*j*L := by
    by_cases h : 2*j ≤ t
    · have hL : t ≤ 3*L := by unfold L; omega
      linarith only [Nat.mul_le_mul hlow hL,Nat.zero_le (j*L)]
    have hL : L+j = t := by unfold L; omega
    have hprod := mul_nonneg (sub_nonneg.mpr (by omega : (14:ℤ)*t ≤ 215*L))
      (sub_nonneg.mpr (by omega : (14:ℤ)*t ≤ 215*j))
    have hsum : (L:ℤ)+j = t := by exact_mod_cast hL
    have hi : 14*(t:ℤ)^2 ≤ 230*j*(L:ℤ) := by
      linarith only [hprod,congrArg (fun z : ℤ => z*t) hsum,
        mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg L)]
    exact_mod_cast hi
  linarith only [Nat.mul_le_mul_right A.card he,hc]

/-- Deleting an arbitrary collection of bins costs at most c n / t²
per bin, where c = 230 always works and c may be smaller near the top.
The same estimate applies after any prior exclusions. -/
theorem shell_deletion :
    ∀ n : ℕ, 16000000 ≤ Nat.log 2 n → ∀ (P J : Finset ℕ) (c : ℕ),
      (∀ j ∈ J, j ≤ Nat.log 2 n ∧ (230 ≤ c ∨ 201*(Nat.log 2 n)^2 ≤ j^2*c)) →
      (Nat.log 2 n)^2 * (avoiding n P).card ≤
        (Nat.log 2 n)^2 * (avoiding n (P ∪ J.biUnion fun j => shell j (j+1))).card +
        n*c*J.card := by
  intro n ht P J c hc
  let t := Nat.log 2 n
  let Q := J.biUnion fun j => shell j (j+1)
  have he (j : ℕ) (hj : j ∈ J) : t^2*(shellHits n j).card ≤ n*c := by
    obtain ⟨hu,hb⟩ := hc j hj
    by_cases hhigh : 230 ≤ c
    · exact (square_strip ht hu).trans
        ((Nat.mul_le_mul_right n hhigh).trans_eq (Nat.mul_comm _ _))
    have hj' : 201*t^2 ≤ j^2*c := hb.resolve_left hhigh
    have hl : 1000000 ≤ j := by
      by_contra! hsmall
      have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hsmall.le 2) (by omega : c ≤ 230)
      have hh' := Nat.mul_le_mul_left 201 (Nat.pow_le_pow_left (by omega : 16000000 ≤ t) 2)
      omega
    linarith only [Nat.mul_le_mul_right (shellHits n j).card hj',
      Nat.mul_le_mul_right c (high_strip hl hu)]
  have hs : avoiding n P ⊆ avoiding n (P ∪ Q) ∪ J.biUnion (shellHits n) := by
    intro m hm
    obtain ⟨hg,hp⟩ := mem_filter.mp hm
    by_cases hq : ∀ p ∈ Q, ¬p ∣ m
    · exact mem_union_left _ (mem_filter.mpr ⟨hg,fun p h =>
        (mem_union.mp h).elim (hp p) (hq p)⟩)
    push Not at hq
    obtain ⟨p,hq,hd⟩ := hq
    obtain ⟨j,hj,hbin⟩ := mem_biUnion.mp hq
    obtain ⟨hI,hg⟩ := mem_filter.mp hg
    have hr : n^2 < m.minFac^7 := by
      refine (Nat.pow_lt_pow_left hg.2.2.1 (by decide : 2 ≠ 0)).trans_le ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (Nat.minFac_pos m) (by decide)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨j,hj,mem_filter.mpr ⟨hI,hr,p,hbin,hd⟩⟩)
  have hcard := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  refine (Nat.mul_le_mul_left (t^2) hcard).trans ?_
  rw [mul_add,mul_sum]
  exact Nat.add_le_add_left ((sum_le_sum he).trans_eq
    (by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm])) _

/-- A quantitative trade-off for arbitrary, potentially nonconsecutive
prime-factor bins up to and including the one containing n. -/
theorem avoiding_shells_cost :
    ∃ T : ℕ, ∀ n : ℕ, T ≤ Nat.log 2 n → ∀ (J : Finset ℕ) (c : ℕ),
      (∀ j ∈ J, j ≤ Nat.log 2 n ∧ (230 ≤ c ∨ 201*(Nat.log 2 n)^2 ≤ j^2*c)) →
      n*Nat.log 2 n ≤ 6*(Nat.log 2 n)^2*
        (avoiding n (J.biUnion fun j => shell j (j+1))).card + 6*n*c*J.card := by
  obtain ⟨N,g⟩ := many_squarefree_P2
  refine ⟨16000000+N,?_⟩
  intro n ht J c hc
  have hn := g n (by have := Nat.log_le_self 2 n; omega)
  have hh := shell_deletion n (by omega) ∅ J c hc
  have he : avoiding n ∅ = good n := by simp [avoiding]
  rw [he,empty_union] at hh
  linarith only [Nat.mul_le_mul_right (Nat.log 2 n) hn,hh]

/-- Every sufficiently late square window supports deletion of any
⌊t/2760⌋ dyadic prime-factor bins while retaining at least n/(12t)
squarefree, rough two-almost-primes, where t = ⌊log₂ n⌋. -/
theorem avoiding_shells_P2 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ J : Finset ℕ,
      (∀ j ∈ J, j ≤ Nat.log 2 n) → 2760*J.card ≤ Nat.log 2 n →
      n ≤ 12*Nat.log 2 n*(avoiding n (J.biUnion fun j => shell j (j+1))).card := by
  obtain ⟨T,h⟩ := avoiding_shells_cost
  refine ⟨2^(T+1),?_⟩
  intro n hn J hu hw
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hh := h n (by omega) J 230 (fun j hj => ⟨hu j hj,Or.inl le_rfl⟩)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < Nat.log 2 n)
  linarith only [hh,Nat.mul_le_mul_left n hw]

end Legendre.Two
