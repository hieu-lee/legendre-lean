import Legendre.FactorHits
import Legendre.AnyMask

/-!
# Avoiding arbitrary dyadic prime-factor bins in a square window

For small primes, sum a cofactor Selberg bound over the chosen shell.
For large primes, use a joint Selberg bound on both coordinates of the
hyperbola. The estimates overlap at j/t = 1/2, where t = ⌊log₂ n⌋.
No restriction is imposed on the spacing between the bins.
-/

open Finset
namespace Legendre.Two
open Rough WeightedLabels

private theorem divisor_band {n j l : ℕ} {A : Finset ℕ}
    (h : ∀ m ∈ A, m ∈ Ioo (n^2) ((n+1)^2) ∧
      2^l < m.minFac ∧ ∃ d ∈ Ioc (2^j) (2^(j+1)), d ∣ m) :
    A ⊆ Strip.band n l (2^j) (2*2^j) := by
  intro m hm
  obtain ⟨hI,hp,d,hd,hdv⟩ := h m hm
  obtain ⟨hlo,hhi⟩ := mem_Ioo.mp hI
  rw [show (n+1)^2=n^2+2*n+1 by ring] at hhi
  rw [pow_succ'] at hd
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,by omega⟩,?_⟩,d,hd,hdv⟩
  exact fun p hp' hdiv => hp.not_ge ((Nat.minFac_le_of_dvd
    (mem_filter.mp hp').2.two_le hdiv).trans (mem_Ioc.mp (mem_filter.mp hp').1).2)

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
  have hs := divisor_band h
  have hc := (Nat.mul_le_mul_left (t^2) (card_le_card hs)).trans hb
  have he : 409*j ≤ 400*t := by unfold t; omega
  linarith only [Nat.mul_le_mul_right A.card (Nat.pow_le_pow_left he 2),hc,Nat.zero_le n]

/-- Rough labels with any prime divisor in the prescribed dyadic bin. -/
def shellHits (n j : ℕ) := (Ioo (n^2) ((n+1)^2)).filter
  (fun m => n^2 < m.minFac^7 ∧ ∃ p ∈ shell j (j+1), p ∣ m)

private theorem high_strip {n j : ℕ} (ht : 16000000 ≤ Nat.log 2 n)
    (hj : Nat.log 2 n ≤ 2*j) (hu : j ≤ Nat.log 2 n) :
    (Nat.log 2 n)^2 * (shellHits n j).card ≤ 93*n := by
  let r := Nat.log 2 n / 4100
  have hn : n ≠ 0 := by intro h; simp [h] at ht
  have h₁ : 2^(4100*r) ≤ n := Nat.pow_le_of_le_log hn (by unfold r; omega)
  have h₂ : 2^(2047*r) ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) (by unfold r; omega)
  have h₃ : Nat.log 2 n ≤ 4102*r := by unfold r; omega
  apply le_trans _ (Strip.stair_block (by unfold r; omega) h₃ h₁ h₂ (Nat.pow_le_of_le_log hn hu))
  refine Nat.mul_le_mul_left _ (card_le_card (divisor_band fun m hm => ?_))
  obtain ⟨hI,hp,p,hq,hd⟩ := mem_filter.mp hm
  refine ⟨hI,?_,p,(mem_filter.mp hq).1,hd⟩
  apply (Nat.pow_lt_pow_iff_left (by decide : 7 ≠ 0)).mp
  refine lt_of_le_of_lt (le_trans ?_ (Nat.pow_le_pow_left h₁ 2)) hp
  rw [←pow_mul,←pow_mul]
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

/-- A single dyadic prime-factor bin can contain at most 93 n / t²
labels with least factor above n^(2/7), even without a P₂ assumption. -/
theorem square_strip {n j : ℕ} (ht : 16000000 ≤ Nat.log 2 n) (hu : j ≤ Nat.log 2 n) :
    (Nat.log 2 n)^2 * (shellHits n j).card ≤ 93*n := by
  let t := Nat.log 2 n
  let A := shellHits n j
  change t^2 * A.card ≤ 93*n
  have ht' : 16000000 ≤ t := ht
  by_cases hh : t ≤ 2*j
  · exact high_strip ht hh hu
  by_cases hem : A = ∅
  · simp [hem]
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at ht)
  have hlow : 7*t ≤ 25*j := by
    obtain ⟨m,hm⟩ := nonempty_iff_ne_empty.mpr hem
    obtain ⟨_,hg,p,hp,hd⟩ := mem_filter.mp hm
    have hup := (Nat.minFac_le_of_dvd (mem_filter.mp hp).2.two_le hd).trans
      (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hs := (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn.ne') 2).trans_lt
      (hg.trans_le (Nat.pow_le_pow_left hup 7))
    rw [←pow_mul,←pow_mul] at hs
    have : t*2 < (j+1)*7 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hs
    omega
  let L := min (11*t/20) (t-j)
  have hc : j*L*A.card ≤ 14*n :=
    cofactor_mass hn (by unfold L; omega) (by unfold L; omega) (by unfold L; omega)
  have he : 14*t^2 ≤ 93*j*L := by
    by_cases h : 3*j ≤ t
    · have hL : 27*t ≤ 50*L := by unfold L; omega
      linarith only [Nat.mul_le_mul hlow hL,Nat.zero_le (j*L)]
    have hL : t ≤ 2*L := by unfold L; omega
    linarith only [Nat.mul_le_mul (le_of_not_ge h) hL,Nat.zero_le (j*L)]
  linarith only [Nat.mul_le_mul_right A.card he,hc]

/-- Every additional bin costs at most 93 n / t² labels, even after
a prior set of forbidden prime factors has been excluded. -/
theorem shell_deletion (n : ℕ) (ht : 16000000 ≤ Nat.log 2 n)
    (P J : Finset ℕ) (hc : ∀ j ∈ J, j ≤ Nat.log 2 n) :
    (Nat.log 2 n)^2 * (avoiding n P).card ≤
      (Nat.log 2 n)^2 * (avoiding n (P ∪ J.biUnion fun j => shell j (j+1))).card +
      93*n*J.card := by
  let t := Nat.log 2 n
  let Q := J.biUnion fun j => shell j (j+1)
  have he (j : ℕ) (hj : j ∈ J) : t^2*(shellHits n j).card ≤ 93*n :=
    square_strip ht (hc j hj)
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

theorem shell_mass (l u : ℕ) :
    5 * logMass (shell l u) ≤ ((5*(u-l)+7:ℕ):ℚ) := by
  by_cases h : l ≤ u
  · have hh := FactorShell.log_mass h (P:=shell l u) fun p hp =>
      ⟨(mem_filter.mp hp).2,mem_Ioc.mp (mem_filter.mp hp).1⟩
    unfold logMass
    push_cast [Nat.cast_sub h]
    linarith only [hh]
  · have he : shell l u = ∅ := by
      unfold shell
      rw [Ioc_eq_empty_of_le (Nat.pow_le_pow_right (by decide) (by omega : u ≤ l))]
      simp
    rw [he,logMass,sum_empty,mul_zero]
    positivity

private theorem union_mass (J : Finset ℕ) (l u : ℕ → ℕ) :
    5 * logMass (J.biUnion fun j => shell (l j) (u j)) ≤
      ((∑ j ∈ J, (5*(u j-l j)+7) : ℕ):ℚ) := by
  induction J using Finset.induction_on with
  | empty => simp [logMass]
  | @insert j J h ih =>
    rw [biUnion_insert,sum_insert h,Nat.cast_add]
    let A := shell (l j) (u j)
    let B := J.biUnion fun i => shell (l i) (u i)
    have he : logMass (A ∪ B) + logMass (A ∩ B) = logMass A + logMass B :=
      sum_union_inter
    have hn : 0 ≤ logMass (A ∩ B) := sum_nonneg fun _ _ => by positivity
    linarith only [he,hn,ih,shell_mass (l j) (u j)]

/-- Delete any union of dyadic prime-factor intervals up to the bin
containing n. Each interval pays once for rounding, independent of the
number of occupied bins and without a spacing or disjointness condition. -/
theorem avoiding_shells_cost (n : ℕ) (ht : effective ≤ Nat.log 2 n)
    (J : Finset ℕ) (l u : ℕ → ℕ) (hu : ∀ j ∈ J, u j ≤ Nat.log 2 n+1) :
    4*n*Nat.log 2 n ≤ 7*(Nat.log 2 n)^2*
      (avoiding n (J.biUnion fun j => shell (l j) (u j))).card +
      32*n*∑ j ∈ J, (5*(u j-l j)+7) := by
  let P := J.biUnion fun j => shell (l j) (u j)
  let t := Nat.log 2 n
  let W := ∑ j ∈ J, (5*(u j-l j)+7)
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2)
    (Nat.log_pos_iff.mp (lt_of_lt_of_le (by decide) ht)).1
  have hr : 2 ≤ Strip.radius n (2*n) := by
    rw [Strip.full_radius hn]
    exact Nat.le_self_pow (by unfold effective at ht; omega) _
  have hh := avoiding_all_P2 n ht P (by
    intro p hp
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hI,hp⟩ := mem_filter.mp hp
    refine ⟨hp,(mem_Ioc.mp hI).2.trans ?_⟩
    refine (Nat.pow_le_pow_right (by decide) (hu j hj)).trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul hr (Nat.pow_log_le_self _ hn.ne'))
  have hm : 5 * logMass P ≤ (W:ℚ) := union_mass J l u
  have hcost :
      46*logMass ((active n P).filter fun p => p^4 ≤ n^3 ∧ n^31 < p^75) +
      25*logMass ((active n P).filter fun p => p^4 ≤ n^3 ∧ p^75 ≤ n^31) +
      80*logMass ((active n P).filter fun p => n^3 < p^4) ≤ 80*logMass P := by
    unfold logMass
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (show active n P ⊆ P from filter_subset _ _)
        (fun _ _ _ => by positivity)) (by norm_num : (0:ℚ) ≤ 80))
    simp only [sum_filter,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro p _
    have hpos : (0:ℚ) ≤ (Nat.log 2 p:ℚ)/p := by positivity
    rcases le_or_gt (p^4) (n^3) with h|h
    · rcases le_or_gt (p^75) (n^31) with h'|h'
      · simp only [h,h',not_lt.mpr h,not_lt.mpr h',and_self,ite_true,ite_false,true_and]
        linarith only [hpos]
      · simp only [h,h',not_lt.mpr h,not_le.mpr h',and_self,ite_true,ite_false,true_and]
        linarith only [hpos]
    · simp [h,not_le.mpr h]
  have hc : (4:ℚ)*n*t ≤ 7*(t:ℚ)^2*(avoiding n P).card + 32*n*W := by
    dsimp only at hh
    unfold t
    linarith only [hh,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) n),
      mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α:=ℚ) n)]
  exact_mod_cast hc

/-- At the effective threshold, removing any ⌊t/192⌋ prime-factor
bins still leaves at least 2n/(7t) squarefree rough P₂s. -/
theorem avoiding_shells_P2 (n : ℕ) (ht : effective ≤ Nat.log 2 n)
    (J : Finset ℕ) (hu : ∀ j ∈ J, j ≤ Nat.log 2 n) (hw : 192*J.card ≤ Nat.log 2 n) :
    2*n ≤ 7*Nat.log 2 n*(avoiding n (J.biUnion fun j => shell j (j+1))).card := by
  have hh := avoiding_shells_cost n ht J id (· + 1) (fun j h => Nat.succ_le_succ (hu j h))
  simp only [id_eq,Nat.add_sub_cancel_left,show (5:ℕ)*1+7=12 by decide,
    sum_const,Nat.nsmul_eq_mul] at hh
  apply Nat.le_of_mul_le_mul_right _ (lt_of_lt_of_le (by decide : 0 < effective) ht)
  linarith only [hh,Nat.mul_le_mul_left n hw]

end Legendre.Two
