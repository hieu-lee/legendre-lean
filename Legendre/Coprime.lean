import Legendre.FactorHits
import Legendre.Two
import Legendre.ShortTwo

/-!
# Coprime selections in a rough square window

In the range R ≤ 2^⌊9t/20⌋, t = ⌊log₂ n⌋ ≥ 2000000, every prime at
or above R occurs in at most 11 n/(R t) labels. Short cofactor
intervals use the trivial length bound and the
others use the translated quadratic sieve. Greedy deletion then selects
a pairwise coprime family from any supplied set of rough labels.
-/

open Finset
namespace Legendre.Two

private theorem thin {n p L : ℕ} (hp : 0 < p) (hw : 2*n < 2^L*p)
    {A : Finset ℕ} (hA : ∀ m ∈ A, m ∈ Ioo (n^2) ((n+1)^2)) :
    (A.filter (p ∣ ·)).card ≤ 2^L := by
  let a := n^2/p
  have he : (Ioc a (a+2^L)).card = 2^L := by rw [Nat.card_Ioc,Nat.add_sub_cancel_left]
  refine le_trans (card_le_card_of_injOn (fun m => m/p) ?_ ?_) he.le
  · intro m hm
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Ioo.mp (hA m hm)
    rw [show (n+1)^2=n^2+2*n+1 by ring] at hu
    refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by rwa [Nat.div_mul_cancel hd]),?_⟩
    by_contra! h
    have hh := Nat.mul_le_mul_right p h
    rw [Nat.div_mul_cancel hd, Nat.succ_mul,add_mul] at hh
    have ha : n^2 < a*p+p := Nat.lt_div_mul_add hp
    omega
  · intro m hm w hw h
    exact (Nat.div_mul_cancel (mem_filter.mp hm).2).symm.trans
      ((congrArg (· * p) h).trans (Nat.div_mul_cancel (mem_filter.mp hw).2))

private theorem frequency {n t R p : ℕ} (ht : 2000000 ≤ t) (hn : 2^t ≤ n)
    (hu : R ≤ 2^(9*t/20)) (hp : 0 < p) (hr : R ≤ p)
    {A : Finset ℕ} (hA : ∀ m ∈ A, m ∈ Ioo (n^2) ((n+1)^2) ∧ n^2 < m.minFac^7) :
    t*R*(A.filter (p ∣ ·)).card ≤ 11*n := by
  let L := 8*t/15
  have hL : 1000000 ≤ L := by unfold L; omega
  rcases le_or_gt (2^L*p) (2*n) with hw|hw
  · have hz : 2^(L*7) ≤ n^4 := by
      refine le_trans ?_ (Nat.pow_le_pow_left hn 4)
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by unfold L;omega)
    have hh := factor_hits hL hp hw hz hA
    rw [←mul_div_assoc,le_div_iff₀ (by exact_mod_cast hp : (0:ℚ) < p)] at hh
    have hc : 6*L*p*(A.filter (p ∣ ·)).card ≤ 35*n := by
      have hh' : 6*(L:ℚ)*p*(A.filter (p ∣ ·)).card ≤ 35*n := by linarith only [hh]
      exact_mod_cast hh'
    have hlim : 35*t ≤ 66*L := by unfold L; omega
    linarith only [Nat.mul_le_mul_right (A.filter (p ∣ ·)).card (Nat.mul_le_mul hlim hr),hc]
  · have hs := thin hp hw (A:=A) fun m hm => (hA m hm).1
    have he : t ≤ 2^(7+t/100) := by
      rw [pow_add]
      exact (show t ≤ 2^7*(t/100) by omega).trans
        (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
    refine (Nat.mul_le_mul (Nat.mul_le_mul he hu) hs).trans ?_
    rw [←pow_add,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show 7+t/100+9*t/20+L ≤ t by unfold L;omega)).trans
      (hn.trans (Nat.le_mul_of_pos_left _ (by decide)))

/-- Only divisors at most the interval width can create a conflict
between different labels. For self-intersection keep the least factor. -/
def shared (n m : ℕ) := m.primeFactors.filter (fun p => p ≤ 2*n ∨ p = m.minFac)

private theorem small_shared {n m K : ℕ} (ht : effective ≤ Nat.log 2 n)
    (hk : Strip.Allowed K) (hm : m ∈ good n K) : (shared n m).card ≤ 1 := by
  have hn := (Nat.log_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < effective) ht)).1
  have hn0 : 0 < n := by omega
  have hc := Strip.radius_two ht hk
  refine (card_le_card (show shared n m ⊆ {m.minFac} from ?_)).trans (card_singleton _).le
  intro p hp
  obtain ⟨hpri,hsmall⟩ := mem_filter.mp hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hpri
  rw [mem_singleton]
  rcases hsmall with hsmall|h
  · have hm' : 1 < m := (Nat.one_le_pow _ _ hn0).trans_lt
      (mem_Ioo.mp (mem_filter.mp hm).1).1
    rcases split_label hn0 hm with h|⟨q,hq,he,_,hl⟩
    · rw [h.minFac_eq]
      exact (Nat.prime_dvd_prime_iff_eq hpr h).mp hd
    rw [←he] at hd
    rcases hpr.dvd_mul.mp hd with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hpr (Nat.minFac_prime hm'.ne')).mp h
    · have hpq := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h
      exact False.elim ((hsmall.trans (Nat.mul_le_mul_right _ hc)).not_gt (by rwa [hpq]))
  · exact h

/-- Extract pairwise coprime labels at a cost linear in the maximum
number r of potentially shared prime factors. -/
theorem coprime_packet {n t R r : ℕ} (ht : 2000000 ≤ t) (hn : 2^t ≤ n)
    (hu : R ≤ 2^(9*t/20)) (A : Finset ℕ)
    (hA : ∀ m ∈ A, m ∈ Ioo (n^2) ((n+1)^2) ∧ n^2 < m.minFac^7 ∧
      R ≤ m.minFac ∧ (shared n m).card ≤ r) :
    ∃ B ⊆ A, (B : Set ℕ).Pairwise Nat.Coprime ∧ t*R*A.card ≤ 11*r*n*B.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A.Nonempty
    · obtain ⟨a,ha⟩ := h
      let F := A.filter (a.Coprime ·)
      let H := fun p : ℕ => A.filter (p ∣ ·)
      obtain ⟨hi,_,hmin,hcard⟩ := hA a ha
      have hn0 := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
      have ha' : 1 < a := (Nat.one_le_pow _ _ hn0).trans_lt (mem_Ioo.mp hi).1
      have hF : F ⊂ A := filter_ssubset.mpr ⟨a,ha,by rw [Nat.coprime_self];omega⟩
      obtain ⟨B,hB,hcop,hcount⟩ := ih F hF fun m hm => hA m (mem_filter.mp hm).1
      have hcov : A ⊆ F ∪ (shared n a).biUnion H := by
        intro m hm
        by_cases hc : a.Coprime m
        · exact mem_union_left _ (mem_filter.mpr ⟨hm,hc⟩)
        let d := a.gcd m
        have hd := Nat.minFac_dvd d
        have hp := Nat.minFac_prime (show d ≠ 1 from hc)
        have da := hd.trans (Nat.gcd_dvd_left a m)
        have dm := hd.trans (Nat.gcd_dvd_right a m)
        have hshare : d.minFac ≤ 2*n ∨ d.minFac = a.minFac := by
          by_cases ham : a = m
          · right; simp [d,ham]
          left
          obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
          obtain ⟨hl',hu'⟩ := mem_Ioo.mp (hA m hm).1
          rw [show (n+1)^2=n^2+2*n+1 by ring] at hu hu'
          rcases lt_or_gt_of_ne ham with h|h
          · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub dm da)).trans (by omega)
          · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub da dm)).trans (by omega)
        exact mem_union_right _ (mem_biUnion.mpr ⟨d.minFac,mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp,da,by omega⟩,hshare⟩,mem_filter.mpr ⟨hm,dm⟩⟩)
      have hlen := (card_le_card hcov).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
      have hc : t*R*(∑ p ∈ shared n a, (H p).card) ≤ 11*r*n := by
        rw [mul_sum]
        refine le_trans (b:=∑ _p ∈ shared n a, 11*n) ?_ ?_
        · refine sum_le_sum fun p hp => ?_
          obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
          exact frequency ht hn hu hp.pos (hmin.trans (Nat.minFac_le_of_dvd hp.two_le hd))
            (A:=A) fun m hm => ⟨(hA m hm).1,(hA m hm).2.1⟩
        · rw [sum_const,Nat.nsmul_eq_mul]
          linarith only [Nat.mul_le_mul_right n hcard]
      have hnot : a ∉ B := by
        intro h
        have hh := (Nat.coprime_self a).mp (mem_filter.mp (hB h)).2
        omega
      refine ⟨insert a B,insert_subset ha (hB.trans (filter_subset _ _)),?_,?_⟩
      · rw [coe_insert,Set.pairwise_insert]
        refine ⟨hcop,?_⟩
        intro b hb _
        have hh := (mem_filter.mp (hB hb)).2
        exact ⟨hh,hh.symm⟩
      · rw [card_insert_of_notMem hnot]
        linarith only [Nat.mul_le_mul_left (t*R) hlen,hcount,hc]
    · refine ⟨∅,empty_subset _,?_,?_⟩ <;> simp [not_nonempty_iff_eq_empty.mp h]

open WeightedLabels

/-- Squarefree P₂ labels with the raised least-factor floor n^(a/b). -/
def highFloor (n a b : ℕ) (K : ℕ := 10000) := (good n K).filter (fun m => n^a < m.minFac^b)

/-- Extract a coprime subfamily from any lower bound at a rational
least-factor exponent at most 89/200. Taking the least possible integer
threshold avoids rounding down to a power of two. -/
theorem packet_of_count {n a b c d K : ℕ} {A : Finset ℕ} (heff : effective ≤ Nat.log 2 n)
    (hk : Strip.Allowed K) (ha : 0 < a) (hb : 200*a ≤ 89*b) (hd : 0 < d) (hA : A ⊆ highFloor n a b K)
    (hcount : d*n ≤ c * Nat.log 2 n * A.card) :
    ∃ B ⊆ A, (B : Set ℕ).Pairwise Nat.Coprime ∧ d^b*n^a < (11*c*B.card)^b := by
  let t := Nat.log 2 n
  let u := 9*t/20
  have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 2)
    (Nat.log_pos_iff.mp (lt_of_lt_of_le (by decide) heff)).1
  have ht : 2000000 ≤ t := le_trans (by decide) heff
  have ht' : 2^t ≤ n := Nat.pow_log_le_self _ hn0.ne'
  have hexp : a*(t+1) ≤ b*u := by
    have hu : 89*(t+1) ≤ 200*u := by unfold u; omega
    linarith only [Nat.mul_le_mul_right (t+1) hb,Nat.mul_le_mul_left b hu]
  have hlarge : n^a < (2^u)^b := by
    refine (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
      ha.ne').trans_le ?_
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      change (t+1)*a ≤ u*b
      rwa [Nat.mul_comm (t+1),Nat.mul_comm u])
  have hr : ∃ R : ℕ, n^a < R^b := ⟨_,hlarge⟩
  let R := Nat.find hr
  have hu : R ≤ 2^(9*t/20) := Nat.find_min' hr hlarge
  obtain ⟨B,hB,hcop,hcover⟩ := coprime_packet ht ht' hu A (r:=1) (by
    intro m hm
    obtain ⟨hg,hm⟩ := mem_filter.mp (hA hm)
    obtain ⟨hi,_,_,hr',_⟩ := mem_filter.mp hg
    refine ⟨hi,?_,Nat.find_min' hr hm,small_shared heff hk hg⟩
    refine (Nat.pow_lt_pow_left hr' (by decide : 2 ≠ 0)).trans_le ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (Nat.minFac_pos m) (by decide))
  have hsize : d*R ≤ 11*c*B.card := by
    apply Nat.le_of_mul_le_mul_left _ hn0
    change d*n ≤ c*t*A.card at hcount
    linarith only [Nat.mul_le_mul_right R hcount,Nat.mul_le_mul_left c hcover]
  refine ⟨B,hB,hcop,lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hsize b)⟩
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_left (Nat.find_spec hr) (Nat.pow_pos hd)

/-- A second weighting schedule gives a higher least-factor floor
at the cost of a smaller count. At K=10000, the parameters
(13,30,47,29) and (4,9,158,739) meet these integer constraints. -/
theorem high_coprime_P2 (i b j c K : ℕ) (hcut : HighCut i b j) (hk : Strip.Allowed K)
    (hpay : 3789000*K + 1141*j*c*K + 178083000*c ≤ 203220*c*K)
    (n : ℕ) (hn : effective ≤ Nat.log 2 n) :
    2*n ≤ c * Nat.log 2 n * (highFloor n i b K).card ∧
    ∃ B ⊆ highFloor n i b K, (B : Set ℕ).Pairwise Nat.Coprime ∧
      2^b*n^i < (11*c*B.card)^b := by
  have h := high_separated_P2 i b j c K hcut hk hpay (n:=n) (a:=n^2) (x:=2*n)
    hn le_rfl le_rfl (by omega)
  have hc : 2*n ≤ c * Nat.log 2 n * (highFloor n i b K).card := by
    refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro m hm
    obtain ⟨hg,hs⟩ := mem_filter.mp hm
    obtain ⟨hi,hf,hsize,hr⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hf,hsize,?_,hs⟩,hr⟩
    · obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      exact mem_Ioo.mpr ⟨hl,by rw [show (n+1)^2=n^2+2*n+1 by ring];omega⟩
    · apply (Nat.pow_lt_pow_iff_left hcut.1.ne').mp
      rw [←pow_mul]
      exact hr.trans_le (Nat.pow_le_pow_right (Nat.minFac_pos m) hcut.2.1)
  have hu : 200*i ≤ 89*b := by
    linarith only [hcut.2.2.2,Nat.mul_le_mul_right b hcut.2.2.1,Nat.zero_le b]
  exact ⟨hc,packet_of_count hn hk hcut.1 hu (by decide) (Finset.Subset.refl _) hc⟩

end Legendre.Two
