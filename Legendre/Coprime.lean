import Legendre.FactorHits
import Legendre.Two

/-!
# Coprime selections in a rough square window

In the range 13u ≤ 5t, t = ⌊log₂ n⌋ ≥ 2000000, every prime at
or above 2^u occurs in at most 11 n/(2^u t) labels. Short cofactor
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

private theorem frequency {n t u p : ℕ} (ht : 2000000 ≤ t) (hn : 2^t ≤ n)
    (hu : 13*u ≤ 5*t) (hp : 2^u ≤ p)
    {A : Finset ℕ} (hA : ∀ m ∈ A, m ∈ Ioo (n^2) ((n+1)^2) ∧ n^2 < m.minFac^7) :
    t*2^u*(A.filter (p ∣ ·)).card ≤ 11*n := by
  let L := 4*t/7
  have hL : 1000000 ≤ L := by unfold L; omega
  have hp0 := (Nat.pow_pos (by decide : 0 < 2)).trans_le hp
  rcases le_or_gt (2^L*p) (2*n) with hw|hw
  · have hz : 2^(L*7) ≤ n^4 := by
      refine le_trans ?_ (Nat.pow_le_pow_left hn 4)
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by unfold L;omega)
    have hh := factor_hits hL hp0 hw hz hA
    rw [←mul_div_assoc,le_div_iff₀ (by exact_mod_cast hp0 : (0:ℚ) < p)] at hh
    have hc : 6*L*p*(A.filter (p ∣ ·)).card ≤ 35*n := by
      have hh' : 6*(L:ℚ)*p*(A.filter (p ∣ ·)).card ≤ 35*n := by linarith only [hh]
      exact_mod_cast hh'
    have hlim : 35*t ≤ 66*L := by unfold L; omega
    linarith only [Nat.mul_le_mul_right (A.filter (p ∣ ·)).card (Nat.mul_le_mul hlim hp),hc]
  · have hs := thin hp0 hw (A:=A) fun m hm => (hA m hm).1
    have he : t ≤ 2^(5+t/25) := by
      rw [pow_add]
      exact (show t ≤ 2^5*(t/25) by omega).trans
        (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ he) hs).trans ?_
    rw [←pow_add,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show 5+t/25+u+L ≤ t by unfold L;omega)).trans
      (hn.trans (Nat.le_mul_of_pos_left _ (by decide)))

/-- Only divisors at most the interval width can create a conflict
between different labels. For self-intersection keep the least factor. -/
def shared (n m : ℕ) := m.primeFactors.filter (fun p => p ≤ 2*n ∨ p = m.minFac)

private theorem small_shared {n m : ℕ} (ht : 10000 ≤ Nat.log 2 n)
    (hm : m ∈ good n) : (shared n m).card ≤ 1 := by
  obtain ⟨hi,_,hsize,_,hsep⟩ := mem_filter.mp hm
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
  have hn := (Nat.log_pos_iff.mp (by omega : 0 < Nat.log 2 n)).1
  have hm' : 1 < m := (Nat.one_le_pow _ _ (by omega : 0 < n)).trans_lt hl
  have hc : 2 ≤ Strip.radius n (2*n) := by
    rw [Strip.full_radius (by omega)]
    exact Nat.le_self_pow (by omega) _
  refine (card_le_card (show shared n m ⊆ {m.minFac} from ?_)).trans (card_singleton _).le
  intro p hp
  obtain ⟨hpri,hsmall⟩ := mem_filter.mp hp
  rw [mem_singleton]
  by_contra hp'
  have hlow : p ≤ n := by
    by_contra! h
    exact hsep p (mem_Ioc.mpr ⟨(Nat.div_le_self _ _).trans_lt h,
      (hsmall.resolve_right hp').trans (Nat.mul_le_mul_right _ hc)⟩)
        (Nat.mem_primeFactors.mp hpri).2.1
  have hmin : m.minFac ∈ m.primeFactorsList := (Nat.mem_primeFactorsList (by omega)).mpr
    ⟨Nat.minFac_prime hm'.ne',Nat.minFac_dvd m⟩
  have hmem : p ∈ m.primeFactorsList.erase m.minFac :=
    (List.mem_erase_of_ne hp').mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hpri)
  have he := List.prod_erase hmin
  rw [Nat.prod_primeFactorsList (by omega)] at he
  have hlen := List.length_erase_of_mem hmin
  cases h : m.primeFactorsList.erase m.minFac with
  | nil => simp [h] at hmem
  | cons q l =>
    rw [h,List.length_cons] at hlen
    have hl0 : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [h,hl0,List.mem_singleton] at hmem
    rw [h,hl0,List.prod_cons,List.prod_nil,mul_one,←hmem] at he
    have hmin' := (Nat.minFac_le_of_dvd (Nat.mem_primeFactors.mp hpri).1.two_le
      (Nat.mem_primeFactors.mp hpri).2.1).trans hlow
    rw [←he,sq] at hl
    exact hl.not_ge (Nat.mul_le_mul hmin' hlow)

/-- Extract pairwise coprime labels at a cost linear in the maximum
number r of potentially shared prime factors. -/
theorem coprime_packet {n t u r : ℕ} (ht : 2000000 ≤ t) (hn : 2^t ≤ n)
    (hu : 13*u ≤ 5*t) (A : Finset ℕ)
    (hA : ∀ m ∈ A, m ∈ Ioo (n^2) ((n+1)^2) ∧ n^2 < m.minFac^7 ∧
      2^u ≤ m.minFac ∧ (shared n m).card ≤ r) :
    ∃ B ⊆ A, (B : Set ℕ).Pairwise Nat.Coprime ∧ t*2^u*A.card ≤ 11*r*n*B.card := by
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
      have hc : t*2^u*(∑ p ∈ shared n a, (H p).card) ≤ 11*r*n := by
        rw [mul_sum]
        refine le_trans (b:=∑ _p ∈ shared n a, 11*n) ?_ ?_
        · refine sum_le_sum fun p hp => ?_
          obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
          exact frequency ht hn hu (hmin.trans (Nat.minFac_le_of_dvd hp.two_le hd))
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
        linarith only [Nat.mul_le_mul_left (t*2^u) hlen,hcount,hc]
    · refine ⟨∅,empty_subset _,?_,?_⟩ <;> simp [not_nonempty_iff_eq_empty.mp h]

open WeightedLabels

private theorem cutoff {a b c t : ℕ} (h₁ : b ≤ 3*a)
    (h₂ : 4*b + 21*a*c < 8*b*c) (ht : 2000000 + 1000*b*c ≤ t) :
    let l := t/3
    let u := a*(t+1)/b+1
    0 < b ∧ l ≤ u ∧ 13*u ≤ 5*t ∧ a*(t+1) ≤ b*u ∧
      4*t+21*c*(u-l+2) ≤ c*t := by
  intro l u
  have hb : 0 < b := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h₂))
  have hc : 0 < c := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h₂)
  have ha : 21*a ≤ 8*b := by
    apply Nat.le_of_mul_le_mul_right _ hc
    linarith only [h₂,Nat.zero_le b,Nat.zero_le (b*c)]
  have hu₁ : a*(t+1) ≤ b*u := (Nat.lt_mul_div_succ _ hb).le
  have hu₂ : b*u ≤ a*(t+1)+b := by
    unfold u
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hlu : l ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ hb
    linarith only [hu₁,Nat.mul_le_mul_right t h₁,Nat.zero_le a,
      Nat.mul_le_mul_left b (show 3*l ≤ t by unfold l;omega)]
  have hu : 21*u ≤ 8*t+29 := by
    apply Nat.le_of_mul_le_mul_left _ hb
    linarith only [hu₂,Nat.mul_le_mul_right (t+1) ha]
  refine ⟨hb,hlu,by omega,hu₁,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hb
  have he : b*c*(u-l+l) = b*c*u := by rw [Nat.sub_add_cancel hlu]
  have ht' : 4*b + 21*a*c + 1 ≤ 8*b*c := h₂
  linarith only [Nat.mul_le_mul_right t ht',Nat.mul_le_mul_left c hu₂,
    Nat.mul_le_mul_left (b*c) (show t ≤ 3*l+2 by unfold l;omega),
    Nat.mul_le_mul_right c ha,he,ht,Nat.zero_le (b*c)]

/-- Squarefree P₂ labels with the raised least-factor floor n^(a/b). -/
def highFloor (n a b : ℕ) := (good n).filter (fun m => n^a < m.minFac^b)

/-- Any rational exponent in [1/3, 8/21) is allowed, with the
density denominator c chosen so that c(8b−21a) > 4b.
A positive count and a power-sized pairwise coprime subfamily both
hold whenever the two explicit logarithmic thresholds are met. -/
theorem coprime_squarefree_P2 (a b c : ℕ) (h₁ : b ≤ 3*a)
    (h₂ : 4*b + 21*a*c < 8*b*c)
    (n : ℕ) (hn : max effective (2000000+1000*b*c) ≤ Nat.log 2 n) :
      n ≤ c * Nat.log 2 n * (highFloor n a b).card ∧
      ∃ B ⊆ highFloor n a b, (B : Set ℕ).Pairwise Nat.Coprime ∧ n^a < (11*c*B.card)^b := by
  obtain ⟨heff,ht₀⟩ := max_le_iff.mp hn
  have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 2)
    (Nat.log_pos_iff.mp (lt_of_lt_of_le (by decide) heff)).1
  let t := Nat.log 2 n
  let l := t/3
  let u := a*(t+1)/b+1
  let P := shell l u
  let A := avoiding n P
  change 2000000+1000*b*c ≤ t at ht₀
  have ht : 2000000 ≤ t := by omega
  have ht' : 2^t ≤ n := Nat.pow_log_le_self _ hn0.ne'
  obtain ⟨hb,hlu,hu,hexp,hbudget⟩ := cutoff h₁ h₂ ht₀
  change l ≤ u at hlu
  change 13*u ≤ 5*t at hu
  change a*(t+1) ≤ b*u at hexp
  change 4*t+21*c*(u-l+2) ≤ c*t at hbudget
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ 2^l < p ∧ p ≤ 2^u :=
    ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩
  have hc : 4*(t:ℚ) ≤ c*((t:ℚ)-21*logMass P) := by
    have hh : 4*(t:ℚ)+21*c*((u:ℚ)-l+2) ≤ c*(t:ℚ) := by
      rw [←Nat.cast_sub hlu]
      exact_mod_cast hbudget
    unfold logMass
    linarith only [hh,mul_le_mul_of_nonneg_left (FactorShell.log_mass hlu hp)
      (Nat.cast_nonneg (α:=ℚ) c),Nat.cast_nonneg (α:=ℚ) c]
  have he := avoiding_squarefree_P2 n heff ∅ P (by simp) (by
    intro p h
    obtain ⟨hpr,_,hpu⟩ := hp p h
    refine ⟨hpr, (Nat.pow_le_pow_left hpu 13).trans ?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_left ht' 5)
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  simp only [empty_union,show logMass ∅ = 0 by simp [logMass],mul_zero,sub_zero] at he
  have hcount : n ≤ c*t*A.card := by
    change (n:ℚ)*((t:ℚ)-21*logMass P) ≤ 4*(t:ℚ)^2*A.card at he
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < t)
    have hh : (n:ℚ)*t ≤ c*t*A.card*(t:ℚ) := by
      linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) c),
        mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℚ) n)]
    exact_mod_cast hh
  have hlarge : n^a < (2^u)^b := by
    refine (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
      (by omega : a ≠ 0)).trans_le ?_
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      change (t+1)*a ≤ u*b
      rwa [Nat.mul_comm (t+1),Nat.mul_comm u])
  have hA (m : ℕ) (hm : m ∈ A) : m ∈ good n ∧ 2^u < m.minFac := by
    obtain ⟨hg,havoid⟩ := mem_filter.mp hm
    obtain ⟨hi,_,_,hrough,_⟩ := mem_filter.mp hg
    have hm' : 1 < m := (Nat.one_le_pow _ _ hn0).trans_lt (mem_Ioo.mp hi).1
    have hl : 2^l < m.minFac := by
      apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
      refine lt_of_le_of_lt (le_trans ?_ ht') hrough
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by unfold l;omega)
    refine ⟨hg,?_⟩
    by_contra! hle
    exact havoid _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hle⟩,Nat.minFac_prime hm'.ne'⟩)
      (Nat.minFac_dvd m)
  have hsub : A ⊆ highFloor n a b := by
    intro m hm
    obtain ⟨hg,hm⟩ := hA m hm
    exact mem_filter.mpr ⟨hg,hlarge.trans_le (Nat.pow_le_pow_left hm.le b)⟩
  obtain ⟨B,hB,hcop,hcover⟩ := coprime_packet ht ht' hu A (r:=1) (by
    intro m hm
    obtain ⟨hg,hm⟩ := hA m hm
    obtain ⟨hi,_,_,hr,_⟩ := mem_filter.mp hg
    refine ⟨hi,?_,hm.le,small_shared (le_trans (by decide) heff) hg⟩
    refine (Nat.pow_lt_pow_left hr (by decide : 2 ≠ 0)).trans_le ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (Nat.minFac_pos m) (by decide))
  have hsize : 2^u ≤ 11*c*B.card := by
    apply Nat.le_of_mul_le_mul_left _ hn0
    linarith only [Nat.mul_le_mul_right (2^u) hcount,Nat.mul_le_mul_left c hcover]
  exact ⟨hcount.trans (Nat.mul_le_mul_left _ (card_le_card hsub)),B,hB.trans hsub,
    hcop,hlarge.trans_le (Nat.pow_le_pow_left hsize b)⟩

end Legendre.Two
