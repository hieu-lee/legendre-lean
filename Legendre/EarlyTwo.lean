import Legendre.ShortTwo
import Legendre.SignedSieve

/-!
# A direct squarefree P₂ sieve at smaller indices

Use one mask, through 2^(21k), on both the original interval and
the weighted quotients. With k = ⌊113 ⌊log₂ n⌋/10562⌋ the distribution and
sieve reserves are paid separately. At k = 113 they cost 279 and 418 bits.
-/

open Finset
namespace Legendre.Two.Early
open Rough LinearSieve Reciprocal WeightedLabels WeightedShell

private def edge (j : ℕ) := 91-j

-- Regenerate with python3 scripts/early_quotes.py. The kernel checks each entry below.
private def quote (j : ℕ) : ℚ :=
  (([1105,2223,3353,4496,5652,6821,8005,9202,10415,11642,
     12884,14142,15416,16706,18013,19338,20680,22041,23420,24818,
     26237,27676,29136,30617,32121,33648,35198,36773,38373,39999,
     41652,43333,45042,46781,48551,50353,52188,54057,55962,57904,
     59884,61904,63966,66072,68222,70420,72667,74966,77319,79729,
     82199,84730,87328,89995,92735,95552,98450,101436,104513,107688,
     110967,114357,117866,121503,125277,129199,133281,137537,141982,146634] : List ℕ).getD j 0 : ℚ) / 100000

private def rounding (e : ℕ) : ℚ := 12*(91-(e:ℚ))/(5*91*e*113)

private def toll (j : ℕ) := quote j - 1 + (edge (j+1):ℚ)/91 + rounding (edge (j+1))

private def reserve (k : ℕ) := 418*k/113
private def margin (t : ℕ) := 279 + 18*(t/11500)
private def level (k s : ℕ) := reserve k + 21*k*s/320

-- Compute the better orientation of each box at the smallest grid spacing.
private def steps (j : ℕ) :=
  let u := edge j * 113
  let w := 4*10562 - 6*279 - 2
  max ((w-3*u-4*418)*80/(21*113))
    (min ((w-4*u-3*418)*320/(3*21*113)) ((10562-279-418)*320/(21*113)))

private def rate (j : ℕ) := 1 + fine_fee false (steps j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private theorem quote_test : ∀ j : Fin 70, 0 ≤ quote j ∧
    91 / (edge (j.val+1):ℚ) ≤ ∑ i ∈ range 12, quote j ^ i / (Nat.factorial i : ℚ) := by
  decide +kernel

private theorem boxes : ∀ j : Fin 70,
    let u := edge j * 113 * 320
    let v := 418*320 + 21*113*steps j
    2 ≤ steps j ∧ steps j ≤ 1367 ∧
    ((3*u+4*v+(6*279+2)*320 ≤ 4*10562*320 ∧ u+279*320 ≤ 10562*320) ∨
     (3*v+4*u+(6*279+2)*320 ≤ 4*10562*320 ∧ v+279*320 ≤ 10562*320)) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem prices : Affordable toll rate (1/30600) (91638/100000) := by
  decide +kernel

private theorem ready {k s : ℕ} (hk : 113 ≤ k) (hs : s ≤ 1367) :
    Ready (reserve k) (21*k) s := by
  refine Or.inr ⟨13600+23*(k-113),?_,by unfold reserve; by_cases he : k = 113 <;> omega⟩
  have h₀ : (202:ℚ) ≤ (2561/2560:ℚ)^13600 := by
    rw [show (13600:ℕ) = 1700*8 by decide,pow_mul]
    exact le_trans (by norm_num : (202:ℚ) ≤ (1942/1000)^8)
      (pow_le_pow_left₀ (by norm_num) (by decide +kernel) _)
  have h₁ (r : ℕ) : 1 + (r:ℚ)/2560 ≤ (2561/2560:ℚ)^r := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,Nat.cast_nonneg (α:=ℚ) r]
  rw [pow_add]
  have hh := mul_le_mul h₀ (h₁ (23*(k-113))) (by
    exact add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    (le_trans (by norm_num) h₀)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num))
  push_cast [Nat.cast_sub hk]
  linarith only [show (113:ℚ) ≤ k by exact_mod_cast hk]

private theorem accuracy (t : ℕ) :
    2049*(t+1)^(2+4) ≤ 2^(margin t/3-1) := by
  let j := t/11500
  have h : t+1 ≤ 11500*2^j := by
    have := Nat.mul_le_mul_left 11500 (Nat.lt_two_pow_self (n:=j))
    unfold j at *
    omega
  refine le_trans (Nat.mul_le_mul_left 2049 (Nat.pow_le_pow_left h 6)) ?_
  rw [mul_pow,← mul_assoc,← pow_mul]
  refine (Nat.mul_le_mul_right _ (by decide : 2049*11500^6 ≤ 2^92)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold margin j; omega)

private theorem schedule {k t j : ℕ} (hk : 113 ≤ k) (ht : k = 113*t/10562) (hj : j ≤ 69) :
    admissible t (margin t) (edge j*k) (level k (steps j)) := by
  have hm : 113*margin t ≤ 279*k := by
    unfold margin
    by_cases h : t/11500 = 0 <;> omega
  have hv : 113*320*level k (steps j) ≤ (418*320 + 21*113*steps j)*k := by
    have he := Nat.div_mul_le_self (21*k*steps j) 320
    have he' := Nat.div_mul_le_self (418*k) 113
    unfold level reserve
    linarith only [he,he']
  have he := (boxes ⟨j,by omega⟩).2.2
  dsimp only at he
  unfold admissible
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left
    constructor <;> linarith only [Nat.mul_le_mul_right k h₁,Nat.mul_le_mul_right k h₂,
      hm,hv,hk,show 10562*k ≤ 113*t by omega]
  · right
    constructor <;> linarith only [Nat.mul_le_mul_right k h₁,Nat.mul_le_mul_right k h₂,
      hm,hv,hk,show 10562*k ≤ 113*t by omega]

private theorem mass {k t : ℕ} (hk : 113 ≤ k) (ht : k = 113*t/10562) :
    29/10 ≤ (t:ℚ)*density (through (2^(21*k))) := by
  have h := Profile.scale_floor (show 7 ≤ 21*k by omega)
  have hd : 0 ≤ density (through (2^(21*k))) :=
    (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have he : 93*(k:ℚ) ≤ t := by exact_mod_cast (show 93*k ≤ t by omega)
  push_cast at h
  linarith only [h,hd,mul_le_mul_of_nonneg_right he hd]

private theorem component {k : ℕ} (hk : 113 ≤ k) (j : ℕ) (hj : j ≤ 69)
    (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime ∧ 2^(edge (j+1)*k) < p) :
    budget Q (91*k) ≤ (91:ℚ)*k*toll j := by
  have hl : 21 ≤ edge (j+1) := by unfold edge; omega
  obtain ⟨h₀,h₁⟩ := quote_test ⟨j,by omega⟩
  refine budget_quote_at (b:=91) (l:=edge (j+1)) (ε:=rounding (edge (j+1))) (by omega) (by omega)
    (by unfold edge; omega) ?_ h₀ h₁ hp
  have he : (0:ℚ) < edge (j+1) := by exact_mod_cast (show 0 < edge (j+1) by omega)
  have he' : (edge (j+1):ℚ) ≤ 91 := by exact_mod_cast (show edge (j+1) ≤ 91 by unfold edge; omega)
  have hk' : (113:ℚ) ≤ k := by exact_mod_cast hk
  unfold rounding
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hk' (sub_nonneg.mpr he')]

private theorem slice {k n a x j : ℕ} (hk : 113 ≤ k) (ht : k = 113*Nat.log 2 n/10562)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x)
    (hj : j ≤ 69) (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime ∧ p ≤ 2^(edge j*k)) :
    let A := sift (through (2^(21*k))) a (a+x)
    let M := (x:ℚ)*density (through (2^(21*k)))
    let w := weight 91 k
    (∑ p ∈ Q, w p*(A.filter (p ∣ ·)).card) ≤ rate j*M*(∑ p ∈ Q, w p/p) + 1/30600*M := by
  intro A M w
  let t := Nat.log 2 n
  let S := through (2^(21*k))
  let D := 2^(level k (steps j))
  have hw : ∀ p, 0 ≤ w p ∧ |w p| ≤ 1 := weight_bounds (b:=91) (by norm_num) (by omega)
  have hD : 2^(reserve k + 21*k*steps j/320) ≤ D := le_rfl
  have had : admissible t (margin t+0) (edge j*k) (level k (steps j)) := schedule hk ht hj
  have hr := ap_divisor_remainder_power (q:=1) (b:=a) (c:=a) (w:=w) (r:=0) (z:=2)
    (by unfold margin; omega : 279 ≤ margin t) hn ha (by simpa using hb) (by simpa using hx)
    (by decide) le_rfl (by omega) (by simp) (by intros; simp) (accuracy t) had
    (P:=Q) (fun p h => ⟨(hp p h).1.one_lt,(hp p h).2,Nat.coprime_one_right _⟩)
    (fun p _ => (hw p).2)
  have hs := boxes ⟨j,by omega⟩
  have hu := (aggregate_profile_at 1 (ready hk hs.2.1) a x D (by omega) hs.1 hD Q w
    (fun p _ => (hw p).1) S (fun _ h =>
      ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩)
    (fun _ _ => Nat.coprime_one_right _)).2
  have hq : (∑ p ∈ Q, w p*(A.filter (p ∣ ·)).card) ≤ B a x Q w 1 S := by
    unfold B
    refine sum_le_sum (fun p h => mul_le_mul_of_nonneg_left ?_ (hw p).1)
    rw [mul_one]
    exact_mod_cast quotient_card (hp p h).1.pos
  refine (hq.trans hu).trans (add_le_add ?_ (hr.trans ?_))
  · unfold rate X
    change _ ≤ _ * ((x:ℚ)*density S) * _
    exact le_of_eq (by ring)
  · have ht' : (10562:ℚ) ≤ t := by exact_mod_cast (show 10562 ≤ t by unfold t; omega)
    have hmass : 29/10 ≤ (t:ℚ)*density S := mass hk ht
    change (x:ℚ)/(t:ℚ)^2 ≤ 1/30600*((x:ℚ)*density S)
    rw [div_le_iff₀ (pow_pos (by linarith : (0:ℚ) < t) 2)]
    have he : 30600 ≤ (t:ℚ)^2*density S := by
      linarith only [mul_le_mul ht' hmass (by norm_num) (Nat.cast_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) x)]

private theorem charge {k n a x : ℕ} (hk : 113 ≤ k) (ht : k = 113*Nat.log 2 n/10562)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    let A := sift (through (2^(21*k))) a (a+x)
    let M := (x:ℚ)*density (through (2^(21*k)))
    ((∑ m ∈ A, loss (21*k) (91*k) m : ℕ):ℚ) ≤ 91*k*(91638/100000:ℚ)*M := by
  intro A M
  let P := shell (21*k) (91*k)
  let f := fun p => weight 91 k p * (A.filter (p ∣ ·)).card
  have hm : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  have hp : ∀ p ∈ P, p.Prime ∧ 2^(21*k) < p ∧ p ≤ 2^(91*k) := fun p h =>
    ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩
  have hu : Antitone edge := by intro i j hij; unfold edge; omega
  have hs : (∑ p ∈ P, f p) ≤ 91638/100000*M := by
    refine weighted_total (b:=91) (l:=21) (by norm_num) (by omega) prices hu rfl rfl (component hk) hm hp ?_
    intro j hj Q hq htop
    exact slice hk ht hn ha hb hx hj Q (fun p h => ⟨(hp p (hq h)).1,htop p h⟩)
  have he : ((∑ m ∈ A, loss (21*k) (91*k) m : ℕ):ℚ) = 91*(k:ℚ)*(∑ p ∈ P, f p) := by
    have hk0 : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
    rw [incidence,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    dsimp [f,weight]
    push_cast
    field_simp
  rw [he,mul_assoc (91*(k:ℚ)) (91638/100000) M]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

private theorem lower {k n a x : ℕ} (hk : 113 ≤ k) (ht : k = 113*Nat.log 2 n/10562)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    let S := through (2^(21*k))
    let A := (sift S a (a+x)).filter Squarefree
    (98849/100000:ℚ)*((x:ℚ)*density S) ≤ A.card := by
  intro S A
  let t := Nat.log 2 n
  let z := 2^(21*k)
  let M := (x:ℚ)*density S
  have hwidth : 2^(reserve k + 21*k*1367/320) ≤ (x:ℚ) := by
    exact_mod_cast (Nat.pow_le_of_le_log hn.ne' (by unfold reserve; omega :
      reserve k + 21*k*1367/320 ≤ Nat.log 2 n)).trans hx
  have hs := (fine_profile_at (ready hk (le_refl 1367)) (by omega)
    a (a+x) x (by decide) (aligned_add a x) hwidth S (fun _ h =>
      ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩)).1
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  have h₁ : (988498/1000000:ℚ)*M ≤ (sift S a (a+x)).card :=
    (mul_le_mul_of_nonneg_right (by decide +kernel : (988498/1000000:ℚ) ≤ 1-fine_fee true 1367)
      hM).trans hs
  have hsub : sift S a (a+x) ⊆ A ∪ (Repeated.hits n z n).image Repeated.reconstruct := by
    intro m hm
    obtain ⟨hi,hfree⟩ := mem_filter.mp hm
    have hw : m ∈ sift S (n^2) (n^2+2*n) := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨ha.trans_lt (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans hb⟩,hfree⟩
    rcases mem_union.mp (Repeated.lost_covered n z hw) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,(mem_filter.mp h).2⟩)
    · exact mem_union_right _ h
  have h₂ : ((sift S a (a+x)).card:ℚ) ≤ A.card + ((Repeated.hits n z n).card:ℚ) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have h₃ : z * (Repeated.hits n z n).card ≤ 4*x := by
    have hz : z^3 ≤ n := by
      unfold z
      rw [← pow_mul]
      exact Nat.pow_le_of_le_log hn.ne' (by omega)
    have hh := Repeated.joint_bound n z (by unfold z; positivity)
    omega
  have grow (i : ℕ) (hi : 32 ≤ i) : 10000000*i ≤ 2^i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ]; omega
  have hz : 1000000*t ≤ z := by
    exact le_trans (by unfold t; omega) (grow (21*k) (by omega))
  have h₄ : 1000000*(t:ℚ)*(Repeated.hits n z n).card ≤ 4*x := by
    exact_mod_cast (Nat.mul_le_mul_right _ hz).trans h₃
  have ht0 : (0:ℚ) < t := by exact_mod_cast (show 0 < t by unfold t; omega)
  have h₅ : 29/10 ≤ (t:ℚ)*density S := mass hk ht
  have h₆ : ((Repeated.hits n z n).card:ℚ) ≤ M/500000 := by
    apply le_of_mul_le_mul_left _ ht0
    unfold M
    linarith only [h₄,mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α:=ℚ) x)]
  change (98849/100000:ℚ)*M ≤ A.card
  linarith only [h₁,h₂,h₆,hM]

end Legendre.Two.Early

namespace Legendre.Two
open Rough WeightedLabels

/-- On every segment of length x ≥ n inside the strict square interval,
at least x/(920 ⌊log₂ n⌋) labels are squarefree P₂s with least prime
factor greater than n^(2/9). -/
theorem early_segment_P2 {n a x : ℕ} (ht : 10562 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    x ≤ 920 * Nat.log 2 n * (shortGood n a x 2 9).card := by
  let t := Nat.log 2 n
  let k := 113*t/10562
  let S := through (2^(21*k))
  let A := (sift S a (a+x)).filter Squarefree
  let B := A.filter (fun m => ¬m.primeFactorsList.length ≤ 2)
  let G := shortGood n a x 2 9
  let M := (x:ℚ)*density S
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at ht)
  have hk : 113 ≤ k := by unfold k t; omega
  have hu : n < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hcost : (273*k-2*(t+1))*B.card ≤ ∑ m ∈ A, loss (21*k) (91*k) m := by
    refine excess (R:=(t+1)*2) (by omega) ?_
    intro m hm
    obtain ⟨hi,hs⟩ := mem_filter.mp hm
    obtain ⟨hi,hfree⟩ := mem_filter.mp hi
    refine ⟨hs,hfree,?_⟩
    rw [pow_mul]
    exact (mem_Ioc.mp hi).2.trans (hb.trans
      ((by nlinarith : n^2+2*n ≤ (n+1)^2).trans (Nat.pow_le_pow_left hu 2)))
  have hbad : 9537*k*B.card ≤ 113*∑ m ∈ sift S a (a+x), loss (21*k) (91*k) m := by
    have hs : 9537*k ≤ 113*(273*k-2*(t+1)) := by
      by_cases he : k = 113 <;> unfold k at he hk ⊢ <;> omega
    refine (Nat.mul_le_mul_right _ hs).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (hcost.trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)))
  have hh := Early.charge hk rfl hn ha hb hx
  have hbad' : 9537*(k:ℚ)*B.card ≤ 113*(91*k*(91638/100000:ℚ)*M) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℚ) ≤ 113))
    exact_mod_cast hbad
  have hm : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  have hB : (B.card:ℚ) ≤ 98811/100000*M := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < k by exact_mod_cast (show 0 < k by omega))
    linarith only [hbad',mul_nonneg (Nat.cast_nonneg (α:=ℚ) k) hm]
  have hc : A ⊆ G ∪ B := by
    intro m hm
    by_cases h : m.primeFactorsList.length ≤ 2
    · obtain ⟨hi,hs⟩ := mem_filter.mp hm
      obtain ⟨hi,hfree⟩ := mem_filter.mp hi
      refine mem_union_left _ (mem_filter.mpr ⟨hi,hs,h,?_⟩)
      have hm' : 1 < m := (Nat.one_le_pow _ _ hn).trans_lt (ha.trans_lt (mem_Ioc.mp hi).1)
      have hp := Nat.minFac_prime hm'.ne'
      have hmin : 2^(21*k) < m.minFac := by
        by_contra! hh
        exact hfree _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hh⟩,hp⟩) (Nat.minFac_dvd m)
      refine (Nat.pow_lt_pow_left hu (by decide : 2 ≠ 0)).trans_le
        (le_trans ?_ (Nat.pow_le_pow_left hmin.le 9))
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,h⟩)
  have hc' : (A.card:ℚ) ≤ G.card+B.card := by
    exact_mod_cast (card_le_card hc).trans (card_union_le _ _)
  have hA : (98849/100000:ℚ)*M ≤ A.card := Early.lower hk rfl hn ha hb hx
  have hg : M ≤ 2650*G.card := by linarith only [hA,hB,hc']
  have hd : 29/10 ≤ (t:ℚ)*density S := Early.mass hk rfl
  have he : (x:ℚ) ≤ 920*t*(G.card:ℚ) := by
    unfold M at hg
    linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℚ) t),
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℚ) x),Nat.cast_nonneg (α:=ℚ) x]
  exact_mod_cast he

/-- Every square window from n = 2^10562 contains a prime or a product
of two distinct primes. All its prime factors exceed n^(2/9). -/
theorem early_squarefree_P2 (n : ℕ) (hn : 10562 ≤ Nat.log 2 n) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ Squarefree m ∧
      m.primeFactorsList.length ≤ 2 ∧ n^2 < m.minFac^9 := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
  have h := early_segment_P2 hn (le_refl (n^2)) (le_refl (n^2+2*n)) (by omega)
  have hc : 0 < (shortGood n (n^2) (2*n) 2 9).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at h
    omega
  obtain ⟨m,hm⟩ := card_pos.mp hc
  obtain ⟨hi,hs⟩ := mem_filter.mp hm
  exact ⟨m,(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans_lt (by nlinarith),hs⟩

end Legendre.Two
