import Legendre.ShortTwo
import Legendre.SignedSieve

/-!
# A direct squarefree P₂ sieve at smaller indices

At t = ⌊log₂ n⌋ = 5600 the top weight exponent is 5372 and the
sieving exponent is 1264. Scale every edge with the top exponent k,
rounding up to keep the logarithm quotes valid. The distribution and
sieve estimates each allow one bit for that rounding.
-/

open Finset
namespace Legendre.Two.Early
open Rough LinearSieve Reciprocal WeightedLabels WeightedShell

private def edge (j : ℕ) := 5372 - 4108*j/220
private def cut (k j : ℕ) := (edge j*k + 5371)/5372

private theorem anti (k : ℕ) : Antitone (cut k) := by
  intro i j hij
  have he : edge j ≤ edge i := by unfold edge; omega
  have := Nat.mul_le_mul_right k he
  unfold cut
  omega

private theorem first (k : ℕ) : cut k 0 = k := by
  unfold cut
  rw [show edge 0 = 5372 by decide]
  omega

private theorem ends {k : ℕ} (hk : 5372 ≤ k) :
    1264*k ≤ 5372*cut k 220 ∧ 5372*cut k 220 ≤ 1265*k := by
  unfold cut
  rw [show edge 220 = 1264 by decide]
  omega

-- Regenerate with python3 scripts/early_quotes.py. The kernel checks each entry below.
private def quote (j : ℕ) : ℚ :=
  (([336,692,1048,1388,1747,2107,2450,2813,3178,3524,
     3891,4260,4610,4981,5353,5708,6083,6459,6817,7197,
     7578,7940,8323,8708,9075,9463,9852,10223,10615,11009,
     11384,11781,12180,12559,12961,13364,13748,14155,14563,14951,
     15363,15776,16169,16586,17004,17402,17824,18248,18651,19078,
     19507,19915,20347,20782,21218,21633,22073,22515,22936,23382,
     23829,24256,24707,25161,25593,26051,26511,26949,27413,27879,
     28323,28794,29266,29716,30194,30673,31129,31613,32100,32563,
     33054,33547,34017,34515,35016,35493,35998,36507,36990,37504,
     38020,38511,39032,39556,40055,40584,41116,41623,42161,42701,
     43216,43763,44312,44835,45391,45949,46481,47046,47613,48184,
     48728,49306,49886,50440,51027,51618,52181,52779,53380,53953,
     54562,55174,55758,56377,57001,57595,58226,58861,59467,60110,
     60757,61374,62029,62689,63318,63987,64660,65302,65983,66670,
     67325,68021,68721,69390,70100,70816,71498,72224,72955,73652,
     74394,75141,75853,76612,77375,78104,78880,79661,80407,81201,
     82000,82764,83577,84396,85222,86010,86850,87696,88505,89366,
     90234,91063,91947,92838,93689,94596,95511,96385,97317,98257,
     99156,100114,101082,102006,102992,103988,104940,105955,106981,107963,
     109009,110067,111079,112159,113251,114296,115411,116539,117620,118773,
     119940,121058,122252,123460,124618,125856,127108,128310,129594,130895,
     132144,133478,134831,136130,137519,138928,140282,141730,143200,144692] : List ℕ).getD j 0 : ℚ) / 100000

private def rounding (e : ℕ) : ℚ := 12*(5372-(e:ℚ))/(5*5372*e)

private def toll (j : ℕ) := quote j - 1 + ((edge (j+1):ℚ)+1)/5372 + rounding (edge (j+1))

private def reserve (k : ℕ) := 286*k/5372
private def margin (t : ℕ) := 76 + 4*(t/5931)
private def level (k s : ℕ) := reserve k + cut k 220*s/320

-- Optimize the orientation of each box, allowing for rounding at both ends.
private def upper (j : ℕ) := min 5372 (edge j+1)
private def steps (j : ℕ) :=
  let u := upper j
  let w := 4*5600 - 12*(76-8) - 4
  max ((w-3*u-4*286)*80/1265)
    (min ((w-4*u-3*286)*320/(3*1265)) ((5372-286)*320/1265))

private def rate (j : ℕ) := 1 + fine_fee false (steps j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9200000 in
private theorem quote_test : ∀ j : Fin 220, 0 ≤ quote j ∧
    5372 / (edge (j.val+1):ℚ) ≤ ∑ i ∈ range 12, quote j ^ i / (Nat.factorial i : ℚ) := by
  decide +kernel

private theorem boxes : ∀ j : Fin 220,
    let u := upper j * 320
    let v := 286*320 + 1265*steps j
    2 ≤ steps j ∧ steps j ≤ 1344 ∧
    ((3*u+4*v+(12*(76-8)+4)*320 ≤ 4*5600*320 ∧ u+3*76*320 ≤ 5600*320) ∨
     (3*v+4*u+(12*(76-8)+4)*320 ≤ 4*5600*320 ∧ v+3*76*320 ≤ 5600*320)) := by
  decide +kernel

set_option maxHeartbeats 7400000 in
private theorem prices : Affordable toll rate (1/127000) (90131/100000) 219 := by
  decide +kernel

private theorem ready {k s : ℕ} (hk : 5372 ≤ k) (hs : s ≤ 1344) :
    Ready (reserve k) (cut k 220) s .rankin := by
  refine Or.inr ⟨11968+(k-5372),?_,by
    simp only [reserve,Seed.bits]
    have hmin : 286 ≤ 286*k/5372 := by omega
    by_cases h : k < 5391 <;> omega⟩
  have h₀ : (213/2:ℚ) ≤ (2561/2560:ℚ)^11968 := by
    rw [show (11968:ℕ) = 1496*8 by decide,pow_mul]
    exact le_trans (by norm_num : (213/2:ℚ) ≤ (1793/1000)^8)
      (pow_le_pow_left₀ (by norm_num) (by decide +kernel) _)
  have h₁ (r : ℕ) : 1 + (r:ℚ)/2560 ≤ (2561/2560:ℚ)^r := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,Nat.cast_nonneg (α:=ℚ) r]
  rw [pow_add]
  have hh := mul_le_mul h₀ (h₁ (k-5372)) (by
    exact add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    (le_trans (by norm_num) h₀)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num))
  push_cast [Nat.cast_sub hk]
  linarith only [show (5372:ℚ) ≤ k by exact_mod_cast hk,
    show 5372*(cut k 220:ℚ) ≤ 1265*k by exact_mod_cast (ends hk).2]

private theorem accuracy (t : ℕ) :
    1024*(t+2048)*(t+1)^2*(44000*t) ≤ 2^(margin t) := by
  let j := t/5931
  have h : t+1 ≤ 5931*2^j := by
    have := Nat.mul_le_mul_left 5931 (Nat.lt_two_pow_self (n:=j))
    unfold j at *
    omega
  have hh : t+2048 ≤ (5931+2048)*2^j := by
    have : 0 < 2^j := by positivity
    omega
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1024 hh)
    (Nat.pow_le_pow_left h 2)) (Nat.mul_le_mul_left 44000 (Nat.le_of_succ_le h))) ?_
  calc
    _ = 1024*(5931+2048)*5931^2*(44000*5931)*(2^j)^4 := by ring
    _ ≤ 2^76*(2^j)^4 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [←pow_mul,←pow_add,mul_comm j]; rfl

private theorem schedule {k t j : ℕ} (hk : 5372 ≤ k) (ht : k = 5372*t/5600) (hj : j ≤ 219) :
    boxRange t (margin t) 0 (cut k j) (level k (steps j)) := by
  have hm : 5372*margin t ≤ 76*k ∧ 5372*(margin t-8) ≤ 68*k := by
    unfold margin
    by_cases h : t/5931 = 0 <;> omega
  have hu : 5372*cut k j ≤ upper j*k := by
    have h : cut k j ≤ k := (anti k (Nat.zero_le j)).trans_eq (first k)
    unfold upper
    rcases le_total 5372 (edge j+1) with hh|hh
    · rw [min_eq_left hh]
      omega
    · rw [min_eq_right hh,Nat.add_mul,one_mul]
      unfold cut
      omega
  have hv : 5372*320*level k (steps j) ≤ (286*320 + 1265*steps j)*k := by
    have he := Nat.div_mul_le_self (cut k 220*steps j) 320
    have he' := Nat.div_mul_le_self (286*k) 5372
    unfold level reserve
    linarith only [he,he',Nat.mul_le_mul_right (steps j) (ends hk).2]
  have he := (boxes ⟨j,by omega⟩).2.2
  dsimp only at he
  unfold boxRange
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left
    constructor <;> linarith only [Nat.mul_le_mul_right k h₁,Nat.mul_le_mul_right k h₂,
      hm.1,hm.2,hu,hv,hk,show 5600*k ≤ 5372*t by omega]
  · right
    constructor <;> linarith only [Nat.mul_le_mul_right k h₁,Nat.mul_le_mul_right k h₂,
      hm.1,hm.2,hu,hv,hk,show 5600*k ≤ 5372*t by omega]

private theorem mass {k t : ℕ} (hk : 5372 ≤ k) (ht : k = 5372*t/5600) :
    29/10 ≤ (t:ℚ)*density (through (2^(cut k 220))) := by
  have ⟨hl,hu⟩ := ends hk
  have h := Profile.scale_floor (show 7 ≤ cut k 220 by omega)
  have hd : 0 ≤ density (through (2^(cut k 220))) :=
    (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have he : 5600*(cut k 220:ℚ) ≤ 1265*t := by
    exact_mod_cast (show 5600*cut k 220 ≤ 1265*t by omega)
  linarith only [h,hd,mul_le_mul_of_nonneg_right he hd]

private theorem component {k : ℕ} (hk : 5372 ≤ k) (j : ℕ) (hj : j ≤ 219)
    (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime ∧ 2^(cut k (j+1)*1) < p) :
    budget Q (k*1) ≤ (k:ℚ)*((1:ℕ):ℚ)*toll j := by
  let e := edge (j+1)
  let l := cut k (j+1)
  have hl : e ≤ l := by
    have hh := Nat.mul_le_mul_left e hk
    change e ≤ (e*k+5371)/5372
    omega
  have hlo : 0 < e := by unfold e edge; omega
  have hhi : e ≤ 5372 := Nat.sub_le _ _
  have hlk : l ≤ k := (anti k (Nat.zero_le _)).trans_eq (first k)
  have hleft : (e:ℚ)*k ≤ 5372*l := by
    exact_mod_cast (show e*k ≤ 5372*((e*k+5371)/5372) by omega)
  have hright : 5372*(l:ℚ) ≤ ((e:ℚ)+1)*k := by
    exact_mod_cast (show 5372*((e*k+5371)/5372) ≤ (e+1)*k by rw [Nat.add_mul,one_mul]; omega)
  have he : (0:ℚ) < e := by exact_mod_cast hlo
  have he' : (e:ℚ) ≤ 5372 := by exact_mod_cast hhi
  have hl' : (e:ℚ) ≤ l := by exact_mod_cast hl
  have hk' : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨h₀,h₁⟩ := quote_test ⟨j,by omega⟩
  have ht : (k:ℚ)/l ≤ 5372/(e:ℚ) := by
    rw [div_le_div_iff₀ (he.trans_le hl') he,mul_comm]
    exact hleft
  have hr : 12*((k:ℚ)-l) ≤ 5*rounding e*k*l*((1:ℕ):ℚ) := by
    unfold rounding
    push_cast
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hleft he.le,
      mul_le_mul_of_nonneg_right hl' (mul_nonneg (sub_nonneg.mpr he') hk'.le)]
  refine (budget_quote_at (hlo.trans_le hl) (by decide : 0 < 1) hlk hr h₀ (ht.trans h₁) hp).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add_left (add_le_add_right ((div_le_div_iff₀ hk' (by norm_num : (0:ℚ) < 5372)).mpr
    (by rw [mul_comm]; exact hright)) _) _

private theorem slice {k n a x j : ℕ} (hk : 5372 ≤ k) (ht : k = 5372*Nat.log 2 n/5600)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x)
    (hj : j ≤ 219) (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime ∧ p ≤ 2^(cut k j)) :
    let A := sift (through (2^(cut k 220))) a (a+x)
    let M := (x:ℚ)*density (through (2^(cut k 220)))
    let w := weight k 1
    (∑ p ∈ Q, w p*(A.filter (p ∣ ·)).card) ≤ rate j*M*(∑ p ∈ Q, w p/p) + 1/127000*M := by
  intro A M w
  have hl := (ends hk).1
  let t := Nat.log 2 n
  let S := through (2^(cut k 220))
  let D := 2^(level k (steps j))
  have hw : ∀ p, 0 ≤ w p ∧ |w p| ≤ 1 := weight_bounds (b:=k) (by positivity) (by decide)
  have hD : 2^(reserve k + cut k 220*steps j/320) ≤ D := le_rfl
  have had : boxRange t (margin t) 0 (cut k j) (level k (steps j)) := schedule hk ht hj
  have hr := ap_divisor_remainder_at (q:=1) (b:=a) (c:=a) (w:=w) (r:=0) (scale:=44000*t)
    (by unfold t; omega)
    (by unfold margin; omega : 40 ≤ margin t) hn ha (by simpa using hb) (by simpa using hx)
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
  · have ht' : (0:ℚ) < t := by exact_mod_cast (show 0 < t by unfold t; omega)
    have hmass : 29/10 ≤ (t:ℚ)*density S := mass hk ht
    change (x:ℚ)/((44000*t:ℕ):ℚ) ≤ 1/127000*((x:ℚ)*density S)
    push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α:=ℚ) x),
      Nat.cast_nonneg (α:=ℚ) x]

private theorem charge {k n a x : ℕ} (hk : 5372 ≤ k) (ht : k = 5372*Nat.log 2 n/5600)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    let A := sift (through (2^(cut k 220))) a (a+x)
    let M := (x:ℚ)*density (through (2^(cut k 220)))
    ((∑ m ∈ A, loss (cut k 220) k m : ℕ):ℚ) ≤ k*(90131/100000:ℚ)*M := by
  intro A M
  let P := shell (cut k 220) k
  let f := fun p => weight k 1 p * (A.filter (p ∣ ·)).card
  have hm : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  have hp : ∀ p ∈ P, p.Prime ∧ 2^(cut k 220) < p ∧ p ≤ 2^k := fun p h =>
    ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩
  have hk0 : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hs : (∑ p ∈ P, f p) ≤ 90131/100000*M := by
    refine weighted_total (b:=k) (l:=cut k 220) (k:=1) (P:=P) hk0 (by decide) prices
      (anti k) (first k) rfl (component hk) hm (by simpa only [Nat.mul_one] using hp) ?_
    intro j hj Q hq htop
    simp only [Nat.mul_one] at htop
    exact slice hk ht hn ha hb hx hj Q (fun p h => ⟨(hp p (hq h)).1,htop p h⟩)
  have he : ((∑ m ∈ A, loss (cut k 220) k m : ℕ):ℚ) = (k:ℚ)*(∑ p ∈ P, f p) := by
    rw [incidence,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    dsimp [f,weight]
    rw [Nat.mul_one]
    push_cast
    field_simp
  rw [he,mul_assoc (k:ℚ) (90131/100000) M]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

private theorem lower {k n a x : ℕ} (hk : 5372 ≤ k) (ht : k = 5372*Nat.log 2 n/5600)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    let S := through (2^(cut k 220))
    let A := (sift S a (a+x)).filter Squarefree
    (98630/100000:ℚ)*((x:ℚ)*density S) ≤ A.card := by
  intro S A
  have ⟨hl,hu⟩ := ends hk
  let t := Nat.log 2 n
  let z := 2^(cut k 220)
  let M := (x:ℚ)*density S
  have hwidth : 2^(reserve k + cut k 220*1344/320) ≤ (x:ℚ) := by
    exact_mod_cast (Nat.pow_le_of_le_log hn.ne' (by unfold reserve; omega :
      reserve k + cut k 220*1344/320 ≤ Nat.log 2 n)).trans hx
  have hs := (fine_profile_at (ready hk (le_refl 1344)) (by omega)
    a (a+x) x (by decide) (aligned_add a x) hwidth S (fun _ h =>
      ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩)).1
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  have h₁ : (986311/1000000:ℚ)*M ≤ (sift S a (a+x)).card :=
    (mul_le_mul_of_nonneg_right (by decide +kernel : (986311/1000000:ℚ) ≤ 1-fine_fee true 1344)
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
    exact le_trans (by unfold t; omega) (grow (cut k 220) (by omega))
  have h₄ : 1000000*(t:ℚ)*(Repeated.hits n z n).card ≤ 4*x := by
    exact_mod_cast (Nat.mul_le_mul_right _ hz).trans h₃
  have ht0 : (0:ℚ) < t := by exact_mod_cast (show 0 < t by unfold t; omega)
  have h₅ : 29/10 ≤ (t:ℚ)*density S := mass hk ht
  have h₆ : ((Repeated.hits n z n).card:ℚ) ≤ M/500000 := by
    apply le_of_mul_le_mul_left _ ht0
    unfold M
    linarith only [h₄,mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α:=ℚ) x)]
  change (98630/100000:ℚ)*M ≤ A.card
  linarith only [h₁,h₂,h₆,hM]

end Legendre.Two.Early

namespace Legendre.Two
open Rough WeightedLabels Early

/-- On every segment of length x ≥ n inside the strict square interval,
at least x/(920 ⌊log₂ n⌋) labels are squarefree P₂s with least prime
factor greater than n^(2/9). -/
theorem early_segment_P2 {n a x : ℕ} (ht : 5600 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    x ≤ 920 * Nat.log 2 n * (shortGood n a x 2 9).card := by
  let t := Nat.log 2 n
  let k := 5372*t/5600
  let S := through (2^(cut k 220))
  let A := (sift S a (a+x)).filter Squarefree
  let B := A.filter (fun m => ¬m.primeFactorsList.length ≤ 2)
  let G := shortGood n a x 2 9
  let M := (x:ℚ)*density S
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at ht)
  have hk : 5372 ≤ k := by unfold k t; omega
  have hl := (ends hk).1
  have hu : n < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hscale : k = 5372*t/5600 := rfl
  have hcost : (3*k-2*(t+1))*B.card ≤ ∑ m ∈ A, loss (cut k 220) k m := by
    refine excess (R:=(t+1)*2) (by omega) ?_
    intro m hm
    obtain ⟨hi,hs⟩ := mem_filter.mp hm
    obtain ⟨hi,hfree⟩ := mem_filter.mp hi
    refine ⟨hs,hfree,?_⟩
    rw [pow_mul]
    exact (mem_Ioc.mp hi).2.trans (hb.trans
      ((by nlinarith : n^2+2*n ≤ (n+1)^2).trans (Nat.pow_le_pow_left hu 2)))
  have hbad : 4911*k*B.card ≤ 5372*∑ m ∈ sift S a (a+x), loss (cut k 220) k m := by
    have hs : 4911*k ≤ 5372*(3*k-2*(t+1)) := by
      unfold k at hk ⊢
      omega
    refine (Nat.mul_le_mul_right _ hs).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (hcost.trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)))
  have hh := Early.charge hk rfl hn ha hb hx
  have hbad' : 4911*(k:ℚ)*B.card ≤ 5372*(k*(90131/100000:ℚ)*M) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℚ) ≤ 5372))
    exact_mod_cast hbad
  have hm : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  have hB : (B.card:ℚ) ≤ 98592/100000*M := by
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
      have hmin : 2^(cut k 220) < m.minFac := by
        by_contra! hh
        exact hfree _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hh⟩,hp⟩) (Nat.minFac_dvd m)
      refine (Nat.pow_lt_pow_left hu (by decide : 2 ≠ 0)).trans_le
        (le_trans ?_ (Nat.pow_le_pow_left hmin.le 9))
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,h⟩)
  have hc' : (A.card:ℚ) ≤ G.card+B.card := by
    exact_mod_cast (card_le_card hc).trans (card_union_le _ _)
  have hA : (98630/100000:ℚ)*M ≤ A.card := Early.lower hk rfl hn ha hb hx
  have hg : M ≤ 2650*G.card := by linarith only [hA,hB,hc']
  have hd : 29/10 ≤ (t:ℚ)*density S := Early.mass hk rfl
  have he : (x:ℚ) ≤ 920*t*(G.card:ℚ) := by
    unfold M at hg
    linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℚ) t),
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℚ) x),Nat.cast_nonneg (α:=ℚ) x]
  exact_mod_cast he

/-- Every square window from n = 2^5600 contains a prime or a product
of two distinct primes. All its prime factors exceed n^(2/9). -/
theorem early_squarefree_P2 (n : ℕ) (hn : 5600 ≤ Nat.log 2 n) :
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
