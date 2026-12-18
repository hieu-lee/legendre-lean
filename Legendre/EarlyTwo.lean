import Legendre.ShortTwo
import Legendre.SignedSieve
import Legendre.EulerProfile
import Legendre.EulerRH

/-!
# A direct squarefree P₂ sieve at smaller indices

At t = ⌊log₂ n⌋ = 1413 the top weight exponent is 1317 and the
sieving exponent is 336. The slices use the Euler-scale aggregate sieve
with Schoenfeld's Mertens product (`EulerSieve.rhScale`), whose reserve is
only 7k/1317 + ⌈s/2560⌉ bits. Schoenfeld's bound enters as the hypothesis
`SchoenfeldPsi`, which `Legendre.EarlyTwoRH` discharges. Scale every edge
with the top exponent k, rounding up to keep the logarithm quotes valid.
The distribution and sieve estimates each allow one bit for that rounding.

Each slice has its own frequency margin and sieve precision. Its
remainder is charged at the largest Richert weight in the slice, so the
slices of the largest primes need the least accuracy.
-/

open Finset
namespace Legendre.Two.Early
open Rough LinearSieve Reciprocal WeightedLabels WeightedShell ExplicitMertens

private def edge (j : ℕ) := 1317 - 981*j/300
private def cut (k j : ℕ) := (edge j*k + 1316)/1317

private theorem anti (k : ℕ) : Antitone (cut k) := by
  intro i j hij
  have he : edge j ≤ edge i := by unfold edge; omega
  have := Nat.mul_le_mul_right k he
  unfold cut
  omega

private theorem first (k : ℕ) : cut k 0 = k := by
  unfold cut
  rw [show edge 0 = 1317 by decide]
  omega

private theorem ends {k : ℕ} (hk : 1317 ≤ k) :
    336*k ≤ 1317*cut k 300 ∧ 1317*cut k 300 ≤ 337*k := by
  unfold cut
  rw [show edge 300 = 336 by decide]
  omega

-- Regenerate with python3 scripts/early_schedule.py. The kernel checks each entry below.
private def quote (j : ℕ) : ℚ :=
  (([229,457,686,992,1223,1454,1685,1994,2227,2460,
     2694,3007,3242,3477,3792,4029,4266,4504,4823,5062,
     5302,5542,5864,6106,6348,6672,6916,7160,7405,7733,
     7979,8226,8474,8805,9054,9304,9554,9889,10141,10393,
     10731,10985,11239,11494,11836,12093,12350,12608,12953,13213,
     13473,13821,14083,14346,14609,14961,15226,15492,15758,16114,
     16382,16651,17010,17280,17552,17823,18187,18461,18735,19010,
     19378,19655,19933,20211,20584,20864,21145,21521,21804,22087,
     22372,22752,23039,23326,23614,23999,24289,24580,24969,25262,
     25556,25850,26245,26541,26839,27137,27536,27837,28138,28541,
     28845,29149,29454,29863,30171,30479,30788,31203,31514,31827,
     32141,32560,32876,33193,33617,33937,34257,34578,35008,35332,
     35657,35983,36419,36748,37077,37518,37850,38183,38518,38965,
     39302,39640,39979,40433,40775,41118,41462,41923,42270,42618,
     43085,43436,43788,44142,44615,44971,45329,45688,46169,46531,
     46895,47381,47748,48116,48485,48979,49352,49726,50101,50603,
     50982,51362,51871,52254,52639,53025,53543,53933,54324,54717,
     55243,55640,56038,56438,56973,57377,57782,58325,58734,59144,
     59557,60109,60526,60944,61364,61926,62350,62776,63347,63777,
     64209,64643,65224,65662,66102,66545,67137,67584,68033,68634,
     69088,69543,70001,70614,71077,71542,72009,72635,73107,73581,
     74058,74697,75179,75663,76312,76802,77294,77789,78452,78953,
     79456,79961,80639,81150,81665,82354,82875,83398,83924,84629,
     85161,85697,86235,86957,87502,88050,88601,89340,89898,90460,
     91213,91782,92354,92929,93701,94284,94871,95461,96253,96851,
     97453,98261,98871,99485,100103,100933,101560,102191,102826,103679,
     104323,104972,105843,106502,107165,107832,108729,109407,110090,110777,
     111701,112399,113103,113811,114764,115484,116209,117185,117923,118666,
     119416,120423,121185,121954,122728,123770,124558,125353,126422,127232,
     128048,128871,129979,130819,131665,132518,133668,134539,135417,136601] : List ℕ).getD j 0 : ℚ) / 100000

/-- The frequency margin of each slice at the base index. -/
private def hm (j : ℕ) : ℕ :=
  ([48,49,50,51,53,55,56,58,60,60,
     60,59,60,59,59,59,59,59,59,59,
     59,60,60,60,60,60,60,60,60,59,
     60,59,59,59,59,59,59,60,59,60,
     60,60,60,60,60,60,60,59,59,59,
     59,59,59,59,59,60,59,60,60,60,
     60,60,60,60,61,61,59,61,61,61,
     59,61,61,60,60,60,60,60,60,60,
     61,59,61,61,61,59,61,61,59,61,
     61,60,60,60,60,60,60,60,61,59,
     61,61,61,59,61,61,61,60,61,60,
     60,60,60,60,61,60,61,61,61,61,
     61,61,61,61,61,60,61,60,60,60,
     60,60,61,61,61,61,61,61,61,61,
     61,61,61,60,60,60,60,60,61,60,
     61,61,61,61,61,61,61,61,61,60,
     61,60,60,60,60,60,61,60,61,61,
     61,60,60,60,60,60,60,61,61,60,
     60,60,60,60,60,60,60,60,60,60,
     60,60,61,61,60,60,60,60,60,60,
     61,62,61,60,61,61,61,61,61,61,
     61,60,61,61,60,61,62,61,60,61,
     61,61,61,61,61,60,61,61,61,60,
     61,62,61,60,61,61,61,61,61,61,
     61,61,61,61,61,61,62,61,61,61,
     61,61,61,61,61,61,61,61,62,61,
     62,62,61,63,62,62,61,62,62,63,
     61,62,62,62,62,62,62,62,63,62,
     62,62,62,62,63,62,62,62,62,62,
     62,62,62,62,62,62,62,62,62,62] : List ℕ).getD j 0

/-- The sieve precision of each slice. -/
private def steps (j : ℕ) : ℕ :=
  ([339,339,340,340,340,340,340,340,340,342,
     344,348,349,353,355,358,360,362,364,367,
     369,370,372,375,377,379,382,384,386,390,
     391,395,397,399,402,404,406,407,411,412,
     414,417,419,421,423,426,428,432,434,437,
     439,441,444,446,448,449,453,454,456,458,
     461,463,465,468,469,471,476,476,478,480,
     485,485,487,491,493,496,498,500,503,505,
     506,511,511,513,515,520,520,522,527,527,
     529,533,535,538,540,542,544,547,548,553,
     553,555,557,562,562,564,566,570,571,575,
     577,579,582,584,585,589,590,592,594,597,
     599,601,603,606,608,612,613,617,619,621,
     624,626,627,629,632,634,636,638,641,643,
     645,648,650,654,656,659,661,663,664,668,
     669,671,674,676,678,680,683,685,687,691,
     692,696,698,701,703,705,706,710,711,713,
     715,721,725,729,733,738,742,744,749,754,
     758,762,767,771,775,778,783,787,791,796,
     800,804,806,811,816,820,824,829,833,837,
     840,842,847,853,856,860,864,868,873,876,
     880,886,889,893,899,902,904,909,915,918,
     922,926,930,935,938,944,947,951,955,961,
     964,966,971,977,980,984,988,992,997,1000,
     1004,1009,1013,1017,1021,1026,1028,1033,1037,1042,
     1046,1050,1055,1059,1062,1066,1071,1075,1077,1083,
     1086,1090,1095,1097,1102,1106,1112,1115,1119,1121,
     1128,1131,1135,1139,1143,1148,1152,1155,1159,1164,
     1168,1172,1177,1181,1183,1188,1193,1197,1201,1206,
     1210,1214,1215,1215,1215,1215,1215,1215,1215,1215] : List ℕ).getD j 0

private def rounding (e : ℕ) : ℚ := 12*(1317-(e:ℚ))/(5*1317*e)

private def toll (j : ℕ) := quote j - 1 + ((edge (j+1):ℚ)+1)/1317 + rounding (edge (j+1))

private def margin (j t : ℕ) := hm j + (t-1413)/48
/-- The reserve of the Euler-scale aggregate sieve on a slice. -/
private def euler (k s : ℕ) := 7*k/1317 + (s+2559)/2560
private def level (k s : ℕ) := euler k s + cut k 300*s/320
private def upper (j : ℕ) := min 1317 (edge j+1)

/-- The accuracy bought by the margin of a slice. -/
private def sigma (j : ℕ) := 10*2^(hm j)/920728027870560

/-- The remainder of a slice, charged at its largest weight. -/
private def slack (j : ℕ) : ℚ :=
  ((1317-edge (j+1) : ℕ) : ℚ)/(1317*(sigma j:ℚ)*(27/10))

private def rate (j : ℕ) := 1 + fine_fee false (steps j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem quote_test : ∀ j : Fin 300, 0 ≤ quote j ∧
    1317 / (edge (j.val+1):ℚ) ≤ ∑ i ∈ range 12, quote j ^ i / (Nat.factorial i : ℚ) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem boxes : ∀ j : Fin 300,
    let u := upper j * 3200
    let v := 8*3200 + 3372*steps j
    2 ≤ steps j ∧ 40 ≤ hm j ∧ 920728027870560 ≤ 10*2^(hm j) ∧
    ((3*u+4*v+(6*(hm j-9)+4)*3200 ≤ 4*1413*3200 ∧ u+2*hm j*3200 ≤ 1413*3200) ∨
     (3*v+4*u+(6*(hm j-9)+4)*3200 ≤ 4*1413*3200 ∧ v+2*hm j*3200 ≤ 1413*3200)) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem prices : AffordableAt toll rate slack (83516/100000) 299 := by
  decide +kernel

/-- The Euler-scale budget of a slice fits in its level: the logarithmic
reserve (1/8)(1923/320)log(2l) is below 7k/1317 − 2. -/
private theorem euler_ready {k s : ℕ} (hk : 1317 ≤ k) :
    (2:ℝ)^(EulerSieve.phi (1/8) ((cut k 300 : ℕ) : ℚ) (s:ℚ)) ≤ ((2^(level k s) : ℕ) : ℝ) := by
  obtain ⟨hl, hu⟩ := ends hk
  set l := cut k 300 with hldef
  have hk' : (1317:ℝ) ≤ k := by exact_mod_cast hk
  have hlu : 1317 * (l:ℝ) ≤ 337 * k := by exact_mod_cast hu
  have hll : 336 * (k:ℝ) ≤ 1317 * l := by exact_mod_cast hl
  -- the logarithm
  have hy0 : (0:ℝ) < (l:ℝ) / (4 * (1/8)) := by
    apply div_pos _ (by norm_num); nlinarith
  have hy : (l:ℝ) / (4 * (1/8)) ≤ 674 * (k/1317) := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hlog2 : Real.log 674 ≤ 19/2 * Real.log 2 := by
    have h2 : Real.log ((674:ℝ)^2) ≤ Real.log ((2:ℝ)^19) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h2
    push_cast at h2
    linarith
  have hlog : Real.log ((l:ℝ) / (4 * (1/8))) ≤ 19/2 * 0.6931471808 + ((k:ℝ)/1317 - 1) := by
    have h1 := Real.log_le_log hy0 hy
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < k/1317 by positivity)
    linarith [Real.log_two_lt_d9]
  -- the level
  have hf : ((l*s/320 : ℕ) : ℝ) + 1 ≥ (l:ℝ) * s / 320 := by
    have := Nat.lt_div_mul_add (a := l*s) (show 0 < 320 by norm_num)
    have : ((l*s : ℕ):ℝ) < ((l*s/320 : ℕ):ℝ) * 320 + 320 := by exact_mod_cast this
    push_cast at this; linarith
  have hr : (((s+2559)/2560 : ℕ) : ℝ) ≥ (s:ℝ) / 2560 := by
    have h' : s ≤ (s+2559)/2560*2560 := by omega
    have : ((s : ℕ):ℝ) ≤ (((s+2559)/2560 : ℕ):ℝ) * 2560 := by exact_mod_cast h'
    linarith
  have he : ((7*k/1317 : ℕ) : ℝ) ≥ 7 * (k:ℝ) / 1317 - 1 := by
    have := Nat.lt_div_mul_add (a := 7*k) (show 0 < 1317 by norm_num)
    have : ((7*k : ℕ):ℝ) < ((7*k/1317 : ℕ):ℝ) * 1317 + 1317 := by exact_mod_cast this
    push_cast at this; linarith
  have hexp : EulerSieve.phi (1/8) ((l:ℕ):ℚ) (s:ℚ) ≤ (level k s : ℝ) := by
    unfold EulerSieve.phi level euler
    push_cast
    simp only [EulerSieve.capM]
    push_cast
    nlinarith [hlog, hf, hr, he, Nat.cast_nonneg (α := ℝ) s]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- A fourth power grows by at most a factor of two per unit step from 16. -/
private theorem grow (J : ℕ) : (J+16)^4 ≤ 16^4*2^J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    have h : (J+1+16)^4 ≤ 2*(J+16)^4 :=
      Nat.le.intro (k := J^4+60*J^3+1338*J^2+13116*J+47551) (by ring)
    calc
      _ ≤ 2*(J+16)^4 := h
      _ ≤ 2*(16^4*2^J) := Nat.mul_le_mul_left 2 ih
      _ = _ := by ring

private theorem accuracy {t : ℕ} (ht : 1413 ≤ t) (j : ℕ) :
    7*waveCost t*(t+2049)*(t+1)^2*(sigma j*t) ≤ 10*2^(margin j t) := by
  have hcost : waveCost t ≤ 12 := by
    have hs : 37 ≤ Nat.sqrt (t+1) := Nat.le_sqrt.mpr (by omega)
    exact Nat.succ_le_succ ((Nat.div_le_div_left hs (by decide)).trans (by decide))
  let J := (t-1413)/48
  have h₀ : 16*t ≤ 1461*(J+16) := by unfold J; omega
  have h₁ : 16*(t+1) ≤ 1462*(J+16) := by unfold J; omega
  have h₂ : 16*(t+2049) ≤ 3510*(J+16) := by unfold J; omega
  have hσ : 920728027870560*sigma j ≤ 10*2^(hm j) := by
    unfold sigma
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have hp : 16^4*(7*waveCost t*(t+2049)*(t+1)^2*t) ≤ 920728027870560*(J+16)^4 := by
    calc
      _ = 7*waveCost t*(16*(t+2049))*(16*(t+1))^2*(16*t) := by ring
      _ ≤ 7*12*(3510*(J+16))*(1462*(J+16))^2*(1461*(J+16)) := by
        gcongr
      _ = 920728027870560*(J+16)^4 := by ring
  have hq := (Nat.mul_le_mul_left 920728027870560 (grow J))
  have hr : 16^4*(7*waveCost t*(t+2049)*(t+1)^2*t) ≤ 16^4*(920728027870560*2^J) :=
    hp.trans (hq.trans_eq (by ring))
  have hs := Nat.le_of_mul_le_mul_left hr (by norm_num)
  calc
    _ = (7*waveCost t*(t+2049)*(t+1)^2*t)*sigma j := by ring
    _ ≤ (920728027870560*2^J)*sigma j := Nat.mul_le_mul_right _ hs
    _ = (920728027870560*sigma j)*2^J := by ring
    _ ≤ (10*2^(hm j))*2^J := Nat.mul_le_mul_right _ hσ
    _ = 10*2^(margin j t) := by unfold margin; rw [pow_add]; ring

private theorem schedule {k t j : ℕ} (hk : 1317 ≤ k) (ht : k = 1317*t/1413) (hj : j ≤ 299) :
    boxRange t (margin j t) 0 (cut k j) (level k (steps j)) := by
  obtain ⟨-,h40,-,he⟩ := boxes ⟨j,by omega⟩
  dsimp only at h40 he
  have hJ : 1317*((t-1413)/48) ≤ 31*(k-1317) := by
    have h₁ := Nat.div_mul_le_self (t-1413) 48
    have h₂ : 1317*t ≤ 1413*k+1413-1 := by omega
    generalize (t-1413)/48 = J at h₁ ⊢
    rcases Nat.eq_zero_or_pos J with h₀|h₀
    · simp [h₀]
    · omega
  obtain ⟨g,hg⟩ : ∃ g, hm j = g+40 := ⟨hm j-40,by omega⟩
  obtain ⟨d,hd⟩ : ∃ d, k = 1317+d := ⟨k-1317,by omega⟩
  have hm : 1317*margin j t ≤ hm j*k ∧ 1317*(margin j t-9) ≤ (hm j-9)*k := by
    unfold margin
    rw [hg,hd]
    rw [hd,Nat.add_sub_cancel_left] at hJ
    have h₁ : 31*d ≤ g*d+40*d := by nlinarith [Nat.zero_le (g*d)]
    constructor
    · nlinarith
    · rw [show g+40+(t-1413)/48-9 = g+31+(t-1413)/48 by omega,
        show g+40-9 = g+31 by omega]
      nlinarith
  have hu : 1317*cut k j ≤ upper j*k := by
    have h : cut k j ≤ k := (anti k (Nat.zero_le j)).trans_eq (first k)
    unfold upper
    rcases le_total 1317 (edge j+1) with hh|hh
    · rw [min_eq_left hh]
      omega
    · rw [min_eq_right hh,Nat.add_mul,one_mul]
      unfold cut
      omega
  have hv : 1317*3200*level k (steps j) ≤ (8*3200 + 3372*steps j)*k := by
    have he := Nat.div_mul_le_self (cut k 300*steps j) 320
    have he' := Nat.div_mul_le_self (7*k) 1317
    have hr := Nat.div_mul_le_self (steps j+2559) 2560
    unfold level euler
    linarith only [he,he',hr,Nat.mul_le_mul_right (steps j) (ends hk).2,
      Nat.mul_le_mul_right (steps j) hk,hk]
  unfold boxRange
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left
    constructor <;> linarith only [Nat.mul_le_mul_right k h₁,Nat.mul_le_mul_right k h₂,
      hm.1,hm.2,hu,hv,hk,show 1413*k ≤ 1317*t by omega]
  · right
    constructor <;> linarith only [Nat.mul_le_mul_right k h₁,Nat.mul_le_mul_right k h₂,
      hm.1,hm.2,hu,hv,hk,show 1413*k ≤ 1317*t by omega]

private theorem mass {k t : ℕ} (hk : 1317 ≤ k) (ht : k = 1317*t/1413) :
    27/10 ≤ (t:ℚ)*density (through (2^(cut k 300))) := by
  have ⟨hl,hu⟩ := ends hk
  have h := Profile.scale_floor (show 7 ≤ cut k 300 by omega)
  have hd : 0 ≤ density (through (2^(cut k 300))) :=
    (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have he : 1413*(cut k 300:ℚ) ≤ 337*t := by
    exact_mod_cast (show 1413*cut k 300 ≤ 337*t by omega)
  linarith only [h,hd,mul_le_mul_of_nonneg_right he hd]

private theorem component {k : ℕ} (hk : 1317 ≤ k) (j : ℕ) (hj : j ≤ 299)
    (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime ∧ 2^(cut k (j+1)*1) < p) :
    budget Q (k*1) ≤ (k:ℚ)*((1:ℕ):ℚ)*toll j := by
  let e := edge (j+1)
  let l := cut k (j+1)
  have hl : e ≤ l := by
    have hh := Nat.mul_le_mul_left e hk
    change e ≤ (e*k+1316)/1317
    omega
  have hlo : 0 < e := by unfold e edge; omega
  have hhi : e ≤ 1317 := Nat.sub_le _ _
  have hlk : l ≤ k := (anti k (Nat.zero_le _)).trans_eq (first k)
  have hleft : (e:ℚ)*k ≤ 1317*l := by
    exact_mod_cast (show e*k ≤ 1317*((e*k+1316)/1317) by omega)
  have hright : 1317*(l:ℚ) ≤ ((e:ℚ)+1)*k := by
    exact_mod_cast (show 1317*((e*k+1316)/1317) ≤ (e+1)*k by rw [Nat.add_mul,one_mul]; omega)
  have he : (0:ℚ) < e := by exact_mod_cast hlo
  have he' : (e:ℚ) ≤ 1317 := by exact_mod_cast hhi
  have hl' : (e:ℚ) ≤ l := by exact_mod_cast hl
  have hk' : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨h₀,h₁⟩ := quote_test ⟨j,by omega⟩
  have ht : (k:ℚ)/l ≤ 1317/(e:ℚ) := by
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
  exact add_le_add_left (add_le_add_right ((div_le_div_iff₀ hk' (by norm_num : (0:ℚ) < 1317)).mpr
    (by rw [mul_comm]; exact hright)) _) _

private theorem scaled (a x : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) (c : ℚ) (d : ℕ) :
    B a x P (fun p => c*w p) d ∅ - X x P (fun p => c*w p)/d = c*(B a x P w d ∅ - X x P w/d) := by
  unfold B X
  have h₁ : ∑ p ∈ P, c*w p*((sift ∅ (a/(p*d)) ((a+x)/(p*d))).card:ℚ) =
      c*∑ p ∈ P, w p*((sift ∅ (a/(p*d)) ((a+x)/(p*d))).card:ℚ) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have h₂ : ∑ p ∈ P, c*w p/(p:ℚ) = c*∑ p ∈ P, w p/(p:ℚ) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [h₁,h₂]
  ring

private theorem slice (hS : SchoenfeldPsi) {k n a x j : ℕ} (hk : 1317 ≤ k) (ht : k = 1317*Nat.log 2 n/1413)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x)
    (hj : j ≤ 299) (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime ∧ p ≤ 2^(cut k j) ∧ 2^(cut k (j+1)) < p) :
    let A := sift (through (2^(cut k 300))) a (a+x)
    let M := (x:ℚ)*density (through (2^(cut k 300)))
    let w := weight k 1
    (∑ p ∈ Q, w p*(A.filter (p ∣ ·)).card) ≤ rate j*M*(∑ p ∈ Q, w p/p) + slack j*M := by
  intro A M w
  have hl := (ends hk).1
  let t := Nat.log 2 n
  let S := through (2^(cut k 300))
  let D := 2^(level k (steps j))
  obtain ⟨hs2,h40,hacc,-⟩ := boxes ⟨j,by omega⟩
  dsimp only at hs2 h40 hacc
  have ht0 : 1413 ≤ t := by unfold t; omega
  have hw : ∀ p, 0 ≤ w p ∧ |w p| ≤ 1 := weight_bounds (b:=k) (by positivity) (by decide)
  -- Every weight in the slice is at most c.
  obtain ⟨c,hcd⟩ : ∃ c : ℚ, c = ((1317-edge (j+1) : ℕ) : ℚ)/1317 := ⟨_,rfl⟩
  have hedge : edge (j+1) < 1317 := by unfold edge; omega
  have hc : 0 < c := by
    rw [hcd]
    exact div_pos (by exact_mod_cast (show 0 < 1317-edge (j+1) by omega)) (by norm_num)
  have hwc : ∀ p ∈ Q, w p ≤ c := by
    intro p hpQ
    have hcut : 1317*cut k (j+1) ≥ edge (j+1)*k := by unfold cut; omega
    have hlog : cut k (j+1) ≤ Nat.log 2 p :=
      Nat.le_log_of_pow_le (by decide) (hp p hpQ).2.2.le
    have hlog' : (edge (j+1):ℚ)*k ≤ 1317*Nat.log 2 p := by
      exact_mod_cast (show edge (j+1)*k ≤ 1317*Nat.log 2 p by omega)
    have hk0 : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    change WeightedShell.fee (k*1) p / (k*((1:ℕ):ℚ)) ≤ c
    rw [hcd]
    unfold WeightedShell.fee
    rw [Nat.cast_sub (by omega : 1317 ≥ edge (j+1)),Nat.mul_one,Nat.cast_one,mul_one,
      div_le_div_iff₀ hk0 (by norm_num)]
    by_cases hle : Nat.log 2 p ≤ k
    · rw [Nat.cast_sub hle]
      push_cast
      linarith only [hlog']
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_mul]
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hedge.le)) (Nat.cast_nonneg k)
  let w' := fun p => w p / c
  have hw' : ∀ p ∈ Q, |w' p| ≤ 1 := by
    intro p hpQ
    rw [abs_of_nonneg (div_nonneg (hw p).1 hc.le),div_le_one hc]
    exact hwc p hpQ
  have hsig : 0 < sigma j := Nat.div_pos hacc (by norm_num)
  have had : boxRange t (margin j t) 0 (cut k j) (level k (steps j)) := schedule hk ht hj
  have hr := ap_divisor_remainder_at (q:=1) (b:=a) (c:=a) (w:=w') (r:=0) (scale:=sigma j*t)
    (Nat.mul_pos hsig (by omega))
    (by unfold margin; omega : 40 ≤ margin j t) hn ha (by simpa using hb) (by simpa using hx)
    (by decide) le_rfl (by omega) (by simp) (by intros; simp)
    (accuracy ht0 j) (by omega) had
    (P:=Q) (fun p h => ⟨(hp p h).1.one_lt,(hp p h).2.1,Nat.coprime_one_right _⟩) hw'
  have hE : (∑ d ∈ Icc 1 (2^(level k (steps j))) with Nat.Coprime d 1, |B a x Q w d ∅ - X x Q w/d|) ≤
      c*(x/((sigma j*t:ℕ):ℚ)) := by
    have hww : w = fun p => c*w' p := by
      funext p
      exact (mul_div_cancel₀ (w p) hc.ne').symm
    rw [hww]
    simp only [scaled,abs_mul,abs_of_pos hc,← mul_sum]
    exact mul_le_mul_of_nonneg_left hr hc.le
  have hu := (EulerSieve.aggregate_profile_euler 1 (k := cut k 300) (EulerSieve.rhScale hS (by omega)) hs2 a x D
    (euler_ready hk) Q w
    (fun p _ => (hw p).1) S (fun _ h =>
      ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩)
    (fun _ _ => Nat.coprime_one_right _)).2
  have hq : (∑ p ∈ Q, w p*(A.filter (p ∣ ·)).card) ≤ B a x Q w 1 S := by
    unfold B
    refine sum_le_sum (fun p h => mul_le_mul_of_nonneg_left ?_ (hw p).1)
    rw [mul_one]
    exact_mod_cast quotient_card (hp p h).1.pos
  refine (hq.trans hu).trans (add_le_add ?_ (hE.trans ?_))
  · unfold rate X
    change _ ≤ _ * ((x:ℚ)*density S) * _
    exact le_of_eq (by ring)
  · have ht' : (0:ℚ) < t := by exact_mod_cast (show 0 < t by omega)
    have hmass : 27/10 ≤ (t:ℚ)*density S := mass hk ht
    have hs' : (0:ℚ) < sigma j := by exact_mod_cast hsig
    have key : c*((x:ℚ)/((sigma j*t:ℕ):ℚ)) = slack j*((x:ℚ)*((27/10)/t)) := by
      rw [hcd]
      unfold slack
      push_cast
      field_simp
    have hsl : 0 ≤ slack j := by unfold slack; positivity
    rw [key]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg x)) hsl
    rw [div_le_iff₀ ht']
    linarith only [hmass]

private theorem charge (hS : SchoenfeldPsi) {k n a x : ℕ} (hk : 1317 ≤ k) (ht : k = 1317*Nat.log 2 n/1413)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    let A := sift (through (2^(cut k 300))) a (a+x)
    let M := (x:ℚ)*density (through (2^(cut k 300)))
    ((∑ m ∈ A, loss (cut k 300) k m : ℕ):ℚ) ≤ k*(83516/100000:ℚ)*M := by
  intro A M
  let P := shell (cut k 300) k
  let f := fun p => weight k 1 p * (A.filter (p ∣ ·)).card
  have hm : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  have hp : ∀ p ∈ P, p.Prime ∧ 2^(cut k 300) < p ∧ p ≤ 2^k := fun p h =>
    ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩
  have hk0 : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hs : (∑ p ∈ P, f p) ≤ 83516/100000*M := by
    refine weighted_total_at (b:=k) (l:=cut k 300) (k:=1) (P:=P) hk0 (by decide) prices
      (anti k) (first k) rfl (component hk) hm (by simpa only [Nat.mul_one] using hp) ?_
    intro j hj Q hq htop
    simp only [Nat.mul_one] at htop
    exact slice hS hk ht hn ha hb hx hj Q (fun p h => ⟨(hp p (hq h)).1,(htop p h).1,(htop p h).2⟩)
  have he : ((∑ m ∈ A, loss (cut k 300) k m : ℕ):ℚ) = (k:ℚ)*(∑ p ∈ P, f p) := by
    rw [incidence,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    dsimp [f,weight]
    rw [Nat.mul_one]
    push_cast
    field_simp
  rw [he,mul_assoc (k:ℚ) (83516/100000) M]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

private theorem lower (hS : SchoenfeldPsi) {k n a x : ℕ} (hk : 1317 ≤ k) (ht : k = 1317*Nat.log 2 n/1413)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    let S := through (2^(cut k 300))
    let A := (sift S a (a+x)).filter Squarefree
    (981489/1000000:ℚ)*((x:ℚ)*density S) ≤ A.card := by
  intro S A
  have ⟨hl,hu⟩ := ends hk
  let t := Nat.log 2 n
  let z := 2^(cut k 300)
  let M := (x:ℚ)*density S
  have grow (i : ℕ) (hi : 32 ≤ i) : 10000000*i ≤ 2^i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ]; omega
  have hP : ∀ p ∈ S, p.Prime ∧ p ≤ 2^(cut k 300) :=
    fun _ h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  -- the interval sieve at level 2^level; k/40 further bits put the floor errors below M/200000
  have hs := (EulerSieve.sift_profile_euler (EulerSieve.rhScale hS (by omega)) (by norm_num : 2 ≤ 1304) (Nat.cast_nonneg x)
    (aligned_add a x) (euler_ready hk) hP).1
  -- below t = 1900 the floors are too tight for omega, so the kernel checks those indices
  have hlev : level k 1304 + k/40 ≤ t := by
    have hb : ∀ t < 1900, 1413 ≤ t → 7*(1317*t/1413)/1317 + (1304+2559)/2560 +
        (336*(1317*t/1413)+1316)/1317*1304/320 + 1317*t/1413/40 ≤ t := by
      decide +kernel
    unfold level euler t cut
    rw [show edge 300 = 336 by decide]
    subst ht
    by_cases h : Nat.log 2 n < 1900
    · have := hb _ h (by omega)
      omega
    · omega
  have hD : 2^(level k 1304) * (800000*cut k 300) ≤ x := by
    have h1 : 800000*cut k 300 ≤ 2^(k/40) :=
      le_trans (by omega) (grow (k/40) (by omega))
    refine le_trans (Nat.mul_le_mul_left _ h1) ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by norm_num) hlev).trans
      ((Nat.pow_le_of_le_log hn.ne' le_rfl).trans hx)
  have hdens := EulerSieve.density_floor (by omega : 16 ≤ cut k 300) hP
  have hc0 : (0:ℚ) < cut k 300 := by exact_mod_cast (show 0 < cut k 300 by omega)
  have hDM : ((2^(level k 1304) : ℕ) : ℚ) ≤ M/200000 := by
    have hq : ((2^(level k 1304) : ℕ) : ℚ) * (800000*cut k 300) ≤ x := by exact_mod_cast hD
    have hm : (x:ℚ) ≤ M * (4*cut k 300) := by
      have h := mul_le_mul_of_nonneg_left hdens (Nat.cast_nonneg (α := ℚ) x)
      have e : (x:ℚ) * (1/(4*(cut k 300:ℚ))) * (4*cut k 300) = x := by field_simp
      have h' := mul_le_mul_of_nonneg_right h (by positivity : (0:ℚ) ≤ 4*cut k 300)
      unfold M; linarith
    have h2 : ((2^(level k 1304) : ℕ) : ℚ) * (200000 * (4*cut k 300)) ≤ M * (4*cut k 300) := by
      nlinarith
    have h3 := le_of_mul_le_mul_right (a := (4*(cut k 300:ℚ)))
      (by linarith : ((2^(level k 1304) : ℕ) : ℚ) * 200000 * (4*cut k 300) ≤ M * (4*cut k 300))
      (by positivity)
    linarith
  -- the Euler fee keeps 1/2048 of the fine fee in hand
  have hfee := EulerSieve.fee_margin true (show 2 ≤ 1304 by norm_num) (Or.inr (by norm_num))
  have h₁ : (981491/1000000:ℚ)*M ≤ (sift S a (a+x)).card := by
    have hr : (981491/1000000:ℚ) + 1/200000 ≤ 1 - 2047/2048*fine_fee true 1304 := by
      decide +kernel
    change (1 - EulerSieve.fee true ((1304:ℕ):ℚ)) * M - ((2^(level k 1304) : ℕ) : ℚ) ≤ _ at hs
    have k1 := mul_le_mul_of_nonneg_right hfee hM
    have k2 := mul_le_mul_of_nonneg_right hr hM
    generalize EulerSieve.fee true ((1304:ℕ):ℚ) = f at hs k1
    generalize fine_fee true 1304 = g at k1 k2
    generalize ((2^(level k 1304) : ℕ) : ℚ) = D at hs hDM
    generalize ((sift S a (a+x)).card : ℚ) = c at hs ⊢
    nlinarith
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
  have hz : 1000000*t ≤ z := by
    exact le_trans (by unfold t; omega) (grow (cut k 300) (by omega))
  have h₄ : 1000000*(t:ℚ)*(Repeated.hits n z n).card ≤ 4*x := by
    exact_mod_cast (Nat.mul_le_mul_right _ hz).trans h₃
  have ht0 : (0:ℚ) < t := by exact_mod_cast (show 0 < t by unfold t; omega)
  have h₅ : 27/10 ≤ (t:ℚ)*density S := mass hk ht
  have h₆ : ((Repeated.hits n z n).card:ℚ) ≤ M/500000 := by
    apply le_of_mul_le_mul_left _ ht0
    unfold M
    linarith only [h₄,mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α:=ℚ) x)]
  change (981489/1000000:ℚ)*M ≤ A.card
  linarith only [h₁,h₂,h₆,hM]

end Legendre.Two.Early

namespace Legendre.Two
open Rough WeightedLabels Early ExplicitMertens

/-- On every segment of length x ≥ n inside the strict square interval,
at least x/(2106 ⌊log₂ n⌋) labels are squarefree P₂s with least prime
factor greater than n^(2/9), under Schoenfeld's bound for ψ. -/
theorem Early.segment_P2 (hS : SchoenfeldPsi) {n a x : ℕ} (ht : 1413 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    x ≤ 2106 * Nat.log 2 n * (shortGood n a x 2 9).card := by
  let t := Nat.log 2 n
  let k := 1317*t/1413
  let S := through (2^(cut k 300))
  let A := (sift S a (a+x)).filter Squarefree
  let B := A.filter (fun m => ¬m.primeFactorsList.length ≤ 2)
  let G := shortGood n a x 2 9
  let M := (x:ℚ)*density S
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at ht)
  have hk : 1317 ≤ k := by unfold k t; omega
  have hl := (ends hk).1
  have hu : n < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hcost : (3*k-2*(t+1))*B.card ≤ ∑ m ∈ A, loss (cut k 300) k m := by
    refine excess (R:=(t+1)*2) (by omega) ?_
    intro m hm
    obtain ⟨hi,hs⟩ := mem_filter.mp hm
    obtain ⟨hi,hfree⟩ := mem_filter.mp hi
    refine ⟨hs,hfree,?_⟩
    rw [pow_mul]
    exact (mem_Ioc.mp hi).2.trans (hb.trans
      ((by nlinarith : n^2+2*n ≤ (n+1)^2).trans (Nat.pow_le_pow_left hu 2)))
  have hbad : 851064*k*B.card ≤ 1000000*∑ m ∈ sift S a (a+x), loss (cut k 300) k m := by
    have hs : 851064*k ≤ 1000000*(3*k-2*(t+1)) := by
      unfold k at hk ⊢
      omega
    refine (Nat.mul_le_mul_right _ hs).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (hcost.trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)))
  have hh := Early.charge hS hk rfl hn ha hb hx
  have hbad' : 851064*(k:ℚ)*B.card ≤ 1000000*(k*(83516/100000:ℚ)*M) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℚ) ≤ 1000000))
    exact_mod_cast hbad
  have hm : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  have hB : (B.card:ℚ) ≤ 981313/1000000*M := by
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
      have hmin : 2^(cut k 300) < m.minFac := by
        by_contra! hh
        exact hfree _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hh⟩,hp⟩) (Nat.minFac_dvd m)
      refine (Nat.pow_lt_pow_left hu (by decide : 2 ≠ 0)).trans_le
        (le_trans ?_ (Nat.pow_le_pow_left hmin.le 9))
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,h⟩)
  have hc' : (A.card:ℚ) ≤ G.card+B.card := by
    exact_mod_cast (card_le_card hc).trans (card_union_le _ _)
  have hA : (981489/1000000:ℚ)*M ≤ A.card := Early.lower hS hk rfl hn ha hb hx
  have hg : M ≤ 5682*G.card := by linarith only [hA,hB,hc']
  have hd : 27/10 ≤ (t:ℚ)*density S := Early.mass hk rfl
  have he : (x:ℚ) ≤ 2106*t*(G.card:ℚ) := by
    unfold M at hg
    nlinarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℚ) t),
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℚ) x),Nat.cast_nonneg (α:=ℚ) x,
      Nat.cast_nonneg (α:=ℚ) G.card,Nat.cast_nonneg (α:=ℚ) t]
  exact_mod_cast he

/-- Full-window count with strict endpoints and the factor bound explicit,
under Schoenfeld's bound for ψ. -/
theorem Early.squarefree_P2 (hS : SchoenfeldPsi) (n : ℕ) (hn : 1413 ≤ Nat.log 2 n) :
    n ≤ 1053 * Nat.log 2 n * ((Ioo (n^2) ((n+1)^2)).filter fun m =>
      Squarefree m ∧ m.primeFactorsList.length ≤ 2 ∧ n^2 < m.minFac^9).card := by
  have h := Early.segment_P2 hS hn (le_refl (n^2)) (le_refl (n^2+2*n)) (by omega)
  have he : Ioc (n^2) (n^2+2*n) = Ioo (n^2) ((n+1)^2) := by
    ext m
    rw [mem_Ioc,mem_Ioo,show (n+1)^2=n^2+2*n+1 by ring]
    omega
  unfold shortGood at h
  rw [he] at h
  linarith only [h]

end Legendre.Two
