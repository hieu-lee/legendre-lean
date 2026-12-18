import Legendre.ShortTwo
import Legendre.SignedSieve
import Legendre.EulerProfile

/-!
# A direct squarefree P₂ sieve at smaller indices

At t = ⌊log₂ n⌋ = 2250 the top weight exponent is 2150 and the
sieving exponent is 505. The slices use the Euler-scale aggregate sieve,
whose reserve is only 78k/2150 bits. Scale every edge with the top exponent k,
rounding up to keep the logarithm quotes valid. The distribution and
sieve estimates each allow one bit for that rounding.

Each slice has its own frequency margin and sieve precision. Its
remainder is charged at the largest Richert weight in the slice, so the
slices of the largest primes need the least accuracy.
-/

open Finset
namespace Legendre.Two.Early
open Rough LinearSieve Reciprocal WeightedLabels WeightedShell

private def edge (j : ℕ) := 2150 - 1645*j/300
private def cut (k j : ℕ) := (edge j*k + 2149)/2150

private theorem anti (k : ℕ) : Antitone (cut k) := by
  intro i j hij
  have he : edge j ≤ edge i := by unfold edge; omega
  have := Nat.mul_le_mul_right k he
  unfold cut
  omega

private theorem first (k : ℕ) : cut k 0 = k := by
  unfold cut
  rw [show edge 0 = 2150 by decide]
  omega

private theorem ends {k : ℕ} (hk : 2150 ≤ k) :
    505*k ≤ 2150*cut k 300 ∧ 2150*cut k 300 ≤ 506*k := by
  unfold cut
  rw [show edge 300 = 505 by decide]
  omega

-- Regenerate with python3 scripts/early_schedule.py. The kernel checks each entry below.
private def quote (j : ℕ) : ℚ :=
  (([233,467,747,982,1264,1500,1784,2021,2306,2544,
     2831,3070,3359,3599,3889,4131,4422,4666,4959,5203,
     5498,5744,6040,6287,6585,6833,7133,7383,7684,7935,
     8187,8490,8744,9049,9304,9611,9867,10175,10433,10743,
     11003,11315,11576,11889,12152,12467,12731,13048,13314,13633,
     13900,14221,14490,14813,15083,15408,15679,16006,16280,16609,
     16884,17159,17491,17769,18103,18382,18718,18998,19336,19619,
     19959,20243,20586,20872,21216,21504,21851,22141,22489,22781,
     23132,23426,23779,24074,24430,24727,25085,25385,25745,26046,
     26349,26712,27017,27383,27689,28058,28366,28738,29048,29422,
     29735,30111,30426,30805,31122,31503,31823,32207,32528,32916,
     33239,33629,33955,34348,34676,35072,35403,35801,36134,36536,
     36871,37208,37614,37953,38362,38704,39115,39460,39875,40222,
     40640,40990,41411,41764,42188,42544,42972,43330,43761,44122,
     44557,44920,45359,45725,46167,46537,46982,47355,47804,48180,
     48557,49012,49392,49850,50234,50696,51083,51549,51939,52410,
     52803,53278,53674,54153,54553,55036,55440,55927,56335,56826,
     57238,57733,58149,58649,59068,59573,59996,60506,60932,61447,
     61878,62311,62832,63269,63796,64237,64769,65214,65752,66201,
     66744,67198,67746,68205,68759,69222,69781,70250,70815,71288,
     71859,72337,72914,73397,73981,74469,75058,75552,76148,76647,
     77149,77755,78262,78874,79387,80006,80525,81152,81677,82310,
     82841,83482,84020,84668,85212,85869,86419,87083,87640,88313,
     88877,89558,90129,90819,91397,92096,92682,93389,93983,94699,
     95301,95906,96637,97250,97990,98612,99363,99993,100754,101393,
     102166,102814,103597,104254,105049,105716,106523,107200,108018,108706,
     109537,110235,111078,111787,112644,113364,114235,114967,115852,116595,
     117344,118250,119012,119934,120708,121646,122434,123388,124190,125161,
     125977,126965,127797,128803,129650,130676,131539,132584,133463,134529,
     135426,136513,137428,138537,139471,140603,141556,142712,143686,144867] : List ℕ).getD j 0 : ℚ) / 100000

/-- The frequency margin of each slice at the base index. -/
private def hm (j : ℕ) : ℕ :=
  ([50,52,54,57,60,61,61,62,61,62,
     61,62,61,62,61,62,62,62,62,62,
     62,62,62,62,62,62,62,62,62,62,
     62,62,62,62,62,62,62,62,62,63,
     62,62,63,62,62,62,62,62,62,64,
     62,62,64,62,62,62,62,62,62,62,
     62,62,62,62,62,62,62,63,62,63,
     62,63,62,63,62,63,62,63,63,63,
     62,63,62,63,62,63,62,63,64,63,
     63,62,63,63,63,63,63,63,64,63,
     63,63,63,63,63,63,63,63,63,63,
     63,63,63,63,63,63,63,63,63,63,
     63,63,63,63,64,63,63,63,63,63,
     63,63,63,63,64,63,63,64,63,63,
     63,63,63,63,63,63,63,65,63,63,
     63,63,63,63,63,63,63,63,63,63,
     63,63,63,63,63,63,63,63,63,63,
     63,62,62,63,63,63,63,63,63,62,
     62,63,63,63,63,63,63,62,62,62,
     63,63,63,63,63,64,62,64,63,63,
     63,64,63,64,62,64,63,63,63,64,
     64,63,64,62,64,63,63,63,64,63,
     64,64,64,63,63,64,64,64,64,64,
     64,63,63,63,64,64,64,64,64,64,
     64,63,64,64,64,65,64,65,63,65,
     64,64,65,65,65,65,65,65,65,65,
     64,64,65,65,65,65,65,65,64,64,
     65,65,65,65,66,64,66,64,65,65,
     65,65,66,66,66,66,66,65,66,66,
     66,66,66,66,66,66,66,66,66,65] : List ℕ).getD j 0

/-- The sieve precision of each slice. -/
private def steps (j : ℕ) : ℕ :=
  ([312,312,312,312,312,314,316,318,321,323,
     326,328,332,333,337,339,341,344,346,349,
     351,354,357,359,362,365,367,370,372,375,
     377,380,383,385,388,390,393,395,398,400,
     403,406,408,411,414,416,419,421,424,425,
     429,432,433,437,440,442,445,447,450,452,
     455,458,460,463,465,468,470,472,476,477,
     481,483,486,488,491,493,496,498,501,503,
     507,509,512,514,517,519,522,524,526,529,
     532,535,537,539,542,544,547,550,552,555,
     558,560,563,565,568,570,573,576,578,581,
     584,586,589,591,594,596,599,602,604,607,
     610,612,614,617,619,622,625,628,630,633,
     635,638,640,643,645,648,651,653,656,659,
     661,664,666,669,671,674,677,678,682,685,
     687,689,692,695,697,700,703,705,708,710,
     713,715,718,721,723,726,729,732,737,741,
     746,752,757,760,765,769,774,778,783,789,
     794,797,801,806,810,815,819,826,830,835,
     838,843,847,852,856,860,867,869,875,880,
     884,888,893,897,904,906,912,917,921,925,
     929,934,938,945,947,953,958,962,966,971,
     975,979,984,990,995,998,1003,1007,1012,1016,
     1021,1027,1032,1036,1040,1044,1049,1053,1058,1062,
     1067,1073,1076,1081,1085,1089,1094,1098,1105,1107,
     1113,1118,1121,1126,1130,1135,1139,1144,1148,1153,
     1159,1164,1167,1172,1176,1181,1185,1190,1196,1201,
     1204,1208,1213,1217,1221,1228,1230,1237,1241,1245,
     1250,1254,1258,1262,1267,1271,1276,1282,1283,1283,
     1283,1283,1283,1283,1283,1283,1283,1283,1283,1284] : List ℕ).getD j 0

private def rounding (e : ℕ) : ℚ := 12*(2150-(e:ℚ))/(5*2150*e)

private def toll (j : ℕ) := quote j - 1 + ((edge (j+1):ℚ)+1)/2150 + rounding (edge (j+1))

private def margin (j t : ℕ) := hm j + (t-2250)/75
/-- The reserve of the Euler-scale aggregate sieve on a slice. -/
private def euler (k s : ℕ) := 78*k/2150 + (3*s+399)/400
private def level (k s : ℕ) := euler k s + cut k 300*s/320
private def upper (j : ℕ) := min 2150 (edge j+1)

/-- The accuracy bought by the margin of a slice. -/
private def sigma (j : ℕ) := 10*2^(hm j)/3851405060706000

/-- The remainder of a slice, charged at its largest weight. -/
private def slack (j : ℕ) : ℚ :=
  ((2150-edge (j+1) : ℕ) : ℚ)/(2150*(sigma j:ℚ)*(29/10))

private def rate (j : ℕ) := 1 + fine_fee false (steps j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem quote_test : ∀ j : Fin 300, 0 ≤ quote j ∧
    2150 / (edge (j.val+1):ℚ) ≤ ∑ i ∈ range 12, quote j ^ i / (Nat.factorial i : ℚ) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem boxes : ∀ j : Fin 300,
    let u := upper j * 3200
    let v := 79*3200 + 5084*steps j
    2 ≤ steps j ∧ 40 ≤ hm j ∧ 3851405060706000 ≤ 10*2^(hm j) ∧
    ((3*u+4*v+(6*(hm j-9)+4)*3200 ≤ 4*2250*3200 ∧ u+2*hm j*3200 ≤ 2250*3200) ∨
     (3*v+4*u+(6*(hm j-9)+4)*3200 ≤ 4*2250*3200 ∧ v+2*hm j*3200 ≤ 2250*3200)) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem prices : AffordableAt toll rate slack (88466/100000) 299 := by
  decide +kernel

/-- The Euler-scale budget of a slice fits in its level: the logarithmic
reserve (17/5)(1923/320)log((l−1)/(68/5)) is below 78k/2150 − 2. -/
private theorem euler_ready {k s : ℕ} (hk : 2150 ≤ k) :
    (2:ℝ)^(EulerSieve.phi (((cut k 300 : ℕ) : ℚ) - 1) (s:ℚ)) ≤ ((2^(level k s) : ℕ) : ℝ) := by
  obtain ⟨hl, hu⟩ := ends hk
  set l := cut k 300 with hldef
  have hk' : (2150:ℝ) ≤ k := by exact_mod_cast hk
  have hlu : 2150 * (l:ℝ) ≤ 506 * k := by exact_mod_cast hu
  have hll : 505 * (k:ℝ) ≤ 2150 * l := by exact_mod_cast hl
  -- the logarithm
  have hy0 : (0:ℝ) < ((l:ℝ) - 1) / (68/5) := by
    apply div_pos _ (by norm_num); nlinarith
  have hy : ((l:ℝ) - 1) / (68/5) ≤ (37206/1000) * (k/2150) := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hlog2 : Real.log (37206/1000) ≤ 21/4 * Real.log 2 := by
    have h4 : Real.log ((37206/1000:ℝ)^4) ≤ Real.log ((2:ℝ)^21) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h4
    push_cast at h4
    linarith
  have hlog : Real.log (((l:ℝ) - 1) / (68/5)) ≤ 21/4 * 0.6931471808 + ((k:ℝ)/2150 - 1) := by
    have h1 := Real.log_le_log hy0 hy
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < k/2150 by positivity)
    linarith [Real.log_two_lt_d9]
  -- the level
  have hf : ((l*s/320 : ℕ) : ℝ) + 1 ≥ (l:ℝ) * s / 320 := by
    have := Nat.lt_div_mul_add (a := l*s) (show 0 < 320 by norm_num)
    have : ((l*s : ℕ):ℝ) < ((l*s/320 : ℕ):ℝ) * 320 + 320 := by exact_mod_cast this
    push_cast at this; linarith
  have hr : (((3*s+399)/400 : ℕ) : ℝ) ≥ 3 * (s:ℝ) / 400 := by
    have := Nat.div_mul_le_self (3*s+399) 400
    have h' : 3*s ≤ (3*s+399)/400*400 := by omega
    have : ((3*s : ℕ):ℝ) ≤ (((3*s+399)/400 : ℕ):ℝ) * 400 := by exact_mod_cast h'
    push_cast at this; linarith
  have he : ((78*k/2150 : ℕ) : ℝ) ≥ 78 * (k:ℝ) / 2150 - 1 := by
    have := Nat.lt_div_mul_add (a := 78*k) (show 0 < 2150 by norm_num)
    have : ((78*k : ℕ):ℝ) < ((78*k/2150 : ℕ):ℝ) * 2150 + 2150 := by exact_mod_cast this
    push_cast at this; linarith
  have hexp : EulerSieve.phi (((l:ℕ):ℚ) - 1) (s:ℚ) ≤ (level k s : ℝ) := by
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

private theorem accuracy {t : ℕ} (ht : 2250 ≤ t) (j : ℕ) :
    7*waveCost t*(t+2049)*(t+1)^2*(sigma j*t) ≤ 10*2^(margin j t) := by
  have hcost : waveCost t ≤ 10 := by
    have hs : 47 ≤ Nat.sqrt (t+1) := Nat.le_sqrt.mpr (by omega)
    exact Nat.succ_le_succ ((Nat.div_le_div_left hs (by decide)).trans (by decide))
  let J := (t-2250)/75
  have h₀ : 16*t ≤ 2325*(J+16) := by unfold J; omega
  have h₁ : 16*(t+1) ≤ 2326*(J+16) := by unfold J; omega
  have h₂ : 16*(t+2049) ≤ 4374*(J+16) := by unfold J; omega
  have hσ : 3851405060706000*sigma j ≤ 10*2^(hm j) := by
    unfold sigma
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have hp : 16^4*(7*waveCost t*(t+2049)*(t+1)^2*t) ≤ 3851405060706000*(J+16)^4 := by
    calc
      _ = 7*waveCost t*(16*(t+2049))*(16*(t+1))^2*(16*t) := by ring
      _ ≤ 7*10*(4374*(J+16))*(2326*(J+16))^2*(2325*(J+16)) := by
        gcongr
      _ = 3851405060706000*(J+16)^4 := by ring
  have hq := (Nat.mul_le_mul_left 3851405060706000 (grow J))
  have hr : 16^4*(7*waveCost t*(t+2049)*(t+1)^2*t) ≤ 16^4*(3851405060706000*2^J) :=
    hp.trans (hq.trans_eq (by ring))
  have hs := Nat.le_of_mul_le_mul_left hr (by norm_num)
  calc
    _ = (7*waveCost t*(t+2049)*(t+1)^2*t)*sigma j := by ring
    _ ≤ (3851405060706000*2^J)*sigma j := Nat.mul_le_mul_right _ hs
    _ = (3851405060706000*sigma j)*2^J := by ring
    _ ≤ (10*2^(hm j))*2^J := Nat.mul_le_mul_right _ hσ
    _ = 10*2^(margin j t) := by unfold margin; rw [pow_add]; ring

private theorem schedule {k t j : ℕ} (hk : 2150 ≤ k) (ht : k = 2150*t/2250) (hj : j ≤ 299) :
    boxRange t (margin j t) 0 (cut k j) (level k (steps j)) := by
  obtain ⟨-,h40,-,he⟩ := boxes ⟨j,by omega⟩
  dsimp only at h40 he
  have hJ : 2150*((t-2250)/75) ≤ 31*(k-2150) := by
    have h₁ := Nat.div_mul_le_self (t-2250) 75
    have h₂ : 2150*t ≤ 2250*k+2250-1 := by omega
    generalize (t-2250)/75 = J at h₁ ⊢
    rcases Nat.eq_zero_or_pos J with h₀|h₀
    · simp [h₀]
    · omega
  obtain ⟨g,hg⟩ : ∃ g, hm j = g+40 := ⟨hm j-40,by omega⟩
  obtain ⟨d,hd⟩ : ∃ d, k = 2150+d := ⟨k-2150,by omega⟩
  have hm : 2150*margin j t ≤ hm j*k ∧ 2150*(margin j t-9) ≤ (hm j-9)*k := by
    unfold margin
    rw [hg,hd]
    rw [hd,Nat.add_sub_cancel_left] at hJ
    have h₁ : 31*d ≤ g*d+40*d := by nlinarith [Nat.zero_le (g*d)]
    constructor
    · nlinarith
    · rw [show g+40+(t-2250)/75-9 = g+31+(t-2250)/75 by omega,
        show g+40-9 = g+31 by omega]
      nlinarith
  have hu : 2150*cut k j ≤ upper j*k := by
    have h : cut k j ≤ k := (anti k (Nat.zero_le j)).trans_eq (first k)
    unfold upper
    rcases le_total 2150 (edge j+1) with hh|hh
    · rw [min_eq_left hh]
      omega
    · rw [min_eq_right hh,Nat.add_mul,one_mul]
      unfold cut
      omega
  have hv : 2150*3200*level k (steps j) ≤ (79*3200 + 5084*steps j)*k := by
    have he := Nat.div_mul_le_self (cut k 300*steps j) 320
    have he' := Nat.div_mul_le_self (78*k) 2150
    have hr := Nat.div_mul_le_self (3*steps j+399) 400
    unfold level euler
    linarith only [he,he',hr,Nat.mul_le_mul_right (steps j) (ends hk).2,
      Nat.mul_le_mul_right (steps j) hk,hk]
  unfold boxRange
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left
    constructor <;> linarith only [Nat.mul_le_mul_right k h₁,Nat.mul_le_mul_right k h₂,
      hm.1,hm.2,hu,hv,hk,show 2250*k ≤ 2150*t by omega]
  · right
    constructor <;> linarith only [Nat.mul_le_mul_right k h₁,Nat.mul_le_mul_right k h₂,
      hm.1,hm.2,hu,hv,hk,show 2250*k ≤ 2150*t by omega]

private theorem mass {k t : ℕ} (hk : 2150 ≤ k) (ht : k = 2150*t/2250) :
    29/10 ≤ (t:ℚ)*density (through (2^(cut k 300))) := by
  have ⟨hl,hu⟩ := ends hk
  have h := Profile.scale_floor (show 7 ≤ cut k 300 by omega)
  have hd : 0 ≤ density (through (2^(cut k 300))) :=
    (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have he : 2250*(cut k 300:ℚ) ≤ 506*t := by
    exact_mod_cast (show 2250*cut k 300 ≤ 506*t by omega)
  linarith only [h,hd,mul_le_mul_of_nonneg_right he hd]

private theorem component {k : ℕ} (hk : 2150 ≤ k) (j : ℕ) (hj : j ≤ 299)
    (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime ∧ 2^(cut k (j+1)*1) < p) :
    budget Q (k*1) ≤ (k:ℚ)*((1:ℕ):ℚ)*toll j := by
  let e := edge (j+1)
  let l := cut k (j+1)
  have hl : e ≤ l := by
    have hh := Nat.mul_le_mul_left e hk
    change e ≤ (e*k+2149)/2150
    omega
  have hlo : 0 < e := by unfold e edge; omega
  have hhi : e ≤ 2150 := Nat.sub_le _ _
  have hlk : l ≤ k := (anti k (Nat.zero_le _)).trans_eq (first k)
  have hleft : (e:ℚ)*k ≤ 2150*l := by
    exact_mod_cast (show e*k ≤ 2150*((e*k+2149)/2150) by omega)
  have hright : 2150*(l:ℚ) ≤ ((e:ℚ)+1)*k := by
    exact_mod_cast (show 2150*((e*k+2149)/2150) ≤ (e+1)*k by rw [Nat.add_mul,one_mul]; omega)
  have he : (0:ℚ) < e := by exact_mod_cast hlo
  have he' : (e:ℚ) ≤ 2150 := by exact_mod_cast hhi
  have hl' : (e:ℚ) ≤ l := by exact_mod_cast hl
  have hk' : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨h₀,h₁⟩ := quote_test ⟨j,by omega⟩
  have ht : (k:ℚ)/l ≤ 2150/(e:ℚ) := by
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
  exact add_le_add_left (add_le_add_right ((div_le_div_iff₀ hk' (by norm_num : (0:ℚ) < 2150)).mpr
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

private theorem slice {k n a x j : ℕ} (hk : 2150 ≤ k) (ht : k = 2150*Nat.log 2 n/2250)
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
  have ht0 : 2250 ≤ t := by unfold t; omega
  have hw : ∀ p, 0 ≤ w p ∧ |w p| ≤ 1 := weight_bounds (b:=k) (by positivity) (by decide)
  -- Every weight in the slice is at most c.
  obtain ⟨c,hcd⟩ : ∃ c : ℚ, c = ((2150-edge (j+1) : ℕ) : ℚ)/2150 := ⟨_,rfl⟩
  have hedge : edge (j+1) < 2150 := by unfold edge; omega
  have hc : 0 < c := by
    rw [hcd]
    exact div_pos (by exact_mod_cast (show 0 < 2150-edge (j+1) by omega)) (by norm_num)
  have hwc : ∀ p ∈ Q, w p ≤ c := by
    intro p hpQ
    have hcut : 2150*cut k (j+1) ≥ edge (j+1)*k := by unfold cut; omega
    have hlog : cut k (j+1) ≤ Nat.log 2 p :=
      Nat.le_log_of_pow_le (by decide) (hp p hpQ).2.2.le
    have hlog' : (edge (j+1):ℚ)*k ≤ 2150*Nat.log 2 p := by
      exact_mod_cast (show edge (j+1)*k ≤ 2150*Nat.log 2 p by omega)
    have hk0 : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    change WeightedShell.fee (k*1) p / (k*((1:ℕ):ℚ)) ≤ c
    rw [hcd]
    unfold WeightedShell.fee
    rw [Nat.cast_sub (by omega : 2150 ≥ edge (j+1)),Nat.mul_one,Nat.cast_one,mul_one,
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
  have hu := (EulerSieve.aggregate_profile_euler 1 (k := cut k 300) (by omega) hs2 a x D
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
    have hmass : 29/10 ≤ (t:ℚ)*density S := mass hk ht
    have hs' : (0:ℚ) < sigma j := by exact_mod_cast hsig
    have key : c*((x:ℚ)/((sigma j*t:ℕ):ℚ)) = slack j*((x:ℚ)*((29/10)/t)) := by
      rw [hcd]
      unfold slack
      push_cast
      field_simp
    have hsl : 0 ≤ slack j := by unfold slack; positivity
    rw [key]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg x)) hsl
    rw [div_le_iff₀ ht']
    linarith only [hmass]

private theorem charge {k n a x : ℕ} (hk : 2150 ≤ k) (ht : k = 2150*Nat.log 2 n/2250)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    let A := sift (through (2^(cut k 300))) a (a+x)
    let M := (x:ℚ)*density (through (2^(cut k 300)))
    ((∑ m ∈ A, loss (cut k 300) k m : ℕ):ℚ) ≤ k*(88466/100000:ℚ)*M := by
  intro A M
  let P := shell (cut k 300) k
  let f := fun p => weight k 1 p * (A.filter (p ∣ ·)).card
  have hm : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  have hp : ∀ p ∈ P, p.Prime ∧ 2^(cut k 300) < p ∧ p ≤ 2^k := fun p h =>
    ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩
  have hk0 : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hs : (∑ p ∈ P, f p) ≤ 88466/100000*M := by
    refine weighted_total_at (b:=k) (l:=cut k 300) (k:=1) (P:=P) hk0 (by decide) prices
      (anti k) (first k) rfl (component hk) hm (by simpa only [Nat.mul_one] using hp) ?_
    intro j hj Q hq htop
    simp only [Nat.mul_one] at htop
    exact slice hk ht hn ha hb hx hj Q (fun p h => ⟨(hp p (hq h)).1,(htop p h).1,(htop p h).2⟩)
  have he : ((∑ m ∈ A, loss (cut k 300) k m : ℕ):ℚ) = (k:ℚ)*(∑ p ∈ P, f p) := by
    rw [incidence,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    dsimp [f,weight]
    rw [Nat.mul_one]
    push_cast
    field_simp
  rw [he,mul_assoc (k:ℚ) (88466/100000) M]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

private theorem lower {k n a x : ℕ} (hk : 2150 ≤ k) (ht : k = 2150*Nat.log 2 n/2250)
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
  have hs := (EulerSieve.sift_profile_euler (by omega) (by norm_num : 2 ≤ 1304) (Nat.cast_nonneg x)
    (aligned_add a x) (euler_ready hk) hP).1
  have hlev : level k 1304 + k/40 ≤ t := by unfold level euler t; omega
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
  have h₅ : 29/10 ≤ (t:ℚ)*density S := mass hk ht
  have h₆ : ((Repeated.hits n z n).card:ℚ) ≤ M/500000 := by
    apply le_of_mul_le_mul_left _ ht0
    unfold M
    linarith only [h₄,mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α:=ℚ) x)]
  change (981489/1000000:ℚ)*M ≤ A.card
  linarith only [h₁,h₂,h₆,hM]

end Legendre.Two.Early

namespace Legendre.Two
open Rough WeightedLabels Early

/-- On every segment of length x ≥ n inside the strict square interval,
at least x/(86 ⌊log₂ n⌋) labels are squarefree P₂s with least prime
factor greater than n^(2/9). -/
theorem early_segment_P2 {n a x : ℕ} (ht : 2250 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    x ≤ 86 * Nat.log 2 n * (shortGood n a x 2 9).card := by
  let t := Nat.log 2 n
  let k := 2150*t/2250
  let S := through (2^(cut k 300))
  let A := (sift S a (a+x)).filter Squarefree
  let B := A.filter (fun m => ¬m.primeFactorsList.length ≤ 2)
  let G := shortGood n a x 2 9
  let M := (x:ℚ)*density S
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at ht)
  have hk : 2150 ≤ k := by unfold k t; omega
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
  have hbad : 905072*k*B.card ≤ 1000000*∑ m ∈ sift S a (a+x), loss (cut k 300) k m := by
    have hs : 905072*k ≤ 1000000*(3*k-2*(t+1)) := by
      unfold k at hk ⊢
      omega
    refine (Nat.mul_le_mul_right _ hs).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (hcost.trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)))
  have hh := Early.charge hk rfl hn ha hb hx
  have hbad' : 905072*(k:ℚ)*B.card ≤ 1000000*(k*(88466/100000:ℚ)*M) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℚ) ≤ 1000000))
    exact_mod_cast hbad
  have hm : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  have hB : (B.card:ℚ) ≤ 977448/1000000*M := by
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
  have hA : (981489/1000000:ℚ)*M ≤ A.card := Early.lower hk rfl hn ha hb hx
  have hg : M ≤ 248*G.card := by linarith only [hA,hB,hc']
  have hd : 29/10 ≤ (t:ℚ)*density S := Early.mass hk rfl
  have he : (x:ℚ) ≤ 86*t*(G.card:ℚ) := by
    unfold M at hg
    nlinarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℚ) t),
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℚ) x),Nat.cast_nonneg (α:=ℚ) x,
      Nat.cast_nonneg (α:=ℚ) G.card,Nat.cast_nonneg (α:=ℚ) t]
  exact_mod_cast he

/-- Full-window count with strict endpoints and the factor bound explicit. -/
theorem early_squarefree_P2 (n : ℕ) (hn : 2250 ≤ Nat.log 2 n) :
    n ≤ 43 * Nat.log 2 n * ((Ioo (n^2) ((n+1)^2)).filter fun m =>
      Squarefree m ∧ m.primeFactorsList.length ≤ 2 ∧ n^2 < m.minFac^9).card := by
  have h := early_segment_P2 hn (le_refl (n^2)) (le_refl (n^2+2*n)) (by omega)
  have he : Ioc (n^2) (n^2+2*n) = Ioo (n^2) ((n+1)^2) := by
    ext m
    rw [mem_Ioc,mem_Ioo,show (n+1)^2=n^2+2*n+1 by ring]
    omega
  unfold shortGood at h
  rw [he] at h
  linarith only [h]

end Legendre.Two
