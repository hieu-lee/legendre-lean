import Legendre.ShortTwo
import Legendre.SignedSieve

/-!
# A direct squarefree P₂ sieve at smaller indices

At t = ⌊log₂ n⌋ = 3107 the top weight exponent is 3005 and the
sieving exponent is 698. Scale every edge with the top exponent k,
rounding up to keep the logarithm quotes valid. The distribution and
sieve estimates each allow one bit for that rounding.

Each slice has its own frequency margin and sieve precision. Its
remainder is charged at the largest Richert weight in the slice, so the
slices of the largest primes need the least accuracy.
-/

open Finset
namespace Legendre.Two.Early
open Rough LinearSieve Reciprocal WeightedLabels WeightedShell

private def edge (j : ℕ) := 3005 - 2307*j/300
private def cut (k j : ℕ) := (edge j*k + 3004)/3005

private theorem anti (k : ℕ) : Antitone (cut k) := by
  intro i j hij
  have he : edge j ≤ edge i := by unfold edge; omega
  have := Nat.mul_le_mul_right k he
  unfold cut
  omega

private theorem first (k : ℕ) : cut k 0 = k := by
  unfold cut
  rw [show edge 0 = 3005 by decide]
  omega

private theorem ends {k : ℕ} (hk : 3005 ≤ k) :
    698*k ≤ 3005*cut k 300 ∧ 3005*cut k 300 ≤ 699*k := by
  unfold cut
  rw [show edge 300 = 698 by decide]
  omega

-- Regenerate with python3 scripts/early_schedule.py. The kernel checks each entry below.
private def quote (j : ℕ) : ℚ :=
  (([234,501,769,1004,1273,1543,1780,2051,2323,2562,
     2836,3110,3351,3626,3903,4180,4423,4702,4981,5226,
     5507,5789,6036,6319,6603,6852,7138,7424,7711,7963,
     8252,8541,8795,9087,9379,9635,9928,10223,10481,10777,
     11074,11335,11633,11933,12233,12497,12799,13102,13368,13673,
     13978,14247,14554,14862,15133,15443,15754,16067,16341,16654,
     16969,17246,17563,17881,18159,18479,18800,19082,19404,19728,
     20012,20338,20665,20993,21280,21610,21941,22232,22565,22899,
     23192,23529,23866,24162,24502,24842,25184,25484,25828,26174,
     26477,26824,27173,27479,27830,28183,28492,28846,29202,29559,
     29873,30233,30593,30910,31273,31638,31958,32325,32694,33017,
     33388,33761,34088,34463,34839,35217,35549,35930,36312,36647,
     37032,37418,37758,38147,38537,38880,39274,39669,40066,40414,
     40814,41215,41567,41971,42377,42734,43143,43553,43914,44328,
     44744,45109,45528,45948,46371,46742,47167,47595,47971,48402,
     48835,49215,49651,50090,50475,50917,51361,51807,52199,52648,
     53100,53497,53952,54410,54812,55274,55738,56145,56613,57083,
     57496,57970,58447,58926,59346,59830,60315,60742,61232,61724,
     62157,62654,63153,63592,64096,64603,65112,65560,66074,66591,
     67045,67567,68091,68553,69083,69615,70084,70622,71162,71706,
     72185,72734,73287,73772,74331,74892,75386,75953,76524,77026,
     77603,78183,78693,79280,79870,80463,80985,81586,82189,82721,
     83331,83946,84487,85108,85734,86284,86917,87554,88195,88759,
     89408,90061,90636,91297,91963,92549,93223,93901,94499,95186,
     95878,96488,97189,97895,98606,99233,99953,100679,101319,102055,
     102796,103449,104201,104959,105627,106395,107170,107950,108638,109430,
     110228,110932,111743,112560,113281,114110,114947,115685,116535,117393,
     118149,119021,119900,120787,121569,122471,123381,124185,125111,126045,
     126870,127821,128782,129630,130608,131595,132593,133474,134491,135517,
     136425,137472,138530,139465,140545,141636,142601,143715,144842,145982] : List ℕ).getD j 0 : ℚ) / 100000

/-- The frequency margin of each slice at the base index. -/
private def hm (j : ℕ) : ℕ :=
  ([51,54,58,62,63,63,64,63,63,64,
     63,64,64,63,64,63,63,64,63,63,
     63,63,63,63,63,64,63,63,64,65,
     64,65,65,64,65,63,65,65,63,65,
     63,64,65,63,64,65,64,64,65,64,
     65,63,64,65,63,65,63,63,64,63,
     64,64,63,64,65,64,64,65,64,65,
     64,64,65,64,64,64,64,64,64,64,
     65,64,64,65,64,65,65,64,65,64,
     64,65,64,64,64,64,64,64,64,65,
     66,64,65,66,65,64,66,65,64,64,
     64,64,64,66,64,64,65,64,65,66,
     64,65,66,65,66,64,65,66,64,65,
     64,64,65,64,65,65,64,65,66,65,
     65,66,65,66,64,64,66,64,65,64,
     64,65,64,65,66,64,65,66,64,66,
     66,64,66,64,64,66,64,64,64,64,
     64,64,64,64,65,64,64,65,64,64,
     65,64,64,65,64,64,64,65,65,65,
     65,65,65,65,65,65,65,65,65,65,
     66,65,65,66,65,65,66,65,65,66,
     65,65,66,65,65,66,65,65,66,65,
     65,66,65,65,66,65,65,66,65,65,
     67,65,65,67,65,65,67,65,66,67,
     65,66,67,65,66,66,66,66,66,66,
     66,66,66,66,66,66,66,66,66,66,
     66,66,66,66,66,66,66,66,66,66,
     67,66,66,66,67,67,67,67,67,67,
     67,67,67,67,67,67,67,67,67,67,
     67,67,67,67,67,67,67,67,67,67] : List ℕ).getD j 0

/-- The sieve precision of each slice. -/
private def steps (j : ℕ) : ℕ :=
  ([274,274,274,274,276,279,281,284,287,289,
     292,294,297,300,302,305,308,310,313,316,
     318,321,324,326,329,331,334,337,339,341,
     344,346,349,352,354,358,359,362,366,367,
     371,373,375,379,381,383,386,389,391,394,
     396,400,402,404,408,409,413,416,418,421,
     423,426,429,431,433,436,439,441,444,446,
     449,452,454,457,460,462,465,468,470,473,
     475,478,481,483,486,488,491,494,496,499,
     502,504,507,510,512,515,518,520,523,525,
     527,531,533,535,538,541,543,546,549,552,
     554,557,560,561,565,568,570,573,575,577,
     581,583,585,588,590,594,596,598,602,604,
     607,610,612,615,617,620,623,625,627,630,
     633,635,638,640,644,647,648,652,654,657,
     660,662,665,667,669,673,675,677,681,682,
     685,689,690,694,697,698,702,706,710,715,
     720,724,729,734,738,743,748,752,757,762,
     766,771,776,780,785,790,795,799,803,808,
     813,817,822,827,831,836,841,845,850,855,
     859,864,869,873,878,883,887,892,897,901,
     906,911,915,920,925,929,934,939,943,948,
     953,957,962,967,971,976,981,985,990,995,
     998,1004,1009,1012,1018,1023,1026,1032,1036,1040,
     1046,1050,1054,1060,1064,1069,1073,1078,1083,1087,
     1092,1097,1101,1106,1111,1115,1120,1125,1130,1134,
     1139,1144,1148,1153,1158,1162,1167,1172,1176,1181,
     1185,1190,1195,1200,1204,1208,1213,1218,1222,1227,
     1232,1236,1241,1246,1250,1255,1260,1265,1269,1271,
     1271,1271,1271,1271,1271,1271,1271,1271,1271,1271] : List ℕ).getD j 0

private def rounding (e : ℕ) : ℚ := 12*(3005-(e:ℚ))/(5*3005*e)

private def toll (j : ℕ) := quote j - 1 + ((edge (j+1):ℚ)+1)/3005 + rounding (edge (j+1))

-- Only the precision actually used on a slice enters its reserve.
private def reserve (k s : ℕ) := 186*k/3005 + (3*s+399)/400
private def margin (j t : ℕ) := hm j + (t-3107)/103
private def level (k s : ℕ) := reserve k s + cut k 300*s/320
private def upper (j : ℕ) := min 3005 (edge j+1)

/-- The accuracy bought by the margin of a slice. -/
private def sigma (j : ℕ) := 10*2^(hm j)/9747131861834640

/-- The remainder of a slice, charged at its largest weight. -/
private def slack (j : ℕ) : ℚ :=
  ((3005-edge (j+1) : ℕ) : ℚ)/(3005*(sigma j:ℚ)*(29/10))

private def rate (j : ℕ) := 1 + fine_fee false (steps j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem quote_test : ∀ j : Fin 300, 0 ≤ quote j ∧
    3005 / (edge (j.val+1):ℚ) ≤ ∑ i ∈ range 12, quote j ^ i / (Nat.factorial i : ℚ) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem boxes : ∀ j : Fin 300,
    let u := upper j * 3200
    let v := 187*3200 + 7014*steps j
    2 ≤ steps j ∧ 40 ≤ hm j ∧ 9747131861834640 ≤ 10*2^(hm j) ∧
    ((3*u+4*v+(6*(hm j-9)+4)*3200 ≤ 4*3107*3200 ∧ u+2*hm j*3200 ≤ 3107*3200) ∨
     (3*v+4*u+(6*(hm j-9)+4)*3200 ≤ 4*3107*3200 ∧ v+2*hm j*3200 ≤ 3107*3200)) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
private theorem prices : AffordableAt toll rate slack (91651/100000) 299 := by
  decide +kernel

private theorem ready {k s : ℕ} (hk : 3005 ≤ k) :
    Ready (reserve k s) (cut k 300) s .rankin := by
  refine Or.inr ⟨7800+(k-3005),?_,by
    simp only [reserve,Seed.bits]
    omega⟩
  have h₀ : (579/10:ℚ) ≤ (1921/1920:ℚ)^7800 := by
    rw [show (7800:ℕ) = 975*8 by decide,pow_mul]
    exact le_trans (by norm_num : (579/10:ℚ) ≤ (1661/1000)^8)
      (pow_le_pow_left₀ (by norm_num) (by decide +kernel) _)
  have h₁ (r : ℕ) : 1 + (r:ℚ)/1920 ≤ (1921/1920:ℚ)^r := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,Nat.cast_nonneg (α:=ℚ) r]
  rw [pow_add]
  have hh := mul_le_mul h₀ (h₁ (k-3005)) (by
    exact add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    (le_trans (by norm_num) h₀)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num))
  push_cast [Nat.cast_sub hk]
  linarith only [show (3005:ℚ) ≤ k by exact_mod_cast hk,
    show 3005*(cut k 300:ℚ) ≤ 699*k by exact_mod_cast (ends hk).2]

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

private theorem accuracy {t : ℕ} (ht : 3107 ≤ t) (j : ℕ) :
    7*waveCost t*(t+2049)*(t+1)^2*(sigma j*t) ≤ 10*2^(margin j t) := by
  have hcost : waveCost t ≤ 8 := by
    have hs : 55 ≤ Nat.sqrt (t+1) := Nat.le_sqrt.mpr (by omega)
    exact Nat.succ_le_succ ((Nat.div_le_div_left hs (by decide)).trans (by decide))
  let J := (t-3107)/103
  have h₀ : 16*t ≤ 3210*(J+16) := by unfold J; omega
  have h₁ : 16*(t+1) ≤ 3211*(J+16) := by unfold J; omega
  have h₂ : 16*(t+2049) ≤ 5259*(J+16) := by unfold J; omega
  have hσ : 9747131861834640*sigma j ≤ 10*2^(hm j) := by
    unfold sigma
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have hp : 16^4*(7*waveCost t*(t+2049)*(t+1)^2*t) ≤ 9747131861834640*(J+16)^4 := by
    calc
      _ = 7*waveCost t*(16*(t+2049))*(16*(t+1))^2*(16*t) := by ring
      _ ≤ 7*8*(5259*(J+16))*(3211*(J+16))^2*(3210*(J+16)) := by
        gcongr
      _ = 9747131861834640*(J+16)^4 := by ring
  have hq := (Nat.mul_le_mul_left 9747131861834640 (grow J))
  have hr : 16^4*(7*waveCost t*(t+2049)*(t+1)^2*t) ≤ 16^4*(9747131861834640*2^J) :=
    hp.trans (hq.trans_eq (by ring))
  have hs := Nat.le_of_mul_le_mul_left hr (by norm_num)
  calc
    _ = (7*waveCost t*(t+2049)*(t+1)^2*t)*sigma j := by ring
    _ ≤ (9747131861834640*2^J)*sigma j := Nat.mul_le_mul_right _ hs
    _ = (9747131861834640*sigma j)*2^J := by ring
    _ ≤ (10*2^(hm j))*2^J := Nat.mul_le_mul_right _ hσ
    _ = 10*2^(margin j t) := by unfold margin; rw [pow_add]; ring

private theorem schedule {k t j : ℕ} (hk : 3005 ≤ k) (ht : k = 3005*t/3107) (hj : j ≤ 299) :
    boxRange t (margin j t) 0 (cut k j) (level k (steps j)) := by
  obtain ⟨-,h40,-,he⟩ := boxes ⟨j,by omega⟩
  dsimp only at h40 he
  have hJ : 3005*((t-3107)/103) ≤ 31*(k-3005) := by
    have h₁ := Nat.div_mul_le_self (t-3107) 103
    have h₂ : 3005*t ≤ 3107*k+3107-1 := by omega
    generalize (t-3107)/103 = J at h₁ ⊢
    rcases Nat.eq_zero_or_pos J with h₀|h₀
    · simp [h₀]
    · omega
  obtain ⟨g,hg⟩ : ∃ g, hm j = g+40 := ⟨hm j-40,by omega⟩
  obtain ⟨d,hd⟩ : ∃ d, k = 3005+d := ⟨k-3005,by omega⟩
  have hm : 3005*margin j t ≤ hm j*k ∧ 3005*(margin j t-9) ≤ (hm j-9)*k := by
    unfold margin
    rw [hg,hd]
    rw [hd,Nat.add_sub_cancel_left] at hJ
    have h₁ : 31*d ≤ g*d+40*d := by nlinarith [Nat.zero_le (g*d)]
    constructor
    · nlinarith
    · rw [show g+40+(t-3107)/103-9 = g+31+(t-3107)/103 by omega,
        show g+40-9 = g+31 by omega]
      nlinarith
  have hu : 3005*cut k j ≤ upper j*k := by
    have h : cut k j ≤ k := (anti k (Nat.zero_le j)).trans_eq (first k)
    unfold upper
    rcases le_total 3005 (edge j+1) with hh|hh
    · rw [min_eq_left hh]
      omega
    · rw [min_eq_right hh,Nat.add_mul,one_mul]
      unfold cut
      omega
  have hv : 3005*3200*level k (steps j) ≤ (187*3200 + 7014*steps j)*k := by
    have he := Nat.div_mul_le_self (cut k 300*steps j) 320
    have he' := Nat.div_mul_le_self (186*k) 3005
    have hr := Nat.div_mul_le_self (3*steps j+399) 400
    unfold level reserve
    linarith only [he,he',hr,Nat.mul_le_mul_right (steps j) (ends hk).2,
      Nat.mul_le_mul_right (steps j) hk,hk]
  unfold boxRange
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left
    constructor <;> linarith only [Nat.mul_le_mul_right k h₁,Nat.mul_le_mul_right k h₂,
      hm.1,hm.2,hu,hv,hk,show 3107*k ≤ 3005*t by omega]
  · right
    constructor <;> linarith only [Nat.mul_le_mul_right k h₁,Nat.mul_le_mul_right k h₂,
      hm.1,hm.2,hu,hv,hk,show 3107*k ≤ 3005*t by omega]

private theorem mass {k t : ℕ} (hk : 3005 ≤ k) (ht : k = 3005*t/3107) :
    29/10 ≤ (t:ℚ)*density (through (2^(cut k 300))) := by
  have ⟨hl,hu⟩ := ends hk
  have h := Profile.scale_floor (show 7 ≤ cut k 300 by omega)
  have hd : 0 ≤ density (through (2^(cut k 300))) :=
    (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have he : 3107*(cut k 300:ℚ) ≤ 699*t := by
    exact_mod_cast (show 3107*cut k 300 ≤ 699*t by omega)
  linarith only [h,hd,mul_le_mul_of_nonneg_right he hd]

private theorem component {k : ℕ} (hk : 3005 ≤ k) (j : ℕ) (hj : j ≤ 299)
    (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime ∧ 2^(cut k (j+1)*1) < p) :
    budget Q (k*1) ≤ (k:ℚ)*((1:ℕ):ℚ)*toll j := by
  let e := edge (j+1)
  let l := cut k (j+1)
  have hl : e ≤ l := by
    have hh := Nat.mul_le_mul_left e hk
    change e ≤ (e*k+3004)/3005
    omega
  have hlo : 0 < e := by unfold e edge; omega
  have hhi : e ≤ 3005 := Nat.sub_le _ _
  have hlk : l ≤ k := (anti k (Nat.zero_le _)).trans_eq (first k)
  have hleft : (e:ℚ)*k ≤ 3005*l := by
    exact_mod_cast (show e*k ≤ 3005*((e*k+3004)/3005) by omega)
  have hright : 3005*(l:ℚ) ≤ ((e:ℚ)+1)*k := by
    exact_mod_cast (show 3005*((e*k+3004)/3005) ≤ (e+1)*k by rw [Nat.add_mul,one_mul]; omega)
  have he : (0:ℚ) < e := by exact_mod_cast hlo
  have he' : (e:ℚ) ≤ 3005 := by exact_mod_cast hhi
  have hl' : (e:ℚ) ≤ l := by exact_mod_cast hl
  have hk' : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨h₀,h₁⟩ := quote_test ⟨j,by omega⟩
  have ht : (k:ℚ)/l ≤ 3005/(e:ℚ) := by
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
  exact add_le_add_left (add_le_add_right ((div_le_div_iff₀ hk' (by norm_num : (0:ℚ) < 3005)).mpr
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

private theorem slice {k n a x j : ℕ} (hk : 3005 ≤ k) (ht : k = 3005*Nat.log 2 n/3107)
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
  have ht0 : 3107 ≤ t := by unfold t; omega
  have hw : ∀ p, 0 ≤ w p ∧ |w p| ≤ 1 := weight_bounds (b:=k) (by positivity) (by decide)
  -- Every weight in the slice is at most c.
  obtain ⟨c,hcd⟩ : ∃ c : ℚ, c = ((3005-edge (j+1) : ℕ) : ℚ)/3005 := ⟨_,rfl⟩
  have hedge : edge (j+1) < 3005 := by unfold edge; omega
  have hc : 0 < c := by
    rw [hcd]
    exact div_pos (by exact_mod_cast (show 0 < 3005-edge (j+1) by omega)) (by norm_num)
  have hwc : ∀ p ∈ Q, w p ≤ c := by
    intro p hpQ
    have hcut : 3005*cut k (j+1) ≥ edge (j+1)*k := by unfold cut; omega
    have hlog : cut k (j+1) ≤ Nat.log 2 p :=
      Nat.le_log_of_pow_le (by decide) (hp p hpQ).2.2.le
    have hlog' : (edge (j+1):ℚ)*k ≤ 3005*Nat.log 2 p := by
      exact_mod_cast (show edge (j+1)*k ≤ 3005*Nat.log 2 p by omega)
    have hk0 : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    change WeightedShell.fee (k*1) p / (k*((1:ℕ):ℚ)) ≤ c
    rw [hcd]
    unfold WeightedShell.fee
    rw [Nat.cast_sub (by omega : 3005 ≥ edge (j+1)),Nat.mul_one,Nat.cast_one,mul_one,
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
  have hu := (aggregate_profile_at 1 (ready hk (s:=steps j)) a x D (by omega) hs2 le_rfl Q w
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

private theorem charge {k n a x : ℕ} (hk : 3005 ≤ k) (ht : k = 3005*Nat.log 2 n/3107)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    let A := sift (through (2^(cut k 300))) a (a+x)
    let M := (x:ℚ)*density (through (2^(cut k 300)))
    ((∑ m ∈ A, loss (cut k 300) k m : ℕ):ℚ) ≤ k*(91651/100000:ℚ)*M := by
  intro A M
  let P := shell (cut k 300) k
  let f := fun p => weight k 1 p * (A.filter (p ∣ ·)).card
  have hm : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  have hp : ∀ p ∈ P, p.Prime ∧ 2^(cut k 300) < p ∧ p ≤ 2^k := fun p h =>
    ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩
  have hk0 : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hs : (∑ p ∈ P, f p) ≤ 91651/100000*M := by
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
  rw [he,mul_assoc (k:ℚ) (91651/100000) M]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

private theorem lower {k n a x : ℕ} (hk : 3005 ≤ k) (ht : k = 3005*Nat.log 2 n/3107)
    (hn : 0 < n) (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    let S := through (2^(cut k 300))
    let A := (sift S a (a+x)).filter Squarefree
    (985123/1000000:ℚ)*((x:ℚ)*density S) ≤ A.card := by
  intro S A
  have ⟨hl,hu⟩ := ends hk
  let t := Nat.log 2 n
  let z := 2^(cut k 300)
  let M := (x:ℚ)*density S
  have hwidth : 2^(reserve k 1333 + cut k 300*1333/320) ≤ (x:ℚ) := by
    exact_mod_cast (Nat.pow_le_of_le_log hn.ne' (by unfold reserve; omega :
      reserve k 1333 + cut k 300*1333/320 ≤ Nat.log 2 n)).trans hx
  have hs := (fine_profile_at (ready hk (s:=1333)) (by omega)
    a (a+x) x (by decide) (aligned_add a x) hwidth S (fun _ h =>
      ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩)).1
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  have h₁ : (985125/1000000:ℚ)*M ≤ (sift S a (a+x)).card :=
    (mul_le_mul_of_nonneg_right (by decide +kernel : (985125/1000000:ℚ) ≤ 1-fine_fee true 1333)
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
    exact le_trans (by unfold t; omega) (grow (cut k 300) (by omega))
  have h₄ : 1000000*(t:ℚ)*(Repeated.hits n z n).card ≤ 4*x := by
    exact_mod_cast (Nat.mul_le_mul_right _ hz).trans h₃
  have ht0 : (0:ℚ) < t := by exact_mod_cast (show 0 < t by unfold t; omega)
  have h₅ : 29/10 ≤ (t:ℚ)*density S := mass hk ht
  have h₆ : ((Repeated.hits n z n).card:ℚ) ≤ M/500000 := by
    apply le_of_mul_le_mul_left _ ht0
    unfold M
    linarith only [h₄,mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α:=ℚ) x)]
  change (985123/1000000:ℚ)*M ≤ A.card
  linarith only [h₁,h₂,h₆,hM]

end Legendre.Two.Early

namespace Legendre.Two
open Rough WeightedLabels Early

/-- On every segment of length x ≥ n inside the strict square interval,
at least x/(800 ⌊log₂ n⌋) labels are squarefree P₂s with least prime
factor greater than n^(2/9). -/
theorem early_segment_P2 {n a x : ℕ} (ht : 3107 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    x ≤ 800 * Nat.log 2 n * (shortGood n a x 2 9).card := by
  let t := Nat.log 2 n
  let k := 3005*t/3107
  let S := through (2^(cut k 300))
  let A := (sift S a (a+x)).filter Squarefree
  let B := A.filter (fun m => ¬m.primeFactorsList.length ≤ 2)
  let G := shortGood n a x 2 9
  let M := (x:ℚ)*density S
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at ht)
  have hk : 3005 ≤ k := by unfold k t; omega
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
  have hbad : 930759*k*B.card ≤ 1000000*∑ m ∈ sift S a (a+x), loss (cut k 300) k m := by
    have hs : 930759*k ≤ 1000000*(3*k-2*(t+1)) := by
      unfold k at hk ⊢
      omega
    refine (Nat.mul_le_mul_right _ hs).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (hcost.trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)))
  have hh := Early.charge hk rfl hn ha hb hx
  have hbad' : 930759*(k:ℚ)*B.card ≤ 1000000*(k*(91651/100000:ℚ)*M) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℚ) ≤ 1000000))
    exact_mod_cast hbad
  have hm : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ h => (mem_filter.mp h).2)).le
  have hB : (B.card:ℚ) ≤ 984691/1000000*M := by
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
  have hA : (985123/1000000:ℚ)*M ≤ A.card := Early.lower hk rfl hn ha hb hx
  have hg : M ≤ 2315*G.card := by linarith only [hA,hB,hc']
  have hd : 29/10 ≤ (t:ℚ)*density S := Early.mass hk rfl
  have he : (x:ℚ) ≤ 800*t*(G.card:ℚ) := by
    unfold M at hg
    nlinarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℚ) t),
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℚ) x),Nat.cast_nonneg (α:=ℚ) x,
      Nat.cast_nonneg (α:=ℚ) G.card,Nat.cast_nonneg (α:=ℚ) t]
  exact_mod_cast he

/-- Full-window count with strict endpoints and the factor bound explicit. -/
theorem early_squarefree_P2 (n : ℕ) (hn : 3107 ≤ Nat.log 2 n) :
    n ≤ 400 * Nat.log 2 n * ((Ioo (n^2) ((n+1)^2)).filter fun m =>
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
