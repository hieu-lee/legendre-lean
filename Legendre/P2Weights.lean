import Legendre.Switched
import Legendre.WeightedLabels
import Legendre.Buchstab
import Legendre.ShellSplit
import Legendre.Distribution

/-!
# Weighted cofactor schedules for two-almost-primes

Each of the three targets uses a 70-row certificate. A row records the
largest first-coordinate exponent and the precision purchased for its
cofactor mask. Each pays for exactly one aggregate divisor error,
independently of how many primes lie in that slice.
-/

open Finset
namespace Legendre.Two
open WeightedShell WeightedLabels Reciprocal Rough LinearSieve

def height : Regime → ℕ
  | .high => 9000
  | _ => 9998

def debit : Regime → ℚ
  | .regular => 82579/100000
  | .high => 57623/100000
  | .quarter => 83554/100000

private def edge (reg : Regime) (j : ℕ) :=
  (match reg with
    | .regular => [9998,9759,9551,9384,9231,9092,8953,8828,8689,8564,8439,8328,8203,
       8092,7967,7856,7759,7647,7536,7439,7328,7231,7133,7036,6939,6828,
       6731,6633,6536,6439,6341,6231,6133,6036,5939,5855,5772,5676,5598,
       5520,5449,5379,5301,5223,5152,5082,5004,4926,4848,4777,4707,4629,
       4551,4488,4418,4347,4277,4215,4152,4082,4011,3941,3879,3816,3746,
       3675,3605,3543,3472,3402]
    | .high => [9000,8827,8667,8524,8399,8292,8203,8113,8024,7935,7845,7756,7667,
       7577,7488,7399,7327,7256,7184,7112,7041,6969,6899,6827,6755,6684,
       6612,6541,6469,6399,6327,6255,6184,6131,6059,5987,5916,5863,5808,
       5755,5697,5646,5596,5546,5496,5445,5405,5365,5315,5265,5214,5164,
       5114,5064,5013,4963,4913,4863,4822,4772,4732,4682,4632,4591,4551,
       4511,4461,4420,4380,4330]
    | .quarter => [9998,9755,9545,9369,9203,9056,8911,8775,8639,8515,8379,8253,8129,
       8015,7900,7785,7671,7556,7441,7327,7223,7108,6993,6879,6764,6649,
       6535,6431,6316,6201,6087,5972,5868,5763,5665,5589,5513,5436,5355,
       5284,5208,5132,5055,4974,4903,4827,4751,4680,4604,4528,4458,4387,
       4317,4241,4164,4083,4000,3912,3825,3731,3637,3537,3432,3321,3215,
       3098,2986,2869,2746,2617] : List ℕ).getD (min j 70) (cutoff reg)

private def steps (reg : Regime) (j : ℕ) :=
  (match reg with
    | .regular => [239,257,272,284,295,305,315,324,334,343,352,360,369,
       377,386,394,401,409,417,424,432,439,446,453,460,468,
       475,482,489,496,503,511,518,525,532,538,544,553,563,
       573,582,591,601,611,620,629,639,649,659,668,677,687,
       697,705,714,723,732,740,748,757,766,775,783,791,800,
       809,818,826,835,844]
    | .high => [242,252,261,269,276,282,287,292,297,302,307,312,317,
       322,327,332,336,340,344,348,352,356,360,364,368,372,
       376,380,384,388,392,396,400,403,407,411,415,418,421,
       424,428,433,438,443,448,453,457,461,466,471,476,481,
       486,491,496,501,506,511,515,520,524,529,534,538,542,
       546,551,555,559,564]
    | .quarter => [319,343,363,380,396,410,424,437,450,462,475,487,499,
       510,521,532,543,554,565,576,586,597,608,619,630,641,
       652,662,673,684,695,706,716,726,739,752,765,778,792,
       804,817,830,843,857,869,882,895,907,920,933,945,957,
       969,982,995,1009,1023,1038,1053,1069,1085,1102,1120,1139,1157,
       1177,1196,1216,1237,1259] : List ℕ).getD j 0

private def exponent (reg : Regime) (j : ℕ) := (cutoff reg*steps reg j + 639)/320

private def quote (reg : Regime) (j : ℕ) : ℚ :=
  ((match reg with
    | .regular => [2420,4574,6338,7982,9500,11040,12446,14033,15482,16953,18277,19789,21151,
       22708,24111,25354,26808,28270,29565,31069,32401,33766,35135,36523,38136,39567,
       41033,42507,44002,45535,47285,48871,50465,52085,53509,54937,56614,57998,59401,
       60696,61989,63449,64932,66301,67669,69215,70786,72382,73858,75334,77005,78704,
       80098,81670,83290,84914,86374,87880,89580,91335,93096,94681,96319,98170,100084,
       102007,103742,105766,107803,109822]
    | .high => [1941,3771,5434,6912,8194,9273,10376,11479,12595,13735,14876,16030,17211,
       18393,19589,20566,21540,22537,23545,24548,25576,26585,27634,28695,29751,30834,
       31914,33021,34109,35240,36385,37526,38387,39569,40764,41957,42857,43799,44716,
       45729,46628,47518,48415,49321,50253,50991,51733,52670,53615,54588,55552,56525,
       57507,58520,59522,60535,61557,62404,63446,64288,65350,66424,67313,68188,69071,
       70186,71109,72018,73166,74164]
    | .quarter => [2461,4637,6498,8286,9896,11510,13048,14610,16056,17666,19181,20695,22108,
       23553,25019,26494,28005,29539,31082,32512,34117,35748,37392,39078,40792,42522,
       44126,45930,47768,49624,51531,53288,55093,56808,58159,59528,60935,62436,63771,
       65219,66689,68201,69817,71254,72817,74404,75909,77546,79211,80769,82374,83983,
       85759,87591,89556,91610,93834,96083,98571,101123,103911,106925,110212,113456,117163,
       120846,124843,129225,134036,138570] : List ℕ).getD j 0 : ℚ) / 100000

private def rate (reg : Regime) (j : ℕ) := 1 + fine_fee false (steps reg j)

private def toll (reg : Regime) (j : ℕ) :=
  quote reg j - 1 + (edge reg (j+1):ℚ)/height reg + 1/100000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
private theorem quote_test :
    ∀ reg : Regime, ∀ j : Fin 70, 0 ≤ quote reg j ∧
      (height reg:ℚ) / edge reg (j.val+1) ≤
        ∑ t ∈ range 12, quote reg j ^ t / (Nat.factorial t : ℚ) := by
  intro reg
  cases reg <;> decide +kernel

private theorem certificate :
    ∀ reg : Regime, ∀ j : Fin 70,
      let e := edge reg j
      let f := edge reg (j.val+1)
      let s := steps reg j
      let v := exponent reg j
      f ≤ e ∧ cutoff reg ≤ f ∧ e ≤ height reg ∧
      2 ≤ s ∧ cutoff reg*s + 320 ≤ 320*v ∧
      ((3*e+4*v+7 ≤ 40000 ∧ e+1 ≤ 10000) ∨ (3*v+4*e+7 ≤ 40000 ∧ v+1 ≤ 10000)) := by
  intro reg
  cases reg <;> decide +kernel

private def Affordable (reg : Regime) (R : ℕ → ℚ) (D : ℚ) : Prop :=
  0 ≤ R 69 ∧
    (∀ j : Fin 69, 0 ≤ R j - R (j.val+1)) ∧
    R 69*toll reg 69 +
      ∑ j ∈ range 69, (R j - R (j+1))*toll reg j ≤ D-1/100000

private instance (reg : Regime) (R : ℕ → ℚ) (D : ℚ) : Decidable (Affordable reg R D) := by
  unfold Affordable
  infer_instance

set_option maxHeartbeats 1600000 in
private theorem price_test :
    ∀ reg : Regime, Affordable reg (rate reg) (debit reg) := by
  intro reg
  cases reg <;> decide +kernel

private theorem height_pos (reg : Regime) : 0 < (height reg:ℚ) := by cases reg <;> decide

private theorem antitone_edge (reg : Regime) : Antitone (edge reg) := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases hj : j < 70
  · exact (certificate reg ⟨j,hj⟩).1
  · unfold edge
    rw [min_eq_right (by omega : 70 ≤ j+1),min_eq_right (by omega : 70 ≤ j)]

private theorem component (reg : Regime) {k j : ℕ} (hk : 100000 ≤ k) (hj : j ≤ 69)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2^(edge reg (j+1)*k) < p) :
    budget P (height reg*k) ≤ (height reg:ℚ)*k*toll reg j := by
  obtain ⟨hl,hu⟩ := quote_test reg ⟨j,by omega⟩
  have hh : edge reg (j+1) ≤ edge reg j ∧ cutoff reg ≤ edge reg (j+1) ∧ edge reg j ≤ height reg := by
    obtain ⟨h₁,h₂,h₃,_⟩ := certificate reg ⟨j,by omega⟩
    exact ⟨h₁,h₂,h₃⟩
  have hcut : 4 ≤ cutoff reg := by cases reg <;> decide
  exact budget_quote hk (l:=edge reg (j+1)) (b:=height reg) (by omega) (by omega) hl hu hp

private theorem schedule (reg : Regime) {k t j r : ℕ} (hk : 2 ≤ k) (ht : 20000*k+3*r ≤ 2*t) (hj : j ≤ 69) :
    2 ≤ steps reg j ∧ cutoff reg*steps reg j + 320 ≤ 320*exponent reg j ∧
      admissible t (k+r) (edge reg j*k) (exponent reg j*k) := by
  have hstep (u v : ℕ) (h : 3*u+4*v+7 ≤ 40000 ∧ u+1 ≤ 10000) :
      3*(u*k)+4*(v*k)+6*(k+r)+2 ≤ 4*t ∧ u*k+(k+r) ≤ t+1 := by
    have h₁ := Nat.mul_le_mul_right k h.1
    have h₂ := Nat.mul_le_mul_right k h.2
    simp only [add_mul,mul_assoc,one_mul] at h₁ h₂
    omega
  obtain ⟨_,_,_,hs,hv,h⟩ := certificate reg ⟨j,by omega⟩
  exact ⟨hs,hv,Or.imp (hstep _ _) (hstep _ _) h⟩

private def weight (reg : Regime) (k p : ℕ) : ℚ := WeightedShell.fee (height reg*k) p / (height reg*(k:ℚ))

private theorem weight_bounds (reg : Regime) {k : ℕ} (hk : 0 < k) (p : ℕ) :
    0 ≤ weight reg k p ∧ |weight reg k p| ≤ 1 := by
  have hb := height_pos reg
  have hh : 0 ≤ weight reg k p := by unfold weight; positivity
  refine ⟨hh,?_⟩
  rw [abs_of_nonneg hh,weight,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.sub_le (height reg*k) (Nat.log 2 p)

private theorem component_weight (reg : Regime) {k j : ℕ} (hk : 100000 ≤ k) (hj : j ≤ 69)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2^(edge reg (j+1)*k) < p)
    {M : ℚ} (hm : 0 ≤ M) :
    (∑ p ∈ P, M * (weight reg k p / p)) ≤ M * toll reg j := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hm
  have hb := height_pos reg
  have hk0 : 0 < k := by omega
  have h : (∑ p ∈ P, weight reg k p / p) = budget P (height reg*k) / (height reg*(k:ℚ)) := by
    unfold weight budget
    rw [div_eq_mul_inv (∑ p ∈ P, (WeightedShell.fee (height reg*k) p:ℚ) / p),sum_mul]
    exact sum_congr rfl fun _ _ => by rw [← div_eq_mul_inv,div_right_comm]
  rw [h, div_le_iff₀ (by positivity),mul_comm (toll reg j)]
  exact component reg hk hj hp

private theorem weighted_total (reg : Regime) {R : ℕ → ℚ} {D : ℚ}
    (hprice : Affordable reg R D) {k : ℕ} (hk : 100000 ≤ k)
    {M : ℚ} (hm : 0 ≤ M) {a : ℕ → ℚ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2^(cutoff reg*k) < p ∧ p ≤ 2^(height reg*k))
    (h : ∀ j ≤ 69, ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, p ≤ 2^(edge reg j*k)) →
      (∑ p ∈ Q, a p) ≤ R j * M * (∑ p ∈ Q, weight reg k p / p) + M/10000000) :
    (∑ p ∈ P, a p) ≤ D*M := by
  let u := fun j => 2^(edge reg j*k)
  let b := fun p => M*(weight reg k p / p)
  have hu : Antitone u := fun _ _ hj =>
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k (antitone_edge reg hj))
  have hp₀ : ∀ p ∈ P, p ≤ u 0 := by
    intro p h
    change p ≤ 2^(edge reg 0*k)
    rw [show edge reg 0 = height reg by cases reg <;> decide]
    exact (hp p h).2.2
  have hs : ∀ j ≤ 69, ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, p ≤ u j) →
      (∑ p ∈ Q, a p) ≤ R j * (∑ p ∈ Q, b p) + M/10000000 := by
    intro j hj Q hq hb
    unfold b
    rw [← mul_sum,← mul_assoc]
    exact h j hj Q hq hb
  refine (LinearSieve.split_shell u (R) a b P hu hp₀ hs).trans ?_
  have h₁ : ∑ p ∈ P, b p ≤ M*toll reg 69 := by
    apply component_weight reg hk le_rfl _ hm
    intro p h
    rw [show edge reg (69+1) = cutoff reg by cases reg <;> decide]
    exact ⟨(hp p h).1,(hp p h).2.1⟩
  have h₂ : (∑ j ∈ range 69, (R j - R (j+1)) * ∑ p ∈ P with u (j+1) < p, b p)
      ≤ ∑ j ∈ range 69, (R j - R (j+1)) * (M*toll reg j) := by
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    apply mul_le_mul_of_nonneg_left _ (hprice.2.1 ⟨j,hj'⟩)
    apply component_weight reg hk hj'.le _ hm
    intro p h
    obtain ⟨hP,hcut⟩ := mem_filter.mp h
    exact ⟨(hp p hP).1,hcut⟩
  refine (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hprice.1) h₂) _).trans ?_
  have he : (∑ j ∈ range 69, (R j-R (j+1)) * (M*toll reg j)) =
      M * ∑ j ∈ range 69, (R j-R (j+1)) * toll reg j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  norm_num only [Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hprice.2.2 hm,hm]

private theorem charged (reg : Regime) {k n r : ℕ} {I : Finset ℕ} {x : ℚ}
    (hk : 1000000 ≤ k) (data : SieveData k n r I x)
    {R : ℕ → ℚ} {D : ℚ} (hprice : Affordable reg R D)
    (rebate : ∀ j ≤ 69, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≤ 2^(edge reg j*k)) →
      let A := samples I (2^(cutoff reg*k))
      let M := x * density (through (2^(cutoff reg*k)))
      let w := weight reg k
      let S := ∑ p ∈ P, w p*(A.filter (p ∣ ·)).card
      S ≤ rate reg j*M*(∑ p ∈ P, w p/p)+M/10000000 →
      S ≤ R j*M*(∑ p ∈ P, w p/p)+M/10000000) :
    let S := through (2^(cutoff reg*k))
    let A := samples I (2^(cutoff reg*k))
    let M := x*density S
    retained reg*M ≤ A.card ∧
    ((∑ m ∈ A, loss (cutoff reg*k) (height reg*k) m : ℕ):ℚ) ≤ (height reg:ℚ)*k*D*M := by
  intro S A M
  obtain ⟨ha,hc⟩ := lift_samples reg hk data
  refine ⟨ha,?_⟩
  let P := shell (cutoff reg*k) (height reg*k)
  let a := fun p => weight reg k p * (A.filter (p ∣ ·)).card
  have hm : 0 ≤ M := mul_nonneg data.vol (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have hp : ∀ p ∈ P, p.Prime ∧ 2^(cutoff reg*k) < p ∧ p ≤ 2^(height reg*k) := by
    intro p h
    obtain ⟨hl,hu⟩ := mem_filter.mp h
    exact ⟨hu,mem_Ioc.mp hl⟩
  have hs : (∑ p ∈ P, a p) ≤ D*M := by
    apply weighted_total reg hprice (by omega : 100000 ≤ k) hm hp
    intro j hj Q hq htop
    refine rebate j hj Q (fun p h => ⟨(hp p (hq h)).1,htop p h⟩) ?_
    obtain ⟨hs,hv,hadm⟩ := schedule reg (by omega) data.deep hj
    refine hc _ _ _ hs hv hadm Q (weight reg k) ?_
    intro p h
    obtain ⟨hp',hl,_⟩ := hp p (hq h)
    exact ⟨hp',hl,htop p h,weight_bounds reg (by omega) p⟩
  have he : ((∑ m ∈ A, loss (cutoff reg*k) (height reg*k) m : ℕ):ℚ) =
      height reg*(k:ℚ)*(∑ p ∈ P, a p) := by
    have hk0 : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
    rw [incidence,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    dsimp [a,weight]
    have hb := height_pos reg
    rw [Nat.cast_mul]
    field_simp
  rw [he,mul_assoc (height reg*(k:ℚ)) (D) M]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- Apply the weighted schedules to a sample with calibrated shell
bounds, including progression samples with corrected volume. -/
theorem weighted_samples (reg : Regime) {k n r : ℕ} {I : Finset ℕ} {x : ℚ}
    (hk : 1000000 ≤ k) (data : SieveData k n r I x) :
    let S := through (2^(cutoff reg*k))
    let A := samples I (2^(cutoff reg*k))
    let M := x*density S
    retained reg*M ≤ A.card ∧
    ((∑ m ∈ A, loss (cutoff reg*k) (height reg*k) m : ℕ):ℚ) ≤ (height reg:ℚ)*k*debit reg*M :=
  charged reg hk data (price_test reg) (by intros; assumption)

private theorem billed (reg : Regime) : ∀ k n a₀ x r : ℕ, 1000000 ≤ k → LinearSieve.Segment k n a₀ x r →
    let S := through (2^(cutoff reg*k))
    let A := (sift S a₀ (a₀+x)).filter Squarefree
    let M := (x:ℚ)*density S
    retained reg*M ≤ A.card ∧
    ((∑ m ∈ A, loss (cutoff reg*k) (height reg*k) m : ℕ):ℚ) ≤ (height reg:ℚ)*k*debit reg*M := by
  intro k n a₀ x r hk seg
  exact weighted_samples reg hk (segment_data hk seg)

/-- The cube-root regime, also valid on short subintervals. -/
theorem weighted_labels : ∀ k n a₀ x r : ℕ, 1000000 ≤ k → LinearSieve.Segment k n a₀ x r →
    let S := through (2^(3334*k))
    let A := (sift S a₀ (a₀+x)).filter Squarefree
    let M := (x:ℚ)*density S
    (95071/100000:ℚ)*M ≤ A.card ∧
    ((∑ m ∈ A, loss (3334*k) (9998*k) m : ℕ):ℚ) ≤ (9998:ℚ)*k*(82579/100000)*M := by
  simpa only [retained,LinearSieve.cutoff,height,debit,Nat.cast_ofNat]
    using billed .regular

/-- For the last 44 prices only, transfer the first prime to the divisor
side. The initial cutoff y and the resulting prices (in units of 10⁻⁵)
are independently certified by the switched recurrence. -/
private def start (j : ℕ) :=
  ([1650,1650,1625,1650,1625,1650,1625,1650,1650,1650,1650,
    1650,1650,1650,1650,1660,1673,1712,1725,1714,1749,1785,
    1798,1812,1825,1864,1877,1915,1929,1917,1956,1969,1980,
    1993,1979,1992,2031,2016,2027,2088,2101,2087,2073,2086] : List ℕ).getD (j-26) 0

private def reduced (j : ℕ) : ℚ :=
  if j < 26 then rate .high j else
  (([303784,300468,296926,293346,289761,286071,282509,279802,
     276299,272614,269145,266608,263945,261508,258464,255484,
     252626,249703,246975,244241,242063,239986,237380,234888,
     232385,230014,227605,225331,223061,220756,218412,216256,
     214509,212541,210935,209104,207312,205930,204661,203382,
     201893,200695,199586,198240] : List ℕ).getD (j-26) 0 : ℚ) / 100000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
private theorem switched_test :
    ∀ i : Fin 44,
      let j := i.val+26
      Switch.Valid 4287 (edge .high j) (exponent .high j) (start j) (reduced j) := by
  decide +kernel

set_option maxHeartbeats 1800000 in
private theorem reduced_test : Affordable .high reduced (56555/100000) := by
  decide +kernel

/-- A higher roughness cutoff trades some of the certified density
for larger least prime factors. -/
theorem weighted_high : ∀ k n a₀ x r : ℕ, 1000000 ≤ k → LinearSieve.Segment k n a₀ x r →
    let S := through (2^(4287*k))
    let A := (sift S a₀ (a₀+x)).filter Squarefree
    let M := (x:ℚ)*density S
    (75617/100000:ℚ)*M ≤ A.card ∧
    ((∑ m ∈ A, loss (4287*k) (9000*k) m : ℕ):ℚ) ≤ (9000:ℚ)*k*(56555/100000)*M := by
  intro k n a x r hk seg
  refine charged .high hk (segment_data hk seg) reduced_test ?_
  intro j hj P hp A M w S hprev
  by_cases he : j < 26
  · rw [reduced,if_pos he]
    exact hprev
  have ht := switched_test ⟨j-26,by omega⟩
  dsimp only at ht
  rw [Nat.sub_add_cancel (by omega : 26 ≤ j)] at ht
  exact Switch.upper hk seg (by decide) ht (schedule .high (by omega) seg.deep hj).2.2 hp
    (fun p _ => weight_bounds .high (by omega) p)

/-- The quarter-power cutoff leaves a larger family of two-almost-primes. -/
theorem weighted_quarter : ∀ k n a₀ x r : ℕ, 1000000 ≤ k → LinearSieve.Segment k n a₀ x r →
    let S := through (2^(2501*k))
    let A := (sift S a₀ (a₀+x)).filter Squarefree
    let M := (x:ℚ)*density S
    (99625/100000:ℚ)*M ≤ A.card ∧
    ((∑ m ∈ A, loss (2501*k) (9998*k) m : ℕ):ℚ) ≤ (9998:ℚ)*k*(83554/100000)*M := by
  simpa only [retained,LinearSieve.cutoff,height,debit,Nat.cast_ofNat] using billed .quarter

end Legendre.Two
