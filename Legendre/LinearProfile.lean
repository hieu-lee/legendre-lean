import Legendre.Rough

/-!
# A signed majorant on a fine logarithmic grid

One step buys 1/320 of the logarithmic cost of the largest allowed prime.
For each sign we store only one knot every twenty steps, in billionths.
On each cell the charge from the other sign is bounded by the chord
through its knots; summing that chord gives a quadratic numerator for
the current sign. Integer coefficient checks certify the resulting local
inequalities, not any prime gap or finite set of square windows.
-/

namespace Legendre.LinearSieve

/-- Each row stores nine ten-digit knots, read from right to left. -/
private def table (neg : Bool) : List ℕ :=
  if neg then
    [1000000000_1000000000_1000000000_1000000000_1000000000_1000000000_1000000000_1000000000_1000000000,
    0902508267_1007921369_1000000000_1000000000_1000000000_1000000000_1000000000_1000000000_1000000000,
    0344576320_0383304492_0426262497_0473976382_0527055112_0586207056_0652260553_0726189794_0809147716,
    0126949578_0142635226_0159972000_0179126697_0200286506_0223662057_0249491022_0278042383_0309621523,
    0039870984_0045870877_0052611258_0060157294_0068580785_0077960971_0088385454_0099951260_0112766060,
    0010415636_0012125649_0014108262_0016407206_0019073681_0022167792_0025747783_0029860996_0034552336,
    0002550334_0002994356_0003511709_0004113881_0004814134_0005627787_0006572559_0007668963_0008940783,
    0000574698_0000680204_0000804749_0000951530_0001124234_0001327115_0001565075_0001843762_0002169683,
    0000129339_0000151735_0000178415_0000210193_0000248028_0000293046_0000346561_0000410106_0000485463,
    0000036379_0000041045_0000046591_0000053187_0000061037_0000070381_0000081507_0000094757_0000110539,
    0000016527_0000017590_0000018829_0000020278_0000021979_0000023981_0000026344_0000029139_0000032450,
    0000011357_0000011703_0000012085_0000012509_0000012984_0000013519_0000014125_0000014817_0000015611,
    0000010000_0000010233_0000010483_0000010751_0000011041]
  else
    [1380198297_1483689680_1596589798_1720242820_1856261762_2006599241_2173641813_2360337608_2570371836,
    0731033632_0785130124_0842716825_0904142767_0969805127_1040157823_1115722023_1197099077_1284986556,
    0360089018_0393262730_0428095170_0464713934_0503260052_0543889801_0586776821_0632114597_0680119380,
    0128191212_0146150250_0166646837_0190074346_0215395616_0241817835_0269414401_0298265384_0328458305,
    0038684639_0044333991_0050753185_0058045626_0066329758_0075741603_0086437807_0098599314_0112435820,
    0010619011_0012344008_0014322492_0016587785_0019177438_0022133823_0025504820_0029344616_0033714637,
    0002539166_0002991940_0003522692_0004143282_0004866980_0005708635_0006684875_0007814332_0009117896,
    0000571794_0000675382_0000797625_0000941806_0001111788_0001312120_0001548163_0001826245_0002153763,
    0000130092_0000152671_0000179504_0000211365_0000249163_0000293966_0000347028_0000409819_0000484066,
    0000036309_0000040982_0000046549_0000053183_0000061092_0000070522_0000081762_0000095156_0000111107,
    0000016525_0000017584_0000018817_0000020258_0000021949_0000023941_0000026293_0000029078_0000032382,
    0000011359_0000011706_0000012088_0000012513_0000012988_0000013523_0000014129_0000014820_0000015612,
    0000010000_0000010233_0000010483_0000010752_0000011043]

private def knot (neg : Bool) (i : ℕ) :=
  (table neg).getD ((i-16)/9) 0 / 10^(10 * ((i-16)%9)) % 10^10

private def width (s : ℕ) := 50*max s 1 - 1

private def bottom (s : ℕ) :=
  if 2560 ≤ s then 1000000000 * 320^(s-2560)
  else 40*width s*1000000000

private def flat (neg : Bool) (i : ℕ) := !neg && i < 48
private def left (neg : Bool) (i : ℕ) :=
  if flat neg i then 1000000000 else knot (!neg) (i-16)
private def right (neg : Bool) (i : ℕ) :=
  if flat neg i then 1000000000 else knot (!neg) (i-15)

private def cell (neg : Bool) (i m : ℕ) :=
  40*width (20*(i+1))*knot neg (i+1) +
    50*(20-m)*((21-m)*left neg i+(19+m)*right neg i)

private def top (neg : Bool) (s : ℕ) :=
  if 2560 ≤ s then 10000 * 319^(s-2560)
  else if neg && s < 640 then bottom s
  else if s < 320 then 40*(15999*knot false 16 + 50*(320-s)*1000000000)
  else cell neg (s/20) (s%20)

/-- Relative error charged to the lower (true) or upper (false) count. -/
def fine_fee (neg : Bool) (s : ℕ) : ℚ := (top neg s : ℚ) / bottom s

/-- The subgrid at 1/80 resolution, also used by the translate sieve. -/
def fee (neg : Bool) (s : ℕ) : ℚ := fine_fee neg (4*s)

private def d (s : ℕ) : ℕ := 50 * min s 2560 + 49

private def active (neg : Bool) (i : ℕ) : Prop :=
  16 ≤ i ∧ i < 128 ∧ (neg = false ∨ 32 ≤ i)

private theorem data :
    ∀ i : Fin 112, ∀ neg : Bool, let j := i.val+16
      (neg = false ∨ 32 ≤ j) →
      (knot neg (j+1) ≤ knot neg j ∧ right neg j ≤ left neg j ∧
       cell neg j 0 ≤ 40 * width (20*j) * knot neg j ∧
       1000000000 ≤ knot neg (j+1) * 2^(20*j/164) * 16 ∧
       (112 ≤ j → knot neg j ≤ 20000)) := by
  decide +kernel

private theorem nodes {i : ℕ} {neg : Bool} (h : active neg i) :
    knot neg (i+1) ≤ knot neg i ∧ right neg i ≤ left neg i ∧
    cell neg i 0 ≤ 40 * width (20*i) * knot neg i ∧
    1000000000 ≤ knot neg (i+1) * 2^(20*i/164) * 16 ∧
    (112 ≤ i → knot neg i ≤ 20000) := by
  have hc := data ⟨i-16,by have := h.2.1; omega⟩ neg
  dsimp only at hc
  rw [Nat.sub_add_cancel h.1] at hc
  exact hc h.2.2

private theorem denom (j : ℕ) : (0 : ℚ) < bottom j := by
  have hw : 0 < width j := by unfold width; omega
  unfold bottom
  split <;> positivity

/-- Numerator of the fine fee, for integer comparisons. -/
def fineTop (neg : Bool) (s : ℕ) : ℕ := top neg s
/-- Denominator of the fine fee. -/
def fineBottom (s : ℕ) : ℕ := bottom s

theorem fine_fee_eq (neg : Bool) (s : ℕ) : fine_fee neg s = (fineTop neg s : ℚ) / fineBottom s := rfl

theorem fineBottom_pos (s : ℕ) : (0 : ℚ) < fineBottom s := denom s

theorem fine_fee_nonneg (neg : Bool) (s : ℕ) : 0 ≤ fine_fee neg s :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem fee_nonneg (neg : Bool) (s : ℕ) : 0 ≤ fee neg s :=
  fine_fee_nonneg _ _

theorem fine_fee_tail {s : ℕ} (hs : 2560 ≤ s) (neg : Bool) :
    fine_fee neg s = 1/100000 * (319/320:ℚ)^(s-2560) := by
  rw [fine_fee,top,bottom,if_pos hs,if_pos hs,div_pow]
  push_cast
  ring

private def paid (neg : Bool) (s : ℕ) : ℚ :=
  40000000000 * (50*(s:ℚ)-1) * fine_fee neg s

private theorem scaled {s : ℕ} (hs : 2 ≤ s) (hu : s < 2560) (neg : Bool) :
    paid neg s = top neg s := by
  have hw : (bottom s : ℚ) = 40000000000 * (50*(s:ℚ)-1) := by
    rw [bottom,if_neg hu.not_ge,width,max_eq_left (by omega)]
    push_cast [Nat.cast_sub (by omega : 1 ≤ 50*s)]
    ring
  rw [paid,fine_fee,←hw,mul_div_cancel₀ _ (denom _).ne']

theorem fine_fee_small {s : ℕ} (hs : s < 640) : fine_fee true s = 1 := by
  rw [fine_fee,top,if_neg (by omega : ¬2560 ≤ s),if_pos (by simp [hs])]
  exact div_self (denom _).ne'

private def weight (i m : ℕ) : ℚ := 50*(20*(i:ℚ)+m)-1

private def form (neg : Bool) (i m : ℕ) : ℚ :=
  40*weight i 20*knot neg (i+1) +
    50*(20-(m:ℚ))*((21-(m:ℚ))*left neg i+(19+(m:ℚ))*right neg i)

private theorem cell_cast {i m : ℕ} (hi : 16 ≤ i) (hm : m ≤ 20) (neg : Bool) :
    (cell neg i m : ℚ) = form neg i m := by
  rw [cell,width,max_eq_left (by omega)]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 50*(20*(i+1))),
    Nat.cast_sub (by omega : m ≤ 20),Nat.cast_sub (by omega : m ≤ 21)]
  unfold form weight
  push_cast
  ring

private theorem paid_cell {neg : Bool} {i m : ℕ} (h : active neg i) (hm : m < 20) :
    paid neg (20*i+m) = form neg i m := by
  obtain ⟨hl,hu,hh⟩ := h
  have hn : ¬(neg && decide (20*i+m < 640)) = true := by
    rcases hh with rfl|hh
    · simp
    · simp [show ¬20*i+m < 640 by omega]
  rw [scaled (by omega) (by omega),top,if_neg (by omega : ¬2560 ≤ 20*i+m),if_neg hn,
    if_neg (by omega : ¬20*i+m < 320),show (20*i+m)/20=i by omega,
    show (20*i+m)%20=m by omega,cell_cast hl hm.le]

private theorem boundary {neg : Bool} {i : ℕ} (h : active neg i) :
    form neg i 0 ≤ 40 * weight i 0 * knot neg i := by
  have hh := Nat.cast_le (α:=ℚ) |>.mpr (nodes h).2.2.1
  have hi := h.1
  rw [cell_cast hi (by omega),width,max_eq_left (by omega)] at hh
  push_cast [Nat.cast_sub (by omega : 1 ≤ 50*(20*i))] at hh
  simpa only [weight,Nat.cast_zero,add_zero] using hh

private theorem paid_node {neg : Bool} {i : ℕ} (hl : 16 ≤ i) (hu : i ≤ 128)
    (hg : neg = false ∨ 32 ≤ i) :
    paid neg (20*i) ≤ 40 * weight i 0 * knot neg i := by
  rcases hu.eq_or_lt with rfl|h
  · have he : knot neg 128 = 10000 := by cases neg <;> decide +kernel
    rw [paid,fine_fee_tail (by decide),he,weight]
    norm_num
  have hh : active neg i := ⟨hl,h,hg⟩
  simpa only [add_zero] using (paid_cell hh (m:=0) (by decide)).trans_le (boundary hh)

private theorem next_cell {neg : Bool} {i m : ℕ} (h : active neg i) (hm : m < 20) :
    paid neg (20*i+m+1) ≤ form neg i (m+1) := by
  by_cases hh : m+1 < 20
  · rw [add_assoc,paid_cell h hh]
  have hi := h.1
  have hi' := h.2.1
  have hn := paid_node (neg:=neg) (i:=i+1) (by omega) (by omega)
    (h.2.2.imp_right fun h => by omega)
  rw [add_assoc,show m+1=20 by omega,show 20*i+20=20*(i+1) by ring]
  refine hn.trans_eq ?_
  unfold form weight
  push_cast
  ring

/-- The weighted quadratic stays below the chord through its endpoint
quotes. The gap splits into the start slack and two nonnegative
multiples of m(20−m), one from each sign. -/
private theorem chord {neg : Bool} {i m : ℕ} (h : active neg i) (hm : m < 20) :
    20000000000 * fine_fee neg (20*i+m) ≤
      (20-(m:ℚ))*knot neg i + (m:ℚ)*knot neg (i+1) := by
  have hi := h.1
  have hp : (0:ℚ) < 2 * weight i m := by
    unfold weight
    linarith only [show (16:ℚ) ≤ i by exact_mod_cast hi, Nat.cast_nonneg (α:=ℚ) m]
  have h₀ : (0:ℚ) ≤ 20 - m := sub_nonneg.mpr (by exact_mod_cast hm.le)
  have hc := mul_le_mul_of_nonneg_left (boundary h) h₀
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℚ) |>.mpr (nodes h).1)
    (mul_nonneg (Nat.cast_nonneg (α:=ℚ) m) h₀)
  have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℚ) |>.mpr (nodes h).2.1)
    (mul_nonneg (Nat.cast_nonneg (α:=ℚ) m) h₀)
  have he := paid_cell h hm
  apply le_of_mul_le_mul_left _ hp
  unfold paid form weight at he
  unfold form weight at hc
  unfold weight
  push_cast at he hc
  linarith only [hc,h₁,h₂,he]

/-- One step down the quadratic pays precisely for the other sign's
chord, including the boundary between two cells. -/
private theorem parent {neg : Bool} {i m : ℕ} (h : active neg i) (hm : m < 20) :
    paid neg (20*i+m+1) + 2000000000000 * fine_fee (!neg) (20*i+m-320) ≤
      paid neg (20*i+m) := by
  have hu : 20000000000 * fine_fee (!neg) (20*i+m-320) ≤
      (20-(m:ℚ))*left neg i + (m:ℚ)*right neg i := by
    by_cases hz : flat neg i
    · have h₁ : neg = false ∧ i < 48 := by simpa [flat] using hz
      rw [left,right,if_pos hz,if_pos hz,h₁.1,Bool.not_false,fine_fee_small (by have := h₁.2;omega)]
      push_cast
      linarith
    have hh : active (!neg) (i-16) := by
      unfold flat at hz
      obtain ⟨h₁,h₂,h₃⟩ := h
      unfold active
      cases neg <;> simp at hz h₃ ⊢ <;> omega
    rw [left,right,if_neg hz,if_neg hz,show 20*i+m-320=20*(i-16)+m by have := h.1;omega,
      show i-15=i-16+1 by have := h.1;omega]
    exact chord hh hm
  have hn := next_cell h hm
  rw [paid_cell h hm]
  unfold form at hn ⊢
  push_cast at hn
  linarith only [hu,hn]

private theorem small_paid {s : ℕ} (hl : 2 ≤ s) (hu : s < 320) :
    paid false s = 40*(15999*(knot false 16:ℚ) + 50*(320-(s:ℚ))*1000000000) := by
  rw [scaled hl (by omega),top,if_neg (by omega : ¬2560 ≤ s),if_neg (by simp),if_pos hu]
  push_cast [Nat.cast_sub hu.le]
  rfl

private theorem small_next {s : ℕ} (hl : 2 ≤ s) (hu : s < 320) :
    paid false (s+1) + 2000000000000 * fine_fee true (s-320) ≤ paid false s := by
  rw [small_paid hl hu,fine_fee_small (by omega)]
  by_cases h : s+1 < 320
  · rw [small_paid (by omega) h,Nat.cast_add,Nat.cast_one]
    linarith
  have hh := paid_node (neg:=false) (i:=16) (by decide) (by decide) (by simp)
  have he : s=319 := by omega
  subst s
  change paid false 320 + _ ≤ _
  norm_num [weight] at hh ⊢
  linarith only [hh]

private theorem ordinary {s : ℕ} (hs : 2 ≤ s) (hu : s < 2560) (neg : Bool)
    (hh : neg = false ∨ 640 ≤ s) :
    paid neg (s+1) + 2000000000000 * fine_fee (!neg) (s-320) ≤ paid neg s := by
  by_cases hl : 320 ≤ s
  · let i := s/20
    let m := s%20
    have h : active neg i :=
      ⟨by unfold i; omega,by unfold i; omega,hh.imp_right fun h => by unfold i;omega⟩
    simpa only [show 20*i+m=s by unfold i m;omega] using parent h (m:=m) (by unfold m;omega)
  have hz : neg = false := hh.resolve_right (by omega)
  subst neg
  exact small_next hs (by omega)

private theorem knot_lower {neg : Bool} {i m : ℕ} (h : active neg i) (hm : m < 20) :
    (knot neg (i+1):ℚ) ≤ 1000000000 * fine_fee neg (20*i+m) := by
  have he := paid_cell h hm
  have hpos : (0:ℚ) < 40*weight i m := by
    unfold weight
    linarith only [show (16:ℚ) ≤ i by exact_mod_cast h.1,Nat.cast_nonneg (α:=ℚ) m]
  have hw : weight i m ≤ weight i 20 := by
    unfold weight
    push_cast
    linarith only [show (m:ℚ) ≤ 20 by exact_mod_cast hm.le]
  have hk := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℚ) (knot neg (i+1)))
  have hh : (40:ℚ)*weight i 20*knot neg (i+1) ≤ form neg i m := by
    have hm' : (m:ℚ) ≤ 20 := by exact_mod_cast hm.le
    have hm₁ : (0:ℚ) ≤ 20-m := by linarith
    have hm₂ : (0:ℚ) ≤ 21-m := by linarith
    exact le_add_of_nonneg_right (by positivity)
  apply le_of_mul_le_mul_left _ hpos
  unfold weight at hk hh ⊢
  unfold paid at he
  push_cast at he
  linarith only [he,hh,hk]

private theorem seed_helper {s : ℕ} {a e : ℕ} (ha : 1000000000 ≤ a * 2^e * 16)
    (he : e ≤ s/164) {x : ℚ} (hx : (a:ℚ) ≤ 1000000000*x) :
    1 ≤ x*(117/115:ℚ)^(s/4)*16 := by
  have hb : (2:ℚ)^e ≤ (117/115:ℚ)^(s/4) := by
    refine le_trans (pow_le_pow_left₀ (by norm_num)
      (by decide +kernel : (2:ℚ) ≤ (117/115)^41) _) ?_
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₀ : (1000000000:ℚ) ≤ a*2^e*16 := by exact_mod_cast ha
  have hh := mul_le_mul hx hb (by positivity) (le_trans (Nat.cast_nonneg _) hx)
  linarith only [h₀,hh]

private theorem seed_cell {neg : Bool} {s : ℕ} (hs : 2 ≤ s) (hu : s < 2560) :
    1 ≤ fine_fee neg s * (117/115:ℚ)^(s/4) * 16 := by
  by_cases ho : neg = true ∧ s < 640
  · rw [ho.1,fine_fee_small ho.2,one_mul]
    exact le_trans (one_le_pow₀ (by norm_num)) (le_mul_of_one_le_right (by positivity) (by norm_num))
  by_cases hl : 320 ≤ s
  · let i := s/20
    let m := s%20
    have h : active neg i := by
      unfold active i
      cases neg <;> simp at ho ⊢ <;> omega
    have hv := knot_lower h (m:=m) (by unfold m; omega)
    rw [show 20*i+m=s by unfold i m;omega] at hv
    exact seed_helper (nodes h).2.2.2.1 (by unfold i; omega) hv
  have hn : neg = false := by cases neg <;> simp at ho ⊢; omega
  subst neg
  refine seed_helper (a:=1000000000) (e:=0) (by decide) (by omega) ?_
  have hval : 1 ≤ fine_fee false s := by
    have hk : (1000000000:ℚ) ≤ knot false 16 := by decide +kernel
    have he := small_paid hs (by omega : s < 320)
    unfold paid at he
    have hs' : (2:ℚ) ≤ s := by exact_mod_cast hs
    have hu' : (s:ℚ) < 320 := by exact_mod_cast (show s<320 by omega)
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < 50*s-1 by linarith)
    linarith only [hk,he,hu']
  push_cast
  linarith

theorem fee_seed {s : ℕ} (hs : 2 ≤ s) (neg : Bool) :
    1 ≤ fine_fee neg s * (117/115:ℚ)^(s/4) * 16 := by
  by_cases hu : s < 2560
  · exact seed_cell hs hu
  let a := s/4-640
  have hh : 1 ≤ (319/320:ℚ)^(4*a)*(117/115:ℚ)^a := by
    rw [pow_mul,←mul_pow]
    exact one_le_pow₀ (by norm_num)
  have hc : (1:ℚ) ≤ 1/100000*(319/320)^3*(117/115)^640*16 := by decide +kernel
  have he := hc.trans (le_mul_of_one_le_right (by positivity) hh)
  rw [fine_fee_tail (by omega),show s/4=640+a by unfold a;omega,pow_add]
  have hw : (319/320:ℚ)^(3+4*a) ≤ (319/320:ℚ)^(s-2560) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold a; omega)
  rw [pow_add] at hw
  refine he.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (by norm_num : (0:ℚ) ≤ 1/100000)) (by positivity)) (by norm_num)))
  generalize (117/115:ℚ)^640 = z
  ring

/-- Deleting the shell that earns one precision step loses at most
50 / (50 min(s,2560) + 49) of the entering density. -/
def allowance (s : ℕ) : ℚ := d s

private theorem near_tail {s : ℕ} (hl : 2240 ≤ s) (hu : s < 2560) (neg : Bool) :
    fine_fee neg s ≤ 1/50000 := by
  let i := s/20
  let m := s%20
  have h : active neg i := by unfold active i; omega
  have hm : m < 20 := by unfold m; omega
  have hh := chord h hm
  rw [show 20*i+m=s by unfold i m;omega] at hh
  have h₁ : (knot neg i:ℚ) ≤ 20000 := by exact_mod_cast (nodes h).2.2.2.2 (by unfold i;omega)
  have h₂ : (knot neg (i+1):ℚ) ≤ 20000 := (Nat.cast_le.mpr (nodes h).1).trans h₁
  linarith only [hh,mul_le_mul_of_nonneg_left h₁
    (sub_nonneg.mpr (by exact_mod_cast hm.le) : (0:ℚ) ≤ 20-m),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℚ) m)]

private theorem tail_payment {s : ℕ} (hs : 2560 ≤ s) (neg : Bool) :
    fine_fee (!neg) (s-320) ≤ 6 * fine_fee neg s := by
  by_cases hu : s < 2880
  · have hh := near_tail (s:=s-320) (by omega) (by omega) (!neg)
    rw [fine_fee_tail hs]
    refine hh.trans (le_trans (by decide +kernel :
      (1/50000:ℚ) ≤ 6*(1/100000*(319/320)^320)) ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)) (by norm_num)
  rw [fine_fee_tail (by omega),fine_fee_tail hs,show s-2560 = s-320-2560+320 by omega,pow_add]
  have hp := le_mul_of_one_le_right
    (by positivity : 0 ≤ (1/100000:ℚ)*(319/320)^(s-320-2560))
    (by decide +kernel : (1:ℚ) ≤ 6*(319/320)^320)
  refine hp.trans_eq ?_
  generalize (319/320:ℚ)^320 = z
  ring

theorem fee_rule {s : ℕ} (hs : 2 ≤ s) (neg : Bool) :
    (neg = true ∧ 1 ≤ fine_fee neg s) ∨
    ((322 ≤ s ∨ neg = false) ∧
      allowance s * fine_fee neg (s+1) + 50 * fine_fee (!neg) (s-320) ≤
        (allowance s - 50) * fine_fee neg s) := by
  by_cases ht : neg = true ∧ s < 640
  · exact Or.inl ⟨ht.1,by rw [ht.1,fine_fee_small ht.2]⟩
  have h : neg = false ∨ 640 ≤ s := by cases neg <;> simp at ht ⊢; exact ht
  right
  refine ⟨h.symm.imp_left (fun _ => by omega),?_⟩
  by_cases hu : s < 2560
  · have hh := ordinary hs hu neg h
    unfold paid at hh
    rw [allowance,d,min_eq_left hu.le]
    push_cast at hh ⊢
    linarith only [hh]
  · have ha : allowance s = 128049 := by
      rw [allowance,d,min_eq_right (by omega : 2560 ≤ s)]
      norm_num
    have hnext : fine_fee neg (s+1) = fine_fee neg s * (319/320) := by
      rw [fine_fee_tail (by omega),fine_fee_tail (by omega),show s+1-2560 = s-2560+1 by omega,pow_succ,mul_assoc]
    rw [ha,hnext]
    linarith only [tail_payment (by omega : 2560 ≤ s) neg, fine_fee_nonneg neg s]

theorem allowance_eq (s : ℕ) :
    allowance s = 50 * (min s 2560 : ℕ) + 49 := by
  rw [allowance,d]
  push_cast
  rfl

theorem allowance_gt {s : ℕ} (hs : 2 ≤ s) : 50 < allowance s := by
  have : 50 < d s := by unfold d; omega
  unfold allowance
  exact_mod_cast this

end Legendre.LinearSieve
