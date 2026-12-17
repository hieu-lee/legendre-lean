import Legendre.LinearProfile

/-!
# A shorter precision reserve for the signed sieve

For precision s ≥ 1920 use a fixed Euler-product step of 1920/1921.
The smaller allowance requires faster decay of the error. A piecewise
linear bound joins the existing profile to a geometric tail at s = 2560.
-/

namespace Legendre.LinearSieve

-- In units of 10⁻¹⁰ at spacing four. Regenerate with scripts/precision_fees.py.
private def node (i : ℕ) : ℕ :=
  ([1289360,1248280,1208520,1170040,1132800,1096760,1061884,1028136,995480,963884,
     933312,903732,875112,847424,820640,794728,769660,745412,721956,699268,
     677324,656100,635568,615712,596508,577936,559972,542600,525800,509552,
     493840,478648,463956,449748,436008,422720,409872,397448,385432,373812,
     362576,351712,341204,331044,321216,311712,302520,293632,285036,276716,
     268668,260880,253344,246052,238996,232168,225560,219168,212980,206992,
     201196,195588,190160,184904,179816,174892,170124,165508,161040,156712,
     152524,148468,144540,140736,137048,133476,130016,126664,123416,120268,
     117220,114288,111448,108696,106032,103452,100952,98528,96180,93904,
     91700,89564,87492,85484,83540,81656,79828,78056,76340,74676,
     73064,71500,69984,68512,67084,65700,64356,63052,61788,60564,
     59376,58224,57104,56016,54960,53936,52940,51976,51040,50128,
     49244,48384,47548,46736,45948,45180,44436,43712,43008,42324,
     41656,41008,40376,39764,39168,38588,38024,37472,36936,36412,
     35904,35408,34924,34452,33992,33544,33108,32684,32268,31864,
     31468,31084,30708,30340,29980,29632,29292,28960,28632,28312,
     28000] : List ℕ).getD i 0

private def line (s : ℕ) : ℚ :=
  let i := (s-1920)/4
  let r := s%4
  ((4-r)*node i + r*node (i+1) : ℕ) / (4*10^10:ℚ)

def precisionFee (neg : Bool) (s : ℕ) : ℚ :=
  if s < 1920 then fine_fee neg s
  else if s < 2560 then line s
  else 28/10000000 * (319/320)^(s-2560)

def precisionAllowance (s : ℕ) : ℚ := 50*(min s 1920 : ℕ) + 49

private def cellOk (s : ℕ) : Prop :=
  1 ≤ precisionFee true s * 2^(s/164) * 16 ∧
    ∀ neg : Bool, precisionFee neg s ≤ fine_fee neg s ∧
      96049 * precisionFee neg (s+1) + 50 * precisionFee (!neg) (s-320) ≤
        95999 * precisionFee neg s

private instance (s : ℕ) : Decidable (cellOk s) := by unfold cellOk; infer_instance

private theorem cellOk_of {a : ℕ} (h : ∀ i : Fin 160, cellOk (a+i.val)) {s : ℕ}
    (h₁ : a ≤ s) (h₂ : s < a+160) : cellOk s :=
  (by omega : a+(s-a) = s) ▸ h ⟨s-a,by omega⟩

-- Four separate kernel checks keep each reduction cache small and run in parallel.
set_option maxRecDepth 8192 in
private theorem cells₀ : ∀ i : Fin 160, cellOk (1920+i.val) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cells₁ : ∀ i : Fin 160, cellOk (2080+i.val) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cells₂ : ∀ i : Fin 160, cellOk (2240+i.val) := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cells₃ : ∀ i : Fin 160, cellOk (2400+i.val) := by decide +kernel

private theorem cells : ∀ i : Fin 640, let s := 1920+i.val;
    1 ≤ precisionFee true s * 2^(s/164) * 16 ∧
    ∀ neg : Bool, precisionFee neg s ≤ fine_fee neg s ∧
      96049 * precisionFee neg (s+1) + 50 * precisionFee (!neg) (s-320) ≤
        95999 * precisionFee neg s := by
  intro ⟨i,hi⟩
  change cellOk (1920+i)
  rcases (by omega : i < 160 ∨ 160 ≤ i ∧ i < 320 ∨ 320 ≤ i ∧ i < 480 ∨ 480 ≤ i) with
    h|⟨h₁,h₂⟩|⟨h₁,h₂⟩|h
  · exact cellOk_of cells₀ (by omega) (by omega)
  · exact cellOk_of cells₁ (by omega) (by omega)
  · exact cellOk_of cells₂ (by omega) (by omega)
  · exact cellOk_of cells₃ (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem overlap : ∀ i : Fin 320,
    precisionFee true (2240+i.val) ≤ 5 * precisionFee true (2560+i.val) := by
  decide +kernel

theorem precisionAllowance_gt {s : ℕ} (hs : 2 ≤ s) : 50 < precisionAllowance s := by
  have hh : (2:ℚ) ≤ (min s 1920 : ℕ) := by exact_mod_cast (show 2 ≤ min s 1920 by omega)
  unfold precisionAllowance
  linarith

private theorem geometric {s : ℕ} (hs : 2560 ≤ s) (neg : Bool) :
    precisionFee neg s = 28/10000000 * (319/320:ℚ)^(s-2560) := by
  simp only [precisionFee,if_neg (by omega : ¬s < 1920),if_neg (by omega : ¬s < 2560)]

private theorem both {s : ℕ} (hs : 1920 ≤ s) (neg : Bool) :
    precisionFee neg s = precisionFee true s := by
  simp only [precisionFee,if_neg (by omega : ¬s < 1920)]

theorem precisionFee_nonneg (neg : Bool) (s : ℕ) : 0 ≤ precisionFee neg s := by
  unfold precisionFee
  split_ifs
  · exact fine_fee_nonneg _ _
  · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · positivity

theorem precisionFee_le (neg : Bool) (s : ℕ) : precisionFee neg s ≤ fine_fee neg s := by
  by_cases hl : s < 1920
  · rw [precisionFee,if_pos hl]
  by_cases hu : 2560 ≤ s
  · rw [geometric hu,fine_fee_tail hu]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have he := (cells ⟨s-1920,by omega⟩).2 neg
  simpa only [show 1920+(s-1920)=s by omega] using he.1

theorem precision_seed {s : ℕ} (hs : 2 ≤ s) (neg : Bool) :
    1 ≤ precisionFee neg s * (117/115:ℚ)^(s/4) * 16 := by
  by_cases hl : s < 1920
  · rw [precisionFee,if_pos hl]
    exact fee_seed hs neg
  by_cases hu : s < 2560
  · have hb : (2:ℚ)^(s/164) ≤ (117/115:ℚ)^(s/4) := by
      refine le_trans (pow_le_pow_left₀ (by norm_num)
        (by decide +kernel : (2:ℚ) ≤ (117/115)^41) _) ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [both (by omega : 1920 ≤ s) neg]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (precisionFee_nonneg _ _)) (by norm_num : (0:ℚ) ≤ 16))
    simpa only [show 1920+(s-1920)=s by omega] using (cells ⟨s-1920,by omega⟩).1
  let a := s/4-640
  have hh : 1 ≤ (319/320:ℚ)^(4*a)*(117/115:ℚ)^a := by
    rw [pow_mul,←mul_pow]
    exact one_le_pow₀ (by norm_num)
  have he : (1:ℚ) ≤ 28/10000000*(319/320)^3*(117/115)^640*16 := by decide +kernel
  have hw : (319/320:ℚ)^(3+4*a) ≤ (319/320:ℚ)^(s-2560) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold a; omega)
  rw [geometric (by omega),show s/4=640+a by unfold a; omega,pow_add]
  rw [pow_add] at hw
  refine (he.trans (le_mul_of_one_le_right (by positivity) hh)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (by norm_num : (0:ℚ) ≤ 28/10000000)) (by positivity)) (by norm_num))
  generalize (117/115:ℚ)^640 = z
  ring

private theorem payment {s : ℕ} (hs : 2560 ≤ s) (neg : Bool) :
    precisionFee (!neg) (s-320) ≤ 5 * precisionFee neg s := by
  by_cases h : s < 2880
  · rw [both (by omega : 1920 ≤ s-320),both (by omega : 1920 ≤ s) neg]
    simpa only [show 2240+(s-2560)=s-320 by omega,show 2560+(s-2560)=s by omega]
      using overlap ⟨s-2560,by omega⟩
  rw [geometric (by omega),geometric hs,show s-2560 = s-320-2560+320 by omega,pow_add]
  have hp := le_mul_of_one_le_right
    (by positivity : 0 ≤ (28/10000000:ℚ)*(319/320)^(s-320-2560))
    (by decide +kernel : (1:ℚ) ≤ 5*(319/320)^320)
  refine hp.trans_eq ?_
  generalize (319/320:ℚ)^320 = z
  ring

theorem precision_rule {s : ℕ} (hs : 2 ≤ s) (neg : Bool) :
    (neg = true ∧ 1 ≤ precisionFee neg s) ∨
    ((322 ≤ s ∨ neg = false) ∧
      precisionAllowance s * precisionFee neg (s+1) + 50 * precisionFee (!neg) (s-320) ≤
        (precisionAllowance s - 50) * precisionFee neg s) := by
  by_cases hl : s < 1920
  · have ha : precisionAllowance s = allowance s := by
      rw [precisionAllowance,allowance_eq,min_eq_left hl.le,min_eq_left (by omega : s ≤ 2560)]
    have he : precisionFee neg s = fine_fee neg s := if_pos hl
    rw [ha,he]
    rcases fee_rule hs neg with h|⟨hok,h⟩
    · exact Or.inl h
    refine Or.inr ⟨hok,le_trans ?_ h⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (precisionFee_le _ _)
      (le_trans (by norm_num) (allowance_gt hs).le))
      (mul_le_mul_of_nonneg_left (precisionFee_le _ _) (by norm_num))
  have ha : precisionAllowance s = 96049 := by
    rw [precisionAllowance,min_eq_right (by omega : 1920 ≤ s)]
    norm_num
  refine Or.inr ⟨Or.inl (by omega),?_⟩
  rw [ha,show (96049:ℚ)-50=95999 by norm_num]
  by_cases hu : s < 2560
  · have he := (cells ⟨s-1920,by omega⟩).2 neg
    simpa only [show 1920+(s-1920)=s by omega] using he.2
  have hnext : precisionFee neg (s+1) = precisionFee neg s * (319/320) := by
    rw [geometric (by omega),geometric (by omega),show s+1-2560 = s-2560+1 by omega,pow_succ,mul_assoc]
  rw [hnext]
  linarith only [payment (by omega : 2560 ≤ s) neg,precisionFee_nonneg neg s]

end Legendre.LinearSieve
