import Legendre.PrimeVariation

/-!
# Signed differences between adjacent prime-mass blocks

A Haar mask is constant on blocks of b rows and has mean zero on each
adjacent pair. Its partial sums grow with b, but its total variation
shrinks by the same factor. The cofactor bound therefore applies at each
of these scales with the same constants.
-/

open Finset
namespace Legendre.Oscillation

/-- Aligned block of b consecutive rows with index i. -/
def tile (b i : ℕ) := Ico (b*i) (b*(i+1))

@[simp] theorem tile_card (b i : ℕ) : (tile b i).card = b := by
  rw [tile,Nat.card_Ico,Nat.mul_succ,Nat.add_sub_cancel_left]

private lemma tile_index {b i n : ℕ} (hb : 0 < b) (hn : n ∈ tile b i) : n/b = i := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  rw [Nat.mul_comm] at hl hu
  have := (Nat.le_div_iff_mul_le hb).mpr hl
  have := (Nat.div_lt_iff_lt_mul hb).mpr hu
  omega

private lemma split_tile (b i : ℕ) (f : ℕ → ℚ) :
    (∑ n ∈ tile (2*b) i, f n) =
      (∑ n ∈ tile b (2*i), f n) + ∑ n ∈ tile b (2*i+1), f n := by
  unfold tile
  rw [sum_Ico_consecutive f (Nat.mul_le_mul_left b (Nat.le_succ _))
    (Nat.mul_le_mul_left b (Nat.le_succ _)),
    show 2*b*i = b*(2*i) by ring, show 2*b*(i+1) = b*(2*i+1+1) by ring]

private def blockMass (b i : ℕ) := ∑ n ∈ tile b i, cellMass 1 n

private def flip (b : ℕ) (S : Finset ℕ) (i : ℕ) : ℚ :=
  if i ∈ S then if blockMass b (2*i+1) ≤ blockMass b (2*i) then 1 else -1 else 0

private def pulse (b : ℕ) (S : Finset ℕ) (i : ℕ) : ℚ :=
  if i%2 = 0 then flip b S (i/2) else -flip b S (i/2)

private def haar (b : ℕ) (S : Finset ℕ) (n : ℕ) := pulse b S (n/b)

private lemma haar_unit (b : ℕ) (S : Finset ℕ) (n : ℕ) : |haar b S n| ≤ 1 := by
  unfold haar pulse flip
  split_ifs <;> norm_num

private lemma haar_supported {b a c : ℕ} (hb : 0 < b) :
    Supported (haar b (Ico a c)) (2*b*a) (2*b*c) := by
  intro n hn
  have he : n/b/2 ∉ Ico a c := by
    rw [Nat.div_div_eq_div_mul,mem_Ico,Nat.le_div_iff_mul_le (by positivity),
      Nat.div_lt_iff_lt_mul (by positivity),show a*(b*2) = 2*b*a by ring,
      show c*(b*2) = 2*b*c by ring]
    simpa only [mem_Ico] using hn
  simp [haar,pulse,flip,he]

private lemma haar_sum {b : ℕ} (hb : 0 < b) (S : Finset ℕ) (i : ℕ) (f : ℕ → ℚ) :
    (∑ n ∈ tile (2*b) i, haar b S n*f n) =
      flip b S i * ((∑ n ∈ tile b (2*i), f n) - ∑ n ∈ tile b (2*i+1), f n) := by
  rw [split_tile,mul_sub,mul_sum,mul_sum,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun n hn => ?_
    have : (2*i)/2 = i := by omega
    rw [haar,tile_index hb hn,pulse,ite_eq_left (by omega),this]
  · refine sum_congr rfl fun n hn => ?_
    have : (2*i+1)/2 = i := by omega
    rw [haar,tile_index hb hn,pulse,ite_eq_right (by omega),this,neg_mul]

private lemma haar_balanced {b : ℕ} (hb : 0 < b) (S : Finset ℕ) :
    Balanced (haar b S) (2*b) := by
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  refine ⟨⟨by positivity,fun n => (haar_unit b S n).trans (by linarith)⟩,?_⟩
  intro N
  let Q := N/(2*b)
  have hz : (∑ n ∈ range (2*b*Q), haar b S n) = 0 := by
    have ht (i : ℕ) : (∑ n ∈ tile (2*b) i, haar b S n) = 0 := by
      simpa using haar_sum hb S i (fun _ => 1)
    have hh := sum_eq_zero (s:=Ico 0 Q) (fun i _ => ht i)
    unfold tile at hh
    rw [partition_cost,Nat.mul_zero,Nat.Ico_zero_eq_range] at hh
    exact hh
  rw [← sum_range_add_sum_Ico _ (Nat.mul_div_le N (2*b)),hz,zero_add]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun n _ => haar_unit b S n))).trans ?_
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
  have hu := Nat.lt_mul_div_succ N (show 0 < 2*b by positivity)
  rw [Nat.mul_succ] at hu
  exact_mod_cast (show N-2*b*(N/(2*b)) ≤ 2*b by omega)

private lemma haar_sparse {b : ℕ} (hb : 0 < b) (S : Finset ℕ) (h0 : 0 ∉ S) :
    Sparse (haar b S) 2 1 := by
  let V (n : ℕ) : ℚ := 2*b*↑(n/b)
  have hb' : 0 < (b:ℚ) := by exact_mod_cast hb
  refine ⟨⟨by norm_num, fun n => (haar_unit b S n).trans (by norm_num)⟩,
    b,hb',haar_balanced hb S,V,fun i => by unfold V; positivity,?_,?_⟩
  · intro n
    by_cases h : n < b
    · simp [V,haar,pulse,flip,Nat.div_eq_of_lt h,h0]
      positivity
    have hl : (b:ℚ) ≤ n := by exact_mod_cast le_of_not_gt h
    have hu : (b:ℚ)*↑(n/b) ≤ n := by exact_mod_cast Nat.mul_div_le n b
    rw [Nat.cast_one,one_mul,abs_mul,abs_of_pos hb']
    unfold V
    linarith only [mul_le_mul_of_nonneg_left (haar_unit b S n) hb'.le,hl,hu]
  · intro i j hij
    rcases (Nat.div_le_div_right (c:=b) hij).eq_or_lt with he|hl
    · simp [V,haar,he]
    have hu : (i/b:ℕ) + (1:ℚ) ≤ (j/b:ℕ) := by exact_mod_cast hl
    have hh := (abs_sub _ _).trans (add_le_add (haar_unit b S j) (haar_unit b S i))
    rw [Nat.cast_one,one_mul,← mul_sub,abs_mul,abs_of_pos hb']
    unfold V
    linarith only [mul_le_mul_of_nonneg_left hu hb'.le,mul_le_mul_of_nonneg_left hh hb'.le]

/-- Mean reciprocal prime mass per row in an aligned tile. -/
def meanMass (b i : ℕ) := blockMass b i / b

/-- Deviation of one row's prime mass from its tile mean. -/
def rowError (b i n : ℕ) := |cellMass 1 n - meanMass b i|

/-- Total absolute deviation within one tile. -/
def tileError (b i : ℕ) := ∑ n ∈ tile b i, rowError b i n

theorem tileError_nonneg (b i : ℕ) : 0 ≤ tileError b i :=
  sum_nonneg fun _ _ => abs_nonneg _

private lemma recenter {b : ℕ} (hb : 0 < b) (i : ℕ) (c : ℚ) :
    (∑ n ∈ tile b i, |cellMass 1 n - c|) ≤
      tileError b i + |blockMass b i - b*c| := by
  calc
    _ ≤ ∑ n ∈ tile b i, (rowError b i n + |meanMass b i - c|) :=
      sum_le_sum fun n _ => abs_sub_le _ _ _
    _ = _ := by
      rw [sum_add_distrib,sum_const,tile_card,nsmul_eq_mul,← abs_of_nonneg
        (Nat.cast_nonneg (α:=ℚ) b),← abs_mul,mul_sub]
      have h : (b:ℚ)*meanMass b i = blockMass b i :=
        mul_div_cancel₀ _ (by exact_mod_cast hb.ne')
      rw [h,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) b)]
      rfl

private lemma parent_error {b : ℕ} (hb : 0 < b) (S : Finset ℕ) {i : ℕ} (hi : i ∈ S) :
    tileError (2*b) i ≤ (tileError b (2*i) + tileError b (2*i+1)) +
      ∑ n ∈ tile (2*b) i, haar b S n*cellMass 1 n := by
  let c := meanMass (2*b) i
  have he : 2*(b:ℚ)*c = blockMass b (2*i) + blockMass b (2*i+1) := by
    have hh : ((2*b:ℕ):ℚ)*c = blockMass (2*b) i :=
      mul_div_cancel₀ _ (by positivity)
    rw [show blockMass (2*b) i = blockMass b (2*i) + blockMass b (2*i+1) from
      split_tile b i (cellMass 1)] at hh
    push_cast at hh
    exact hh
  have ho : (∑ n ∈ tile (2*b) i, haar b S n*cellMass 1 n) =
      |blockMass b (2*i) - blockMass b (2*i+1)| := by
    rw [haar_sum hb]
    change flip b S i*(blockMass b (2*i) - blockMass b (2*i+1)) = _
    rw [flip,ite_eq_left hi]
    split
    · rw [one_mul,abs_of_nonneg (by linarith)]
    · rw [neg_one_mul,abs_of_nonpos (by linarith)]
  rw [ho,tileError,split_tile]
  refine (add_le_add (recenter hb (2*i) c) (recenter hb (2*i+1) c)).trans ?_
  have h₁ : blockMass b (2*i) - b*c =
      (blockMass b (2*i) - blockMass b (2*i+1))/2 := by linarith only [he]
  have h₂ : blockMass b (2*i+1) - b*c =
      -((blockMass b (2*i) - blockMass b (2*i+1))/2) := by linarith only [he]
  rw [h₁,h₂,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℚ) < 2)]
  exact le_of_eq (by ring)

private lemma pair_sum (f : ℕ → ℚ) (a c : ℕ) :
    (∑ i ∈ Ico a c, (f (2*i) + f (2*i+1))) = ∑ n ∈ Ico (2*a) (2*c), f n := by
  refine Eq.trans ?_ (partition_cost f 2 a c)
  refine sum_congr rfl fun i _ => ?_
  rw [show 2*(i+1) = 2*i+1+1 by omega,sum_Ico_succ_top (by omega),Nat.Ico_succ_singleton,sum_singleton]

private lemma next_scale {ε : ℚ} {r A s t b a c : ℕ} (hb : 0 < b) (hb' : b ≤ 2^(2^r))
    (ha : 2*b*a = 2^t) (hc : 2*b*c = 2^(2*t))
    (hA : 2 ≤ A) (hl : 20 ≤ r) (hr : r ≤ 2*A)
    (ht : (10+s)*2^r ≤ t) (ht' : t ≤ A*2^r) (he : 0 < ε)
    (h₁ : 2*(29+6*r) ≤ ε*2^r) (h₂ : 3981312000*(A:ℚ)^7 ≤ ε^2*2^r) :
    (∑ i ∈ Ico a c, tileError (2*b) i) ≤
      (∑ i ∈ Ico (2*a) (2*c), tileError b i) + (120*A/2^s + 50*A*ε) := by
  have h₀ : 0 ∉ Ico a c := by
    intro h
    have := (mem_Ico.mp h).1
    rw [show a = 0 by omega,mul_zero] at ha
    exact (by positivity : 0 < (2:ℕ)^t).ne ha
  have hs : Supported (haar b (Ico a c)) (1*2^t) (1*2^(2*t)) := by
    rw [one_mul,one_mul,← ha,← hc]
    exact haar_supported hb
  have hk : 2^r < t := by
    have hh := Nat.mul_le_mul_right (2^r) (show 2 ≤ 10+s by omega)
    have : 0 < (2:ℕ)^r := by positivity
    omega
  have hx : 2^(2^r) < (2^t)^2 :=
    (Nat.pow_lt_pow_right (by decide : 1 < 2) hk).trans_le (Nat.le_self_pow (by decide) _)
  have hw := haar_balanced hb (Ico a c)
  have hw' : 2*(b:ℚ) ≤ 2*2^(2^r:ℕ) := by exact_mod_cast Nat.mul_le_mul_left 2 hb'
  have hj := prime_mask (haar_sparse hb _ h₀) (r:=r)
    ⟨⟨by positivity,fun n => (hw.bounded n).trans hw'⟩,fun n => (hw.prefix_bound n).trans hw'⟩
    (by decide) (Nat.one_le_two_pow) (by decide) (Nat.one_le_two_pow)
    hA hl hr ht ht' he h₁ (by norm_num; exact h₂) hs
  rw [prime_cells (by decide) hs hx (strip_endpoint ht'),one_mul,one_mul,← ha,← hc] at hj
  have hu := sum_le_sum (s:=Ico a c) (fun _ hi => parent_error hb _ hi)
  unfold tile at hu
  rw [sum_add_distrib,pair_sum,partition_cost] at hu
  exact hu.trans (add_le_add le_rfl ((le_abs_self _).trans (hj.trans_eq (by ring))))

/-- Multiscale control: each doubling costs just one application of
the mean-square mask estimate, with no power of the tile width. -/
theorem tile_bound {ε : ℚ} {r A s t u a c : ℕ} (hu : u ≤ 2^r)
    (ha : 2^u*a = 2^t) (hc : 2^u*c = 2^(2*t))
    (hA : 2 ≤ A) (hl : 20 ≤ r) (hr : r ≤ 2*A)
    (ht : (10+s)*2^r ≤ t) (ht' : t ≤ A*2^r) (he : 0 < ε)
    (h₁ : 2*(29+6*r) ≤ ε*2^r) (h₂ : 3981312000*(A:ℚ)^7 ≤ ε^2*2^r) :
    (∑ i ∈ Ico a c, tileError (2^u) i) ≤ u * (120*A/2^s + 50*A*ε) := by
  induction u generalizing a c with
  | zero =>
    simp [tileError,rowError,meanMass,blockMass,tile]
  | succ u ih =>
    rw [pow_succ' 2 u] at ha hc ⊢
    have hh := next_scale (by positivity) (Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le hu))
      ha hc hA hl hr ht ht' he h₁ h₂
    have hh' := ih (a:=2*a) (c:=2*c) (by omega) (by rw [← ha]; ring) (by rw [← hc]; ring)
    exact hh.trans ((add_le_add hh' le_rfl).trans_eq (by push_cast; ring))

end Legendre.Oscillation
