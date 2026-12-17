import Legendre.KusminLandau

/-!
# A second derivative bound for reciprocal phases

Partition the forward differences of L U / u by their integral part.
The middle of each cell is controlled by the discrete Kusmin–Landau
estimate. Both edges together contain few integers because adjacent
differences are separated. The scale of the discarded edges balances
the two bounds; no smoothness or analytic hypotheses are required.
-/

open Finset Real
namespace Legendre.Reciprocal

private noncomputable def drop (L : ℝ) (U u : ℕ) :=
  L * U / u - L * U / ((u+1 : ℕ) : ℝ)

private theorem drop_eq (L : ℝ) (U : ℕ) {u : ℕ} (hu : 0 < u) :
    drop L U u = L * U / (u * ((u:ℝ)+1)) := by
  have hp : (0:ℝ) < u := by exact_mod_cast hu
  rw [drop,Nat.cast_succ]
  field_simp
  ring

private theorem drop_range {L : ℝ} (hL : 0 < L) {U u : ℕ} (hU : 0 < U)
    (hu : U ≤ u) : 0 ≤ drop L U u ∧ drop L U u ≤ L / U := by
  rw [drop_eq _ _ (hU.trans_le hu)]
  have hp : (0:ℝ) < U := by exact_mod_cast hU
  have hl : (U:ℝ) ≤ u := by exact_mod_cast hu
  have hpos := hp.trans_le hl
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) hp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hl (by linarith) hp.le hpos.le) hL.le

private theorem separation {L : ℝ} (hL : 0 < L) {U u v : ℕ} (hU : 0 < U)
    (hu : U ≤ u) (huv : u ≤ v) (hv : v ≤ 2*U) :
    ((v:ℝ) - u) * L ≤ 18 * (U:ℝ)^2 * (drop L U u - drop L U v) := by
  rw [drop_eq _ _ (hU.trans_le hu),drop_eq _ _ (hU.trans_le (hu.trans huv))]
  have hp : (1:ℝ) ≤ U := by exact_mod_cast hU
  have hU' : (0:ℝ) < U := by exact_mod_cast hU
  have hl : (U:ℝ) ≤ u := by exact_mod_cast hu
  have hm : (u:ℝ) ≤ v := by exact_mod_cast huv
  have hh : (v:ℝ) ≤ 2*U := by exact_mod_cast hv
  have hup := hU'.trans_le hl
  have hvp := hup.trans_le hm
  have h₁ : (u:ℝ)*(u+1) ≤ 6*(U:ℝ)^2 := by
    nlinarith only [mul_le_mul (hm.trans hh) (by linarith : (u:ℝ)+1 ≤ 3*U)
      (by positivity) (by positivity)]
  have h₂ : (v:ℝ)*(v+1) ≤ 6*(U:ℝ)^2 := by
    nlinarith only [mul_le_mul hh (by linarith : (v:ℝ)+1 ≤ 3*U)
      (by positivity) (by positivity)]
  have hden := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have he : 2*(U:ℝ)*(v-u:ℝ) ≤ v*((v:ℝ)+1)-u*((u:ℝ)+1) := by
    nlinarith only [mul_le_mul_of_nonneg_right
      (by linarith : 2*(U:ℝ) ≤ u+v+1) (sub_nonneg.mpr hm)]
  rw [div_sub_div _ _ (by positivity) (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hden (mul_nonneg (sub_nonneg.mpr hm) hL.le),
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 18*L*(U:ℝ)^3)]

private theorem decreasing {L : ℝ} (hL : 0 < L) {U u v : ℕ} (hU : 0 < U)
    (hu : U ≤ u) (huv : u ≤ v) (hv : v ≤ 2*U) :
    drop L U v ≤ drop L U u := by
  have hh : (u:ℝ) ≤ v := by exact_mod_cast huv
  have h := (mul_nonneg (sub_nonneg.mpr hh) hL.le).trans (separation hL hU hu huv hv)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

private theorem trivial_sum (S : Finset ℕ) (f : ℕ → ℝ) :
    ‖∑ u ∈ S, e (f u)‖ ≤ S.card := by
  simpa only [norm_e, sum_const, nsmul_eq_mul, mul_one] using
    norm_sum_le S (fun u => e (f u))

private theorem edge (θ : ℝ) {L δ : ℝ} (hL : 0 < L) (hd : 0 < δ) {U : ℕ} (hU : 0 < U)
    {S : Finset ℕ} (hl : ∀ u ∈ S, U ≤ u ∧ u ≤ 2*U)
    (hgap : ∀ u ∈ S, ∀ v ∈ S, drop L U u - drop L U v ≤ δ) :
    ‖∑ u ∈ S, e (L * U / u - θ*u)‖ ≤ 18*U^2*δ/L + 1 := by
  refine (trivial_sum _ (fun u => L * U / u - θ*u)).trans ?_
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]
    positivity
  let i := S.min' h
  let j := S.max' h
  have hi : i ∈ S := S.min'_mem h
  have hj : j ∈ S := S.max'_mem h
  have hij := S.min'_le_max' h
  have hsize : S.card ≤ j+1-i := by
    rw [← Nat.card_Icc]
    exact card_le_card (fun u hu => mem_Icc.mpr ⟨S.min'_le u hu,S.le_max' u hu⟩)
  have he := (separation hL hU (hl _ hi).1 hij (hl _ hj).2).trans
    (mul_le_mul_of_nonneg_left (hgap i hi j hj) (by positivity))
  have hs : (S.card:ℝ) ≤ j+1-(i:ℝ) := by
    have hc := Nat.cast_le (α := ℝ) |>.mpr hsize
    rwa [Nat.cast_sub (show i ≤ j+1 from Nat.le_succ_of_le hij),Nat.cast_succ] at hc
  linarith only [hs,(le_div_iff₀ hL).mpr he]

private theorem middle (θ : ℝ) {L δ : ℝ} (hL : 0 < L) (hd : 0 < δ) {U a b k : ℕ}
    (hU : 0 < U) (ha : U ≤ a) (hb : b ≤ 2*U) {S : Finset ℕ}
    (hmem : ∀ u, u ∈ S ↔ u ∈ Ioc a b ∧
      δ ≤ drop L U u + θ - k ∧ drop L U u + θ - k ≤ 1 - δ) :
    ‖∑ u ∈ S, e (L * U / u - θ*u)‖ ≤ 2/δ := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty,norm_zero]
    positivity
  let i := S.min' h
  let j := S.max' h
  have hi := (hmem i).mp (S.min'_mem h)
  have hj := (hmem j).mp (S.max'_mem h)
  have hl := (mem_Ioc.mp hi.1).1
  have hu := (mem_Ioc.mp hj.1).2
  have hc : ∀ u ∈ Icc i j, δ ≤ drop L U u + θ - k ∧ drop L U u + θ - k ≤ 1 - δ := by
    intro u h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    exact ⟨hj.2.1.trans (sub_le_sub_right (add_le_add_left (decreasing hL hU (by omega) h₂ (by omega)) θ) _),
      (sub_le_sub_right (add_le_add_left (decreasing hL hU (by omega) h₁ (by omega)) θ) _).trans hi.2.2⟩
  have he : S = Icc i j := by
    ext u
    constructor
    · exact fun h => mem_Icc.mpr ⟨S.min'_le u h,S.le_max' u h⟩
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
      exact (hmem u).mpr ⟨mem_Ioc.mpr ⟨hl.trans_le h₁,h₂.trans hu⟩,hc u h⟩
  rw [he]
  have hdrop (u : ℕ) : L * U / u - θ*u - (L * U / ((u+1:ℕ):ℝ) - θ*((u+1:ℕ):ℝ)) =
      drop L U u + θ := by rw [drop,Nat.cast_succ]; ring
  refine kusmin_landau (k:=k) (fun u => L * U / u - θ*u) (S.min'_le_max' h) hd ?_ ?_
  · intro u hu
    rw [hdrop]
    exact hc u hu
  intro u h
  change u ∈ Ico i j at h
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
  rw [hdrop (u+1),hdrop u]
  exact add_le_add_left (decreasing hL hU (u := u) (v := u+1) (by omega) (by omega) (by omega)) θ

private theorem cell {θ : ℝ} (hθ : 0 ≤ θ) {L δ : ℝ} (hL : 0 < L) (hd : 0 < δ) {U a b : ℕ}
    (hU : 0 < U) (ha : U ≤ a) (hb : b ≤ 2*U) (k : ℕ) :
    ‖∑ u ∈ Ioc a b with ⌊drop L U u + θ⌋₊ = k, e (L * U / u - θ*u)‖ ≤
      (18*U^2*δ/L + 1) + ((18*U^2*δ/L + 1) + 2/δ) := by
  let T := (Ioc a b).filter (fun u => ⌊drop L U u + θ⌋₊ = k)
  let lo := fun u => drop L U u + θ - k < δ
  let hi := fun u => 1-δ < drop L U u + θ - k
  let V := T.filter (fun u => ¬lo u)
  have hT (u : ℕ) (hu : u ∈ T) :
      (U ≤ u ∧ u ≤ 2*U) ∧ k ≤ drop L U u + θ ∧ drop L U u + θ < k + 1 := by
    obtain ⟨hl,he⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hl
    have hu := ha.trans h₁.le
    exact ⟨⟨hu,h₂.trans hb⟩,(Nat.floor_eq_iff (add_nonneg (drop_range hL hU hu).1 hθ)).mp he⟩
  have hlow : ‖∑ u ∈ T with lo u, e (L * U / u - θ*u)‖ ≤ 18*U^2*δ/L + 1 := by
    refine edge θ hL hd hU (fun u h => (hT u (mem_filter.mp h).1).1) ?_
    intro u hu v hv
    have h₁ : drop L U u + θ - k < δ := (mem_filter.mp hu).2
    have h₂ := (hT v (mem_filter.mp hv).1).2.1
    linarith
  have hhigh : ‖∑ u ∈ V with hi u, e (L * U / u - θ*u)‖ ≤ 18*U^2*δ/L + 1 := by
    refine edge θ hL hd hU (fun u h => (hT u (mem_filter.mp (mem_filter.mp h).1).1).1) ?_
    intro u hu v hv
    have h₁ := (hT u (mem_filter.mp (mem_filter.mp hu).1).1).2.2
    have h₂ : 1-δ < drop L U v + θ - k := (mem_filter.mp hv).2
    linarith
  have hmid : ‖∑ u ∈ V with ¬hi u, e (L * U / u - θ*u)‖ ≤ 2/δ := by
    refine middle θ (k := k) hL hd hU ha hb ?_
    intro u
    simp only [V,T,lo,hi,mem_filter,not_lt]
    constructor
    · exact fun h => ⟨h.1.1.1,h.1.2,h.2⟩
    · rintro ⟨hu,h₁,h₂⟩
      have h := add_nonneg (drop_range hL hU (ha.trans (mem_Ioc.mp hu).1.le)).1 hθ
      exact ⟨⟨⟨hu,(Nat.floor_eq_iff h).mpr ⟨by linarith, by linarith⟩⟩,h₁⟩,h₂⟩
  rw [← sum_filter_add_sum_filter_not T lo,← sum_filter_add_sum_filter_not V hi]
  exact (norm_add_le _ _).trans (add_le_add hlow
    ((norm_add_le _ _).trans (add_le_add hhigh hmid)))

/-- A linear tilt shifts every forward drop by the same amount, so the
separation bound and the price per unit cell are unchanged. -/
theorem second_linear {θ : ℝ} (hθ : 0 ≤ θ) {U a b : ℕ} (hU : 0 < U) (ha : U ≤ a) (hb : b ≤ 2*U)
    {L : ℝ} (hL : 0 < L) :
    ‖∑ u ∈ Ioc a b, e (L * U / u - θ*u)‖ ≤ 32 * (Real.sqrt L + (1+θ)*U / Real.sqrt L) := by
  let X := Real.sqrt L
  have hp : (0:ℝ) < U := by exact_mod_cast hU
  have hX : 0 < X := Real.sqrt_pos.mpr hL
  have hsq : X^2 = L := Real.sq_sqrt hL.le
  by_cases hs : (U:ℝ) ≤ X
  · have hc : (Ioc a b).card ≤ U := by rw [Nat.card_Ioc]; omega
    refine (trivial_sum _ (fun u => L * U / u - θ*u)).trans ((Nat.cast_le.mpr hc).trans ?_)
    change (U:ℝ) ≤ 32 * (X + (1+θ)*U/X)
    linarith only [hs,hX,show 0 ≤ (1+θ)*U/X by positivity]
  let δ := X/(2*U)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : 18*U^2*δ/L = 9*(U:ℝ)/X := by
    unfold δ
    rw [← hsq]
    field_simp
    ring
  have hrec : 2/δ = 4*(U:ℝ)/X := by
    unfold δ
    field_simp
    ring
  have h₁ : 1 ≤ (U:ℝ)/X := (le_div_iff₀ hX).mpr (by linarith)
  let W := range (⌊L/U+θ⌋₊+1)
  have hmap : ∀ u ∈ Ioc a b, ⌊drop L U u + θ⌋₊ ∈ W := by
    intro u hu
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (add_le_add_left (drop_range hL hU (ha.trans (mem_Ioc.mp hu).1.le)).2 θ)))
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (norm_sum_le _ _).trans ?_
  have hcost (k : ℕ) :
      ‖∑ u ∈ Ioc a b with ⌊drop L U u + θ⌋₊ = k, e (L * U / u - θ*u)‖ ≤ 32 * (U/X) := by
    refine (cell hθ hL hd hU ha hb k).trans ?_
    rw [hδ,hrec,mul_div_assoc,mul_div_assoc]
    linarith only [h₁]
  refine (sum_le_sum (fun k _ => hcost k)).trans ?_
  rw [sum_const,nsmul_eq_mul,show W.card = ⌊L/U+θ⌋₊+1 from card_range _,Nat.cast_succ]
  refine (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.floor_le (add_nonneg (div_nonneg hL.le hp.le) hθ)) 1) (by positivity)).trans ?_
  change (L/U+θ+1)*(32*(U/X)) ≤ 32*(X+(1+θ)*U/X)
  rw [← hsq]
  apply le_of_eq
  field_simp
  ring

/-- Reciprocal-phase second derivative estimate, uniform on subintervals
of a dyadic block. L is the size of the phase. -/
theorem second_derivative {U a b : ℕ} (hU : 0 < U) (ha : U ≤ a) (hb : b ≤ 2*U)
    {L : ℝ} (hL : 0 < L) :
    ‖∑ u ∈ Ioc a b, e (L * U / u)‖ ≤ 32 * (Real.sqrt L + U / Real.sqrt L) := by
  simpa only [zero_mul,sub_zero,add_zero,one_mul] using
    second_linear (θ:=0) le_rfl hU ha hb hL

/-- A nonzero rational tilt separates the small-drop phase from both
edges of its cell, without any cost depending on the interval length. -/
theorem rational_low {U a b j q : ℕ} (hU : 0 < U) (ha : U ≤ a) (hb : b ≤ 2*U)
    (hj : 0 < j) (hjq : j < q) {L : ℝ} (hL : 0 < L) (hsmall : 2*q*L ≤ U) :
    ‖∑ u ∈ Ioc a b, e (L * U / u - (j:ℝ)/q*u)‖ ≤ 4*q := by
  have hq := hj.trans hjq
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have h₀ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h₁ : (j:ℝ)+1 ≤ q := by exact_mod_cast hjq
  have h₂ : L/U ≤ 1/(2*q:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine (middle ((j:ℝ)/q) (k:=0) hL (δ:=1/(2*q)) (by positivity) hU ha hb ?_).trans_eq ?_
  · intro u
    simp only [Nat.cast_zero,sub_zero]
    refine ⟨fun hu => ⟨hu, ?_⟩,fun h => h.1⟩
    obtain ⟨hl,hh⟩ := drop_range hL hU (ha.trans (mem_Ioc.mp hu).1.le)
    constructor
    · refine le_trans ?_ (le_add_of_nonneg_left hl)
      field_simp
      linarith
    · refine le_trans (add_le_add_left (hh.trans h₂) _) ?_
      field_simp
      linarith
  · field_simp
    norm_num

private theorem low_cell {U a b : ℕ} (hU : 0 < U)
    (ha : U ≤ a) (hb : b ≤ 2*U) {L : ℝ} (hL : 0 < L) (h : 2*L ≤ U) :
    ‖∑ u ∈ Ioc a b, e (L * U / u)‖ ≤ 2/(L/(6*U)) := by
  have hp : (0:ℝ) < U := by exact_mod_cast hU
  suffices hh : ‖∑ u ∈ Ioc a b, e (L * U / u - (0:ℝ)*u)‖ ≤ 2/(L/(6*U)) by
    simpa only [zero_mul,sub_zero] using hh
  refine middle 0 (k:=0) hL (by positivity) hU ha hb ?_
  intro u
  simp only [Nat.cast_zero,sub_zero,add_zero]
  refine ⟨fun hu => ⟨hu, ?_, ?_⟩,fun h => h.1⟩
  · obtain ⟨hl,hh⟩ := mem_Ioc.mp hu
    have h₁ : (u:ℝ) ≤ 2*U := by exact_mod_cast hh.trans hb
    have h₂ : (1:ℝ) ≤ U := by exact_mod_cast hU
    have h₃ := (hU.trans_le ha).trans hl
    rw [drop_eq _ _ h₃]
    field_simp
    nlinarith only [mul_le_mul h₁ (by linarith : (u:ℝ)+1 ≤ 3*U)
      (by positivity) (by positivity)]
  · refine (drop_range hL hU (ha.trans (mem_Ioc.mp hu).1.le)).2.trans ?_
    field_simp
    linarith

/-- Reciprocal wave in a frequency band. Small drops use the zero
Kusmin–Landau cell directly; on larger drops the second derivative suffices. -/
theorem band_phase {U F a b : ℕ} (hU : 0 < U) (hF : 0 < F)
    (ha : U ≤ a) (hb : b ≤ 2*U) {L : ℝ} (hlo : (F:ℝ)^2 ≤ 4*L)
    (hhi : 4*L*(F:ℝ)^4 ≤ (U:ℝ)^2) :
    ‖∑ u ∈ Ioc a b, e (L * U / u)‖ ≤ 48*U/(F:ℝ)^2 := by
  have hp : (0:ℝ) < U := by exact_mod_cast hU
  have hL : 0 < L := by linarith only [hlo,show (0:ℝ) < (F:ℝ)^2 by positivity]
  rcases le_total (2*L) (U:ℝ) with h|h
  · refine (low_cell hU ha hb hL h).trans ?_
    field_simp
    linarith
  · have hX : 0 < √L := Real.sqrt_pos.mpr hL
    have h₁ : (U:ℝ) / √L ≤ 2*√L := by
      rw [div_le_iff₀ hX]
      nlinarith only [Real.sq_sqrt hL.le,h]
    have h₂ : 2*√L*(F:ℝ)^2 ≤ U := by
      apply le_of_sq_le_sq _ hp.le
      rw [mul_pow,mul_pow, Real.sq_sqrt hL.le]
      linarith only [hhi]
    refine (second_derivative hU ha hb hL).trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (F:ℝ)^2 by positivity)]

/-- A uniform estimate in a whole frequency band. At low frequencies,
the phase increments stay strictly inside the first cell, so that the
first derivative pays less than the second-derivative tail would. -/
theorem frequency_band {U a b : ℕ} (hU : 0 < U) (ha : U ≤ a) (hb : b ≤ 2*U)
    {L W : ℝ} (hW : 0 < W) (hwide : 32 * (U:ℝ) ≤ W^2)
    (hsmall : (U:ℝ) ≤ W*L) (hbig : L ≤ W^2) :
    ‖∑ u ∈ Ioc a b, e (L * U / u)‖ ≤ 33*W := by
  have hp : (0:ℝ) < U := by exact_mod_cast hU
  have hL : 0 < L := pos_of_mul_pos_right (hp.trans_le hsmall) hW.le
  by_cases hs : 2*L ≤ U
  · refine (low_cell hU ha hb hL hs).trans ?_
    field_simp
    linarith only [hsmall,hp]
  let X := Real.sqrt L
  have hX : 0 < X := Real.sqrt_pos.mpr hL
  have hx : X^2 = L := Real.sq_sqrt hL.le
  have h₁ : X ≤ W := (Real.sqrt_le_iff).mpr ⟨hW.le,hbig⟩
  have h₂ : (U:ℝ) ≤ W*X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hx]
    linarith only [mul_le_mul hwide (le_of_not_ge hs) hp.le (sq_nonneg _),
      sq_nonneg (U:ℝ),mul_nonneg (sq_nonneg W) hL.le]
  have h₃ : X + U/X ≤ W + U/W := by
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have h₄ : 32*((U:ℝ)/W) ≤ W := by
    rw [← mul_div_assoc,div_le_iff₀ hW,←pow_two]
    exact hwide
  exact (second_derivative hU ha hb hL).trans (show 32*(X+U/X) ≤ 33*W by
    linarith only [h₃,h₄])

end Legendre.Reciprocal
