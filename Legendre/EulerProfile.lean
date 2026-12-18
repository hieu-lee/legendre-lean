import Legendre.EulerSieve
import Legendre.DivisorSieve
import Legendre.LinearProfile
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Euler-scale profiles

The new fee is at most 2047/2048 of the fine fee at every integer precision
s ≥ 2 (apart from the trivial lower fee below 640), so every statement phrased
with `fine_fee` follows from the Euler-scale sieve. The aggregate profile keeps
the absolute divisor remainder of `DivisorSieve` and needs only the budget
2^phi(κ, c, s) of a `Scale`. The elementary scale `floorScale` costs about
(k + 12/5)·s/320 plus (17/5)·(1923/320)·log((k−1)/(68/5)) bits. For a
single interval the floor errors of all divisors up to the level are
absorbed by the 1/2048 margin.

The uniform statements at the end charge the budget `sieveCost k s`, that is
(k+6)·s/320 + 16·log₂ k + 40 bits.
-/

open Finset
namespace Legendre.EulerSieve
open Legendre.Rough Legendre.LinearSieve

/-! ## The new fee is below the fine fee by a fixed fraction -/

/-- At one precision, in integers: the Euler fee is at most 2047/2048 of the fine
fee, and the fine fee is at least 10^-5, except for the lower fee below 640 where
both fees equal one. -/
private def domCell (s w x y : ℕ) : Bool :=
  decide (2048 * (x * fineBottom s) ≤ 2047 * (fineTop false s * (scaleS * w))) &&
  decide (fineBottom s ≤ 100000 * fineTop false s) &&
  ((decide (s < 640) && decide (fineBottom s ≤ fineTop true s)) ||
    (decide (640 ≤ s) &&
      decide (2048 * (min (scaleS * w) y * fineBottom s) ≤ 2047 * (fineTop true s * (scaleS * w))) &&
      decide (fineBottom s ≤ 100000 * fineTop true s)))

private def domWalk : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | f+1, s, w, x :: xr, y :: yr => domCell s w x y && domWalk f (s+1) (wstep s w) xr yr
  | _+1, _, _, _, _ => false

/-- From 2560 on the fine fee is 10^-5 (319/320)^(s−2560); compare in integers,
carrying a = 319^j and b = 320^j. -/
private def domTail : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | f+1, s, w, a, b, x :: xr, y :: yr =>
      decide (2048 * (x * 100000 * b) ≤ 2047 * (scaleS * w * a)) &&
      decide (2048 * (y * 100000 * b) ≤ 2047 * (scaleS * w * a)) &&
      domTail f (s+1) (wstep s w) (a*319) (b*320) xr yr
  | _+1, _, _, _, _, _, _ => false

set_option maxRecDepth 100000 in
private theorem domWalk_ok : domWalk 2558 2 (wnat 2) (plusKnots.drop 2)
    (minusKnots.drop 2) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem domTail_ok : domTail 321 2560 (wnat 2560) 1 1 (plusKnots.drop 2560)
    (minusKnots.drop 2560) = true := by decide +kernel

private theorem knot_eq (neg : Bool) (s : ℕ) :
    knot neg s = (if neg then minusKnots else plusKnots).getD s 0 := by rw [knot]

private theorem domWalk_spec : ∀ f s, domWalk f s (wnat s) (plusKnots.drop s) (minusKnots.drop s) = true →
    ∀ j < f, s + j ≤ topN →
      domCell (s+j) (wnat (s+j)) (knot false (s+j)) (knot true (s+j)) = true := by
  intro f
  induction f with
  | zero => intro s _ j hj; omega
  | succ f ih =>
    intro s h j hj hjs
    rw [drop_cons (show s < plusKnots.length by rw [plus_length]; omega),
      drop_cons (show s < minusKnots.length by rw [minus_length]; omega)] at h
    simp only [domWalk, Bool.and_eq_true] at h
    rcases j with _ | j
    · simpa only [Nat.add_zero, knot_eq, Bool.false_eq_true, ite_false, ite_true] using h.1
    · have hrec : domWalk f (s+1) (wnat (s+1)) (plusKnots.drop (s+1)) (minusKnots.drop (s+1)) = true := by
        rw [wnat_succ]; exact h.2
      have := ih (s+1) hrec j (by omega) (by omega)
      simpa [show s + (j+1) = s+1+j by omega] using this

private theorem domTail_spec : ∀ f s a b, domTail f s (wnat s) a b (plusKnots.drop s) (minusKnots.drop s) = true →
    ∀ j < f, s + j ≤ topN →
      2048 * (knot false (s+j) * 100000 * (b * 320^j)) ≤ 2047 * (scaleS * wnat (s+j) * (a * 319^j)) ∧
      2048 * (knot true (s+j) * 100000 * (b * 320^j)) ≤ 2047 * (scaleS * wnat (s+j) * (a * 319^j)) := by
  intro f
  induction f with
  | zero => intro s a b _ j hj; omega
  | succ f ih =>
    intro s a b h j hj hjs
    rw [drop_cons (show s < plusKnots.length by rw [plus_length]; omega),
      drop_cons (show s < minusKnots.length by rw [minus_length]; omega)] at h
    simp only [domTail, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases j with _ | j
    · simp only [Nat.add_zero, knot_eq, Bool.false_eq_true, ite_false, ite_true, pow_zero, mul_one]
      exact ⟨h.1.1, h.1.2⟩
    · have hrec : domTail f (s+1) (wnat (s+1)) (a*319) (b*320) (plusKnots.drop (s+1))
          (minusKnots.drop (s+1)) = true := by
        rw [wnat_succ]; exact h.2
      have := ih (s+1) (a*319) (b*320) hrec j (by omega) (by omega)
      have e1 : b * 320^(j+1) = b*320 * 320^j := by ring
      have e2 : a * 319^(j+1) = a*319 * 319^j := by ring
      rw [show s + (j+1) = s+1+j by omega, e1, e2]
      exact this

private theorem ratio_of_nat {x y a b : ℕ} (hy : 0 < y) (hb : 0 < b)
    (h : 2048 * (x * 100000 * b) ≤ 2047 * (y * a)) :
    (x:ℚ) / y ≤ 2047/2048 * (1/100000 * ((a:ℚ) / b)) := by
  have hq : 2048 * ((x:ℚ) * 100000 * b) ≤ 2047 * (y * a) := by exact_mod_cast h
  have hy' : (0:ℚ) < y := by exact_mod_cast hy
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hy', show 2047/2048 * (1/100000 * ((a:ℚ)/b)) * y =
    (2047 * (y * a)) / (2048 * 100000 * b) by ring, le_div_iff₀ (by positivity)]
  linarith

/-- An integer comparison x/(S·w) ≤ (2047/2048)·T/B. -/
private theorem margin_of_nat {x B T SW : ℕ} (hSW : 0 < SW) (hB : 0 < B)
    (h : 2048 * (x * B) ≤ 2047 * (T * SW)) :
    (x:ℚ) / SW ≤ 2047/2048 * ((T:ℚ) / B) := by
  have hq : 2048 * ((x:ℚ) * B) ≤ 2047 * (T * SW) := by exact_mod_cast h
  have hS : (0:ℚ) < SW := by exact_mod_cast hSW
  have hB' : (0:ℚ) < B := by exact_mod_cast hB
  rw [div_le_iff₀ hS, show 2047/2048 * ((T:ℚ)/B) * SW = (2047 * (T * SW)) / (2048 * B) by ring,
    le_div_iff₀ (by positivity)]
  linarith

private theorem fee_table (neg : Bool) {s : ℕ} (hs : 2 ≤ s) (ht : s ≤ topN)
    (hn : neg = false ∨ 640 ≤ s) : fee neg s ≤ 2047/2048 * fine_fee neg s := by
  have hpos : 0 < scaleS * wnat s := Nat.mul_pos scaleS_pos (wnat_pos (by omega))
  have hf (neg : Bool) : psi neg s / wQ s = (knot neg s : ℚ) / ((scaleS * wnat s : ℕ) : ℚ) := by
    rw [psi, wQ, lin_nat, lin_nat, pq_nat _ ht, wq_nat ht]; push_cast; field_simp
  have hlow (h : ¬ ((s:ℕ):ℚ) < 640) : fee true s = min 1 (psi true s / wQ s) := by
    simp only [fee, ite_eq_right h]
  by_cases hl : s < 2560
  · have hc := domWalk_spec 2558 2 domWalk_ok (s-2) (by omega) (by omega)
    rw [show 2 + (s-2) = s by omega] at hc
    simp only [domCell, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨h1, -⟩, h2⟩ := hc
    have hB : 0 < fineBottom s := by exact_mod_cast fineBottom_pos s
    rw [fine_fee_eq]
    cases neg
    · simp only [fee]; rw [hf false]; exact margin_of_nat hpos hB h1
    · have h640 : 640 ≤ s := hn.resolve_left (by simp)
      obtain ⟨hs6, -⟩ | ⟨⟨-, h⟩, -⟩ := h2
      · omega
      rw [hlow (by push Not; exact_mod_cast h640), hf true]
      have hm : min 1 ((knot true s : ℚ) / ((scaleS * wnat s : ℕ) : ℚ)) =
          ((min (scaleS * wnat s) (knot true s) : ℕ) : ℚ) / ((scaleS * wnat s : ℕ) : ℚ) := by
        have hp' : (0:ℚ) < ((scaleS * wnat s : ℕ) : ℚ) := by exact_mod_cast hpos
        rw [Nat.cast_min, ← min_div_div_right hp'.le, div_self hp'.ne']
      rw [hm]
      exact margin_of_nat hpos hB h
  · obtain ⟨j, rfl⟩ : ∃ j, s = 2560 + j := ⟨s - 2560, by omega⟩
    obtain ⟨h1, h2⟩ := domTail_spec 321 2560 1 1 domTail_ok j (by unfold topN at ht; omega) ht
    rw [one_mul, one_mul] at h1 h2
    have hle : psi neg (2560 + j : ℕ) / wQ (2560 + j : ℕ) ≤ 2047/2048 * (1/100000 * (319/320:ℚ)^j) := by
      rw [hf neg, div_pow]
      have hr : (knot neg (2560+j) : ℚ) / ((scaleS * wnat (2560+j) : ℕ) : ℚ) ≤
          2047/2048 * (1/100000 * (((319^j : ℕ) : ℚ) / ((320^j : ℕ) : ℚ))) := by
        cases neg
        · exact ratio_of_nat hpos (pow_pos (by norm_num) _) h1
        · exact ratio_of_nat hpos (pow_pos (by norm_num) _) h2
      push_cast at hr ⊢
      exact hr
    rw [fine_fee_tail (by omega), Nat.add_sub_cancel_left]
    cases neg
    · exact hle
    · rw [hlow (by push Not; push_cast; linarith [show (0:ℚ) ≤ j by positivity])]
      exact (min_le_right _ _).trans hle

/-- The Euler fee is at most 2047/2048 of the fine fee at every integer precision
s ≥ 2, except for the lower fee below 640, where both are one. -/
theorem fee_margin (neg : Bool) {s : ℕ} (hs : 2 ≤ s) (hn : neg = false ∨ 640 ≤ s) :
    fee neg s ≤ 2047/2048 * fine_fee neg s := by
  by_cases ht : s ≤ topN
  · exact fee_table neg hs ht hn
  -- beyond the table both fees fall by 319/320 per unit
  obtain ⟨j, rfl⟩ : ∃ j, s = topN + j := ⟨s - topN, by omega⟩
  have hT6 : 640 ≤ topN := by unfold topN; norm_num
  have h0 := fee_table neg (show 2 ≤ topN by unfold topN; norm_num) le_rfl (Or.inr hT6)
  have hT : 2560 ≤ topN := by unfold topN; norm_num
  have hfine : fine_fee neg (topN + j) = fine_fee neg topN * th^j := by
    rw [fine_fee_tail (by omega), fine_fee_tail hT, th, mul_assoc, ← pow_add,
      show topN + j - 2560 = (topN - 2560) + j by omega]
  have hratio : psi neg (topN + j : ℕ) / wQ (topN + j : ℕ) =
      psi neg topN / wQ topN * th^j := by
    rw [psi, wQ, psi, wQ, lin_nat, lin_nat, lin_nat, lin_nat, pq_tail _ (by omega),
      wq_tail (by omega), pq_tail _ le_rfl, wq_tail le_rfl, Nat.add_sub_cancel_left,
      Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one, mul_pow]
    have : (0:ℚ) < rr^j := pow_pos (by unfold rr capM; norm_num) _
    have hwt : (0:ℚ) < wnat topN := Nat.cast_pos.mpr (wnat_pos (by unfold topN; norm_num))
    generalize (wnat topN : ℚ) = W at hwt ⊢
    field_simp
  have hth : (0:ℚ) ≤ th^j := pow_nonneg (by unfold th; norm_num) _
  rw [hfine, ← mul_assoc]
  cases neg
  · simp only [fee] at h0 ⊢
    rw [hratio]; exact mul_le_mul_of_nonneg_right h0 hth
  · have hT6' : ¬ ((topN:ℕ):ℚ) < 640 := by push Not; exact_mod_cast hT6
    have hT6'' : ¬ (((topN + j : ℕ)):ℚ) < 640 := by
      push Not; push_cast; linarith [show (0:ℚ) ≤ j by positivity, (by exact_mod_cast hT6 : (640:ℚ) ≤ topN)]
    simp only [fee, ite_eq_right hT6', ite_eq_right hT6''] at h0 ⊢
    rw [hratio]
    have hr0 : 0 ≤ psi true topN / wQ topN :=
      div_nonneg (psi_nonneg true (Or.inr (by unfold topN; norm_num))) (wQ_pos (by unfold topN; norm_num)).le
    have hf1 : 2047/2048 * fine_fee true topN < 1 := by
      rw [fine_fee_tail hT]
      have : (319/320:ℚ)^(topN-2560) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    -- at topN the lower fee is the ratio itself, which is below 1
    have hlt : psi true topN / wQ topN ≤ 1 := by
      by_contra hc; push Not at hc
      rw [min_eq_left hc.le] at h0
      linarith
    rw [min_eq_right hlt] at h0
    calc min 1 (psi true topN / wQ topN * th^j) ≤ psi true topN / wQ topN * th^j := min_le_right _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h0 hth

/-- The Euler fee is at most the fine fee at every integer precision s ≥ 2. -/
theorem fee_le_fine (neg : Bool) {s : ℕ} (hs : 2 ≤ s) : fee neg s ≤ fine_fee neg s := by
  by_cases hn : neg = false ∨ 640 ≤ s
  · refine (fee_margin neg hs hn).trans ?_
    have := fine_fee_nonneg neg s
    linarith
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  have h1 : neg = true := by simpa using h1
  subst h1
  rw [fine_fee_small h2]
  simp only [fee, ite_eq_left (show ((s:ℕ):ℚ) < 640 by exact_mod_cast h2), le_refl]

/-- The fine fee is at least 10^-5 (319/320)^(s−2560), except for the lower fee
below 640, where it is one. -/
theorem fine_floor (neg : Bool) {s : ℕ} (hs : 2 ≤ s) (hn : neg = false ∨ 640 ≤ s) :
    1/100000 * (319/320:ℚ)^(s-2560) ≤ fine_fee neg s := by
  by_cases hl : s < 2560
  · have hc := domWalk_spec 2558 2 domWalk_ok (s-2) (by omega) (by unfold topN; omega)
    rw [show 2 + (s-2) = s by omega] at hc
    simp only [domCell, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨-, h1⟩, h2⟩ := hc
    have hB := fineBottom_pos s
    rw [show s - 2560 = 0 by omega, pow_zero, mul_one, fine_fee_eq, le_div_iff₀ hB]
    have key : fineBottom s ≤ 100000 * fineTop neg s := by
      cases neg
      · exact h1
      · obtain ⟨hs6, -⟩ | ⟨-, h⟩ := h2
        · have := hn.resolve_left (by simp); omega
        · exact h
    have : ((fineBottom s : ℕ) : ℚ) ≤ 100000 * (fineTop neg s : ℚ) := by exact_mod_cast key
    linarith
  · rw [fine_fee_tail (by omega)]

/-! ## The aggregate profile -/

/-- The aggregate Euler-scale profile at precision s ≥ 2, phrased with the fine fee.
The level of distribution only needs to reach 2^phi(sc.κ, sc.c, s). -/
theorem aggregate_profile_euler (q : ℕ) {k s : ℕ} (sc : Scale k) (hs : 2 ≤ s) :
    ∀ a x D : ℕ, (2:ℝ)^(phi sc.κ sc.c s) ≤ D →
    ∀ (P : Finset ℕ) (w : ℕ → ℚ), (∀ p ∈ P, 0 ≤ w p) →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 2^k) → (∀ p ∈ S, Nat.Coprime p q) →
    let M := X x P w * density S
    let E := ∑ d ∈ Icc 1 D with Nat.Coprime d q, |B a x P w d ∅ - X x P w/d|
    (1-fine_fee true s)*M - E ≤ B a x P w 1 S ∧ B a x P w 1 S ≤ (1+fine_fee false s)*M + E := by
  intro a x D hD P w hw S hS hq M E
  let F := bundle a x P w D hw
  have hleaf : Leaf F := by
    intro d hd hb
    have hb' : (d:ℚ) ≤ D := hb
    have h₁ : 1 ∈ labels D d ∅ := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le hd).mpr ?_⟩, ?_⟩
      · rw [one_mul]; exact_mod_cast hb'
      · simp
    have hc := single_le_sum (f := fun m => |charges a x P w (d*m)|)
      (fun _ _ => abs_nonneg _) h₁
    simp only [mul_one] at hc
    exact hc
  have hs0 : (0:ℚ) < s := by exact_mod_cast (show 0 < s by omega)
  have he := family_euler F hleaf sc (P := S) (fun p h => (hS p h).1) (fun p h => (hS p h).2) hs0
    (by simpa [F, bundle] using hD)
  have hc : F.loss 1 S ≤ E := by
    change expense D (charges a x P w) 1 S ≤ _
    simp only [expense, labels, Nat.div_one, one_mul, charges]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro m hm
    obtain ⟨hi, hs'⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hi, Nat.coprime_of_dvd fun p hp hd => ?_⟩
    have hm0 := Nat.ne_of_gt (mem_Icc.mp hi).1
    have hpS := hs' (List.mem_toFinset.mpr ((Nat.mem_primeFactorsList hm0).mpr ⟨hp, hd⟩))
    exact hp.coprime_iff_not_dvd.mp (hq p hpS)
  have hM : 0 ≤ M := mul_nonneg F.mass_nonneg (density_pos (fun p h => (hS p h).1)).le
  have h1 := mul_le_mul_of_nonneg_right (fee_le_fine true hs) hM
  have h2 := mul_le_mul_of_nonneg_right (fee_le_fine false hs) hM
  obtain ⟨lo, hi⟩ := he
  change (1 - fee true s) * M - F.loss 1 S ≤ B a x P w 1 S at lo
  change B a x P w 1 S ≤ (1 + fee false s) * M + F.loss 1 S at hi
  constructor <;> nlinarith

/-! ## Intervals -/

/-- Every mask of primes up to 2^k keeps at least 1/(4k) of its density. -/
theorem density_floor {k : ℕ} (hk : 16 ≤ k) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ 2^k) : 1/(4*(k:ℚ)) ≤ density S := by
  have hsub : S ⊆ through (2^k) := fun p hp =>
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hS p hp).1.pos, (hS p hp).2⟩, (hS p hp).1⟩
  have hT : primes (through (2^k)) := fun _ h => (mem_filter.mp h).2
  refine le_trans ?_ (density_subset hT hsub)
  have habove : above 1 = through (2^16) := by
    unfold above
    exact filter_true_of_mem fun p hp => (mem_filter.mp hp).2.one_lt
  have h2 := (small_good Nat.prime_two (by norm_num)).1 rfl
  rw [show (2:ℕ) - 1 = 1 from rfl, habove] at h2
  have hr := Level.ratio hk
  have hk' : (16:ℚ) ≤ k := by exact_mod_cast hk
  have hd := density_pos hT
  rw [div_le_iff₀ (by positivity)]
  push_cast at hr
  nlinarith

/-- A single interval at level D: the floor errors cost at most D. -/
theorem sift_profile_euler {k s : ℕ} (sc : Scale k) (hs : 2 ≤ s) {a b D : ℕ} {x : ℚ}
    (hx : 0 ≤ x) (ha : aligned a b x) (hD : (2:ℝ)^(phi sc.κ sc.c s) ≤ D)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≤ 2^k) :
    (1 - fee true s) * (x * density P) - D ≤ (sift P a b).card ∧
    ((sift P a b).card : ℚ) ≤ (1 + fee false s) * (x * density P) + D := by
  let R := fun m : ℕ => ((sift ∅ (a/m) (b/m)).card : ℚ) - x/m
  let F := window a b D x hx
  have hleaf : Leaf F := by
    intro d hd hb
    have hb' : (d:ℚ) ≤ D := hb
    have h₁ : 1 ∈ labels D d ∅ := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le hd).mpr ?_⟩, ?_⟩
      · rw [one_mul]; exact_mod_cast hb'
      · simp
    have hc := single_le_sum (f := fun m => |R (d*m)|) (fun _ _ => abs_nonneg _) h₁
    simpa only [mul_one, F, window, expense] using hc
  have hs0 : (0:ℚ) < s := by exact_mod_cast (show 0 < s by omega)
  have he := family_euler F hleaf sc (P := P) (fun p h => (hP p h).1) (fun p h => (hP p h).2) hs0
    (by simpa [F, window] using hD)
  have hc : F.loss 1 P ≤ D := by
    change expense D R 1 P ≤ _
    have hR : ∀ m ∈ labels D 1 P, |R (1*m)| ≤ 1 := by
      intro m hm
      have hm0 : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
      have h := error_crude (S := ∅) (by simp [primes]) (aligned_div ha hm0)
      simpa only [error, density, prod_empty, mul_one, card_empty, pow_zero, one_mul, R] using h
    have hcard : (labels D 1 P).card ≤ D := by
      refine (card_filter_le _ _).trans ?_
      simp
    calc expense D R 1 P ≤ ∑ _m ∈ labels D 1 P, (1:ℚ) := sum_le_sum hR
      _ = (labels D 1 P).card := by simp
      _ ≤ D := by exact_mod_cast hcard
  obtain ⟨lo, hi⟩ := he
  change (1 - fee true s) * (x * density P) - F.loss 1 P ≤ (sift P (a/1) (b/1)).card at lo
  change ((sift P (a/1) (b/1)).card : ℚ) ≤ (1 + fee false s) * (x * density P) + F.loss 1 P at hi
  simp only [Nat.div_one] at lo hi
  constructor <;> linarith

end Legendre.EulerSieve

/-! ## Uniform profiles -/

namespace Legendre.LinearSieve
open Legendre.Rough Legendre.EulerSieve

/-- The Euler budget is at most (k+3)·s/320 + 15·log₂ k bits. -/
private theorem phi_le {k s : ℕ} (hk : 40 ≤ k) :
    phi (17/5) ((k:ℚ) - 1) s ≤ (((k+3)*s/320 + 15*Nat.log 2 k : ℕ) : ℝ) := by
  set L := Nat.log 2 k
  have hL : 5 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hkL : k < 2^(L+1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hk' : (40:ℝ) ≤ k := by exact_mod_cast hk
  have hkL' : (k:ℝ) < 2^(L+1) := by exact_mod_cast hkL
  -- the logarithm
  have hy0 : (0:ℝ) < ((k:ℝ) - 1) / (4 * (17/5)) := div_pos (by linarith) (by norm_num)
  have hy : ((k:ℝ) - 1) / (4 * (17/5)) ≤ 2^(L-2) := by
    rw [div_le_iff₀ (by norm_num)]
    have : (2:ℝ)^(L+1) = 2^(L-2) * 8 := by
      rw [show L+1 = (L-2)+3 by omega, pow_add]; norm_num
    nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) (L-2)]
  have hlog : Real.log (((k:ℝ) - 1) / (4 * (17/5))) ≤ (L-2 : ℕ) * 0.6931471808 := by
    refine (Real.log_le_log hy0 hy).trans ?_
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) (Nat.cast_nonneg _)
  have hL2 : ((L-2 : ℕ) : ℝ) = (L:ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  -- the floor
  have hf : (((k+3)*s/320 : ℕ) : ℝ) + 1 ≥ ((k:ℝ)+3) * s / 320 := by
    have := Nat.lt_div_mul_add (a := (k+3)*s) (show 0 < 320 by norm_num)
    have : (((k+3)*s : ℕ):ℝ) < (((k+3)*s/320 : ℕ):ℝ) * 320 + 320 := by exact_mod_cast this
    push_cast at this; linarith
  unfold phi
  simp only [capM]
  push_cast
  rw [hL2] at hlog
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hL' : (5:ℝ) ≤ L := by exact_mod_cast hL
  nlinarith [hlog, hf]

private theorem euler_budget {k s D : ℕ} (hk : 40 ≤ k) (hD : 2^(sieveCost k s) ≤ D) :
    (2:ℝ)^(phi (17/5) ((k:ℚ) - 1) s) ≤ D := by
  have hle : (k+3)*s/320 + 15*Nat.log 2 k ≤ sieveCost k s := by
    unfold sieveCost
    have := Nat.div_le_div_right (c := 320) (Nat.mul_le_mul_right s (show k+3 ≤ k+6 by omega))
    omega
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (phi_le hk)).trans ?_
  rw [Real.rpow_natCast]
  exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hle).trans hD

/-- The aggregate profile with an auxiliary modulus q, at level 2^(sieveCost k s). -/
theorem aggregate_profile_coprime (q : ℕ) :
    ∀ k s a x D : ℕ, 40 ≤ k → 2 ≤ s →
    2^(sieveCost k s) ≤ D → ∀ (P : Finset ℕ) (w : ℕ → ℚ), (∀ p ∈ P, 0 ≤ w p) →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 2^k) → (∀ p ∈ S, Nat.Coprime p q) →
    let M := X x P w * density S
    let E := ∑ d ∈ Icc 1 D with Nat.Coprime d q, |B a x P w d ∅ - X x P w/d|
    (1-fine_fee true s)*M - E ≤ B a x P w 1 S ∧ B a x P w 1 S ≤ (1+fine_fee false s)*M + E := by
  intro k s a x D hk hs hD
  exact aggregate_profile_euler q (floorScale (by omega)) hs a x D (euler_budget hk hD)

/-- Without a restriction on the prime mask, take the auxiliary modulus one. -/
theorem aggregate_profile :
    ∀ k s a x D : ℕ, 40 ≤ k → 2 ≤ s →
    2^(sieveCost k s) ≤ D → ∀ (P : Finset ℕ) (w : ℕ → ℚ), (∀ p ∈ P, 0 ≤ w p) →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 2^k) →
    let M := X x P w * density S
    let E := ∑ d ∈ Icc 1 D, |B a x P w d ∅ - X x P w/d|
    (1-fine_fee true s)*M - E ≤ B a x P w 1 S ∧ B a x P w 1 S ≤ (1+fine_fee false s)*M + E := by
  intro k s a x D hk hs hD P w hw S hS
  simpa using
    aggregate_profile_coprime 1 k s a x D hk hs hD P w hw S hS
      (fun p _ => Nat.coprime_one_right p)

set_option exponentiation.threshold 400 in
/-- (319/320)^s loses at most 3 bits per 320 steps, plus 2. -/
private theorem theta_pow (s : ℕ) : 1 ≤ (319/320:ℚ)^s * 2^(3*(s/320)+2) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 320 ∧ s = 320*q + r :=
    ⟨s/320, s%320, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod s 320).symm⟩
  have hq : (320*q + r)/320 = q := by omega
  rw [hq, pow_add, pow_mul, pow_add, pow_mul]
  have h1 : (1:ℚ)/4 ≤ (319/320)^320 := by
    have hn : 320^320 ≤ 4 * 319^320 := by decide +kernel
    have hq : ((320^320 : ℕ) : ℚ) ≤ ((4 * 319^320 : ℕ) : ℚ) := by exact_mod_cast hn
    push_cast at hq
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h2 : (1:ℚ)/4 ≤ (319/320)^r :=
    h1.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr.le)
  have h3 : ((1:ℚ)/4)^q ≤ ((319/320)^320)^q := pow_le_pow_left₀ (by norm_num) h1 q
  have h4 : (1:ℚ) ≤ ((1:ℚ)/4)^q * (2^3)^q := by
    rw [← mul_pow]; exact one_le_pow₀ (by norm_num)
  calc (1:ℚ) ≤ ((1:ℚ)/4)^q * (2^3)^q * ((1/4) * 2^2) := by
        rw [show ((1:ℚ)/4) * 2^2 = 1 by norm_num, mul_one]; exact h4
    _ ≤ ((319/320)^320)^q * (2^3)^q * ((319/320)^r * 2^2) := by gcongr
    _ = _ := by ring

/-- Two-sided bounds for every prime mask, homogeneous under division.
The ratio of logarithmic width to logarithmic prime cutoff is s/320. -/
theorem fine_profile : ∀ k : ℕ, 40 ≤ k →
    ∀ (s a b : ℕ) (x : ℚ), 2 ≤ s → aligned a b x →
    2 ^ sieveCost k s ≤ x → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ k) →
    (1-fine_fee true s)*(x*density P) ≤ (sift P a b).card ∧
    ((sift P a b).card : ℚ) ≤ (1+fine_fee false s)*(x*density P) := by
  intro k hk s a b x hs ha hx P hP
  set L := Nat.log 2 k
  set D : ℕ := 2^((k+3)*s/320 + 15*L)
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hD : (2:ℝ)^(phi (17/5) ((k:ℚ) - 1) s) ≤ D := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (phi_le hk)).trans ?_
    rw [Real.rpow_natCast]; simp [D, L]
  obtain ⟨lo, hi⟩ := sift_profile_euler (floorScale (by omega)) hs hx0 ha hD hP
  -- the floor errors fit in 1/2048 of the smallest fine fee
  have hdens := density_floor (by omega : 16 ≤ k) hP
  have hk0 : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkL : (k:ℚ) ≤ 2^(L+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) k).le
  have hexp : (k+3)*s/320 + 15*L + (L+1) + (3*(s/320)+2) + 30 ≤ sieveCost k s := by
    unfold sieveCost
    have h1 := Nat.div_add_div_le_add_div (x := (k+3)*s) (y := 3*s) (z := 320)
    have h2 : 3*(s/320) ≤ 3*s/320 := by omega
    rw [show (k+3)*s + 3*s = (k+6)*s by ring] at h1
    omega
  have hθ := theta_pow s
  have hbig : (D:ℚ) * 2^30 * k ≤ (319/320:ℚ)^s * x := by
    have hp : (2:ℚ)^((k+3)*s/320 + 15*L) * 2^(L+1) * 2^(3*(s/320)+2) * 2^30 ≤ x := by
      rw [← pow_add, ← pow_add, ← pow_add]
      exact le_trans (pow_le_pow_right₀ (by norm_num) hexp) hx
    have hD' : (D:ℚ) = 2^((k+3)*s/320 + 15*L) := by simp [D]
    rw [hD']
    have hpos : (0:ℚ) ≤ 2^((k+3)*s/320 + 15*L) * 2^30 := by positivity
    have hθ0 : (0:ℚ) ≤ (319/320)^s := by positivity
    calc (2:ℚ)^((k+3)*s/320 + 15*L) * 2^30 * k
        ≤ 2^((k+3)*s/320 + 15*L) * 2^30 * 2^(L+1) * ((319/320)^s * 2^(3*(s/320)+2)) := by
          rw [mul_assoc _ (2^(L+1):ℚ)]
          exact mul_le_mul_of_nonneg_left (by nlinarith) hpos
      _ = (319/320)^s * (2^((k+3)*s/320 + 15*L) * 2^(L+1) * 2^(3*(s/320)+2) * 2^30) := by ring
      _ ≤ (319/320)^s * x := mul_le_mul_of_nonneg_left hp hθ0
  have absorb (neg : Bool) (hn : neg = false ∨ 640 ≤ s) :
      (D:ℚ) ≤ (fine_fee neg s - EulerSieve.fee neg s) * (x * density P) := by
    have hm := fee_margin neg hs hn
    have hf := fine_floor neg hs hn
    have hθs : (319/320:ℚ)^s ≤ (319/320)^(s-2560) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le s 2560)
    have hgap : (319/320:ℚ)^s / 2^28 ≤ fine_fee neg s - EulerSieve.fee neg s := by
      have : (319/320:ℚ)^s / 2^28 ≤ 1/2048 * (1/100000 * (319/320:ℚ)^(s-2560)) := by
        have h0 : (0:ℚ) ≤ (319/320)^s := by positivity
        nlinarith
      linarith
    have hxd : x / (4*k) ≤ x * density P := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hdens hx0
    have hg0 : (0:ℚ) ≤ (319/320:ℚ)^s / 2^28 := by positivity
    have hxd0 : (0:ℚ) ≤ x / (4*k) := by positivity
    calc (D:ℚ) = (D * 2^30 * k) / (2^28 * (4*k)) := by field_simp; ring
      _ ≤ ((319/320:ℚ)^s * x) / (2^28 * (4*k)) :=
          div_le_div_of_nonneg_right hbig (by positivity)
      _ = ((319/320:ℚ)^s / 2^28) * (x / (4*k)) := by field_simp
      _ ≤ (fine_fee neg s - EulerSieve.fee neg s) * (x * density P) :=
          mul_le_mul hgap hxd hxd0 (le_trans hg0 hgap)
  have hM : 0 ≤ x * density P := mul_nonneg hx0 (density_pos (fun p h => (hP p h).1)).le
  constructor
  · by_cases h6 : 640 ≤ s
    · have := absorb true (Or.inr h6); nlinarith
    · rw [fine_fee_small (by omega), sub_self, zero_mul]; exact Nat.cast_nonneg _
  · have := absorb false (Or.inl rfl); nlinarith

end Legendre.LinearSieve
