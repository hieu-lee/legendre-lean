import Legendre.EulerSieve
import Legendre.DivisorSieve

/-!
# Euler-scale profiles

The new fee is at most the fine fee at every integer precision s ≥ 2, so every
statement phrased with `fine_fee` follows from the Euler-scale sieve. The
aggregate profile keeps the absolute divisor remainder of `DivisorSieve`
and needs only the budget 2^phi(k−1, s), about (k + 12/5)·s/320 plus
(17/5)·(1923/320)·log((k−1)/(68/5)) bits.
-/

open Finset
namespace Legendre.EulerSieve
open Legendre.Rough Legendre.LinearSieve

/-! ## The new fee is at most the fine fee -/

private def domWalk : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | f+1, s, w, x :: xr, y :: yr =>
      decide (x * fineBottom s ≤ fineTop false s * (scaleS * w)) &&
      ((decide (s < 640) && decide (fineBottom s ≤ fineTop true s)) ||
        (decide (640 ≤ s) && decide (min (scaleS * w) y * fineBottom s ≤ fineTop true s * (scaleS * w)))) &&
      domWalk f (s+1) (wstep s w) xr yr
  | _+1, _, _, _, _ => false

/-- From 2560 on the fine fee is 10^-5 (319/320)^(s−2560); compare in integers,
carrying a = 319^j and b = 320^j. -/
private def domTail : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | f+1, s, w, a, b, x :: xr, y :: yr =>
      decide (x * 100000 * b ≤ scaleS * w * a) && decide (y * 100000 * b ≤ scaleS * w * a) &&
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
      knot false (s+j) * fineBottom (s+j) ≤ fineTop false (s+j) * (scaleS * wnat (s+j)) ∧
      ((s + j < 640 ∧ fineBottom (s+j) ≤ fineTop true (s+j)) ∨
        (640 ≤ s + j ∧ min (scaleS * wnat (s+j)) (knot true (s+j)) * fineBottom (s+j) ≤
          fineTop true (s+j) * (scaleS * wnat (s+j)))) := by
  intro f
  induction f with
  | zero => intro s _ j hj; omega
  | succ f ih =>
    intro s h j hj hjs
    rw [drop_cons (show s < plusKnots.length by rw [plus_length]; omega),
      drop_cons (show s < minusKnots.length by rw [minus_length]; omega)] at h
    simp only [domWalk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases j with _ | j
    · simp only [Nat.add_zero, knot_eq, Bool.false_eq_true, if_false, if_true]
      exact ⟨h.1.1, h.1.2⟩
    · have hrec : domWalk f (s+1) (wnat (s+1)) (plusKnots.drop (s+1)) (minusKnots.drop (s+1)) = true := by
        rw [wnat_succ]; exact h.2
      have := ih (s+1) hrec j (by omega) (by omega)
      simpa [show s + (j+1) = s+1+j by omega] using this

private theorem domTail_spec : ∀ f s a b, domTail f s (wnat s) a b (plusKnots.drop s) (minusKnots.drop s) = true →
    ∀ j < f, s + j ≤ topN →
      knot false (s+j) * 100000 * (b * 320^j) ≤ scaleS * wnat (s+j) * (a * 319^j) ∧
      knot true (s+j) * 100000 * (b * 320^j) ≤ scaleS * wnat (s+j) * (a * 319^j) := by
  intro f
  induction f with
  | zero => intro s a b _ j hj; omega
  | succ f ih =>
    intro s a b h j hj hjs
    rw [drop_cons (show s < plusKnots.length by rw [plus_length]; omega),
      drop_cons (show s < minusKnots.length by rw [minus_length]; omega)] at h
    simp only [domTail, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases j with _ | j
    · simp only [Nat.add_zero, knot_eq, Bool.false_eq_true, if_false, if_true, pow_zero, mul_one]
      exact ⟨h.1.1, h.1.2⟩
    · have hrec : domTail f (s+1) (wnat (s+1)) (a*319) (b*320) (plusKnots.drop (s+1))
          (minusKnots.drop (s+1)) = true := by
        rw [wnat_succ]; exact h.2
      have := ih (s+1) (a*319) (b*320) hrec j (by omega) (by omega)
      have e1 : b * 320^(j+1) = b*320 * 320^j := by ring
      have e2 : a * 319^(j+1) = a*319 * 319^j := by ring
      rw [show s + (j+1) = s+1+j by omega, e1, e2]
      exact this

private theorem ratio_of_nat {x y a b : ℕ} (hy : 0 < y) (hb : 0 < b) (h : x * 100000 * b ≤ y * a) :
    (x:ℚ) / y ≤ 1/100000 * ((a:ℚ) / b) := by
  have hq : (x:ℚ) * 100000 * b ≤ y * a := by exact_mod_cast h
  have hy' : (0:ℚ) < y := by exact_mod_cast hy
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hy', show 1/100000 * ((a:ℚ)/b) * y = (y * a) / (100000 * b) by ring,
    le_div_iff₀ (by positivity)]
  linarith

private theorem fee_table (neg : Bool) {s : ℕ} (hs : 2 ≤ s) (ht : s ≤ topN) :
    fee neg s ≤ fine_fee neg s := by
  have hS : (0:ℚ) < scaleS := by exact_mod_cast scaleS_pos
  have hw : (0:ℚ) < wnat s := Nat.cast_pos.mpr (wnat_pos (by omega))
  have hSW : (0:ℚ) < scaleS * wnat s := mul_pos hS hw
  have hf (neg : Bool) : psi neg s / wQ s = (knot neg s : ℚ) / (scaleS * wnat s) := by
    rw [psi, wQ, lin_nat, lin_nat, pq_nat _ ht, wq_nat ht]; field_simp
  by_cases hlow : s < 2560
  · obtain ⟨h1, h2⟩ := domWalk_spec 2558 2 domWalk_ok (s-2) (by omega) (by omega)
    rw [show 2 + (s-2) = s by omega] at h1 h2
    have hB := fineBottom_pos s
    rw [fine_fee_eq]
    cases neg
    · simp only [fee]; rw [hf false, div_le_div_iff₀ hSW hB]
      have := (by exact_mod_cast h1 : ((knot false s * fineBottom s : ℕ):ℚ) ≤
        ((fineTop false s * (scaleS * wnat s) : ℕ):ℚ))
      push_cast at this; linarith
    · simp only [fee]
      rcases h2 with ⟨hl, h⟩ | ⟨hl, h⟩
      · rw [if_pos (by exact_mod_cast hl), le_div_iff₀ hB, one_mul]; exact_mod_cast h
      · rw [if_neg (by push Not; exact_mod_cast hl), hf true, min_one_div hSW,
          div_le_div_iff₀ hSW hB]
        have := (by exact_mod_cast h : ((min (scaleS * wnat s) (knot true s) * fineBottom s : ℕ):ℚ) ≤
          ((fineTop true s * (scaleS * wnat s) : ℕ):ℚ))
        push_cast at this; linarith
  · obtain ⟨j, rfl⟩ : ∃ j, s = 2560 + j := ⟨s - 2560, by omega⟩
    obtain ⟨h1, h2⟩ := domTail_spec 321 2560 1 1 domTail_ok j (by unfold topN at ht; omega) ht
    rw [one_mul, one_mul] at h1 h2
    have hpos := Nat.mul_pos scaleS_pos (wnat_pos (n := 2560 + j) (by omega))
    have hle : psi neg (2560 + j : ℕ) / wQ (2560 + j : ℕ) ≤ 1/100000 * (319/320:ℚ)^j := by
      rw [hf neg, div_pow]
      have hr : (knot neg (2560+j) : ℚ) / ((scaleS * wnat (2560+j) : ℕ) : ℚ) ≤
          1/100000 * (((319^j : ℕ) : ℚ) / ((320^j : ℕ) : ℚ)) := by
        cases neg
        · exact ratio_of_nat hpos (pow_pos (by norm_num) _) h1
        · exact ratio_of_nat hpos (pow_pos (by norm_num) _) h2
      push_cast at hr
      exact hr
    rw [fine_fee_tail (by omega), Nat.add_sub_cancel_left]
    cases neg
    · exact hle
    · simp only [fee]
      rw [if_neg (by push Not; push_cast; linarith [show (0:ℚ) ≤ j by positivity])]
      exact (min_le_right _ _).trans hle

/-- The Euler fee is at most the fine fee at every integer precision s ≥ 2. -/
theorem fee_le_fine (neg : Bool) {s : ℕ} (hs : 2 ≤ s) : fee neg s ≤ fine_fee neg s := by
  by_cases ht : s ≤ topN
  · exact fee_table neg hs ht
  -- beyond the table both fees fall by 319/320 per unit
  obtain ⟨j, rfl⟩ : ∃ j, s = topN + j := ⟨s - topN, by omega⟩
  have h0 := fee_table neg (show 2 ≤ topN by unfold topN; norm_num) le_rfl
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
  rw [hfine]
  cases neg
  · simp only [fee] at h0 ⊢
    rw [hratio]; exact mul_le_mul_of_nonneg_right h0 hth
  · have hT6 : ¬ ((topN:ℕ):ℚ) < 640 := by unfold topN; norm_num
    have hT6' : ¬ (((topN + j : ℕ)):ℚ) < 640 := by
      have h1 : (640:ℚ) ≤ topN := by unfold topN; norm_num
      push Not; push_cast; linarith [show (0:ℚ) ≤ j by positivity]
    simp only [fee, if_neg hT6, if_neg hT6'] at h0 ⊢
    rw [hratio]
    have hr0 : 0 ≤ psi true topN / wQ topN :=
      div_nonneg (psi_nonneg true (Or.inr (by unfold topN; norm_num))) (wQ_pos (by unfold topN; norm_num)).le
    calc min 1 (psi true topN / wQ topN * th^j) ≤ psi true topN / wQ topN * th^j := min_le_right _ _
      _ ≤ fine_fee true topN * th^j := by
          apply mul_le_mul_of_nonneg_right _ hth
          -- at topN the lower fee is the ratio itself, which is below 1
          have hlt : psi true topN / wQ topN ≤ 1 := by
            by_contra hc; push Not at hc
            have := h0; rw [min_eq_left hc.le] at this
            have hf1 : fine_fee true topN < 1 := by
              rw [fine_fee_tail hT]
              have : (319/320:ℚ)^(topN-2560) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              linarith
            linarith
          rwa [min_eq_right hlt] at h0

/-! ## The aggregate profile -/

/-- The aggregate Euler-scale profile at precision s ≥ 2, phrased with the fine fee.
Compare `aggregate_profile_at`: the budget is 2^phi(k−1, s) instead of the reserve
`Ready H k s seed`. -/
theorem aggregate_profile_euler (q : ℕ) {k s : ℕ} (hk : 17 ≤ k) (hs : 2 ≤ s) :
    ∀ a x D : ℕ, (2:ℝ)^(phi ((k:ℚ) - 1) s) ≤ D →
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
  have he := family_euler F hleaf hk (P := S) (fun p h => (hS p h).1) (fun p h => (hS p h).2) hs0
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

end Legendre.EulerSieve
