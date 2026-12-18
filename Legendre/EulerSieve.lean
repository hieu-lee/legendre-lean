import Legendre.EulerWeight
import Legendre.EulerSmall
import Legendre.LogRatio

/-!
# The Euler-scale linear sieve

Remove the largest prime p of the mask at each step. The truncated mask keeps
the label and its precision σ moves to σ' with w(σ') = ρ·w(σ), ρ = p/(p−1).
The child d·p is charged the Euler scale after p is removed, so its
precision is σ' − 320 − 1/128 and the one-prime rule `step` closes the
induction. Leaves are empty masks whose label is at most the budget; their
error is absorbed by the family's loss.

* Below 2^16 the scale is renormalized exactly (`EulerSmall`), so a child
  costs no more than its scale and the precision follows ρ exactly.
* Above 2^16, `Fits κ` bounds log₂ p by the scale plus κ. The budget pays
  κ per unit of precision and keeps κ·(1923/320)·log(c/(4κ)) for the growth
  of the precision at the cap. A `Scale` supplies κ and the initial scale:
  `floorScale` (κ = 17/5) from the elementary Mertens bound, and in
  `EulerRH` κ = 1/8 from Schoenfeld's bound.

There is no Rankin seed, no batch truncation and no crossing loss.
-/

namespace Legendre.EulerSieve
open Finset Legendre.Rough

/-! ## Families and Euler scales -/

/-- Counts of surviving labels, with a distribution budget and a
remainder whose two children use disjoint parts of the parent budget. -/
structure Family where
  mass : ℚ
  budget : ℚ
  count : ℕ → Finset ℕ → ℚ
  loss : ℕ → Finset ℕ → ℚ
  mass_nonneg : 0 ≤ mass
  count_nonneg : ∀ d P, 0 ≤ count d P
  loss_nonneg : ∀ d P, 0 ≤ loss d P
  split : ∀ d {P : Finset ℕ}, primes P → ∀ {p : ℕ}, p.Prime → p ∉ P →
    count d (insert p P) + count (d*p) P = count d P
  separate : ∀ d {P : Finset ℕ}, primes P → ∀ {p : ℕ}, p.Prime → p ∉ P →
    loss d P + loss (d*p) P ≤ loss d (insert p P)

/-- Every prime of the mask above 2^16 is at most 2 to its Euler scale plus κ. -/
def Fits (κ : ℚ) (P : Finset ℕ) (c : ℚ) : Prop :=
  ∀ p ∈ P, 2^16 < p → (p:ℝ) ≤ (2:ℝ)^(((c * density (P.filter (p < ·)) + κ : ℚ)) : ℝ)

/-- Initial data for masks of primes up to 2^k: the Euler scale c fits every
prime with slack κ, and c keeps at least b on the primes above 2^16. -/
structure Scale (k : ℕ) where
  κ : ℚ
  c : ℚ
  b : ℚ
  κ_pos : 0 < κ
  b_log : 4 * κ ≤ b
  b_small : 1601/100 ≤ b + κ
  fits : ∀ P : Finset ℕ, primes P → (∀ p ∈ P, p ≤ 2^k) → Fits κ P c
  bound : ∀ P : Finset ℕ, primes P → (∀ p ∈ P, p ≤ 2^k) → b ≤ c * density (P.filter (2^16 < ·))

theorem fits_floor {P : Finset ℕ} {k : ℕ} (hP : primes P)
    (hb : ∀ p ∈ P, p ≤ 2^k) : Fits (17/5) P ((k:ℚ)-1) := by
  intro p hp _
  have hi := (Nat.log_mono_right (b:=2) (hb p hp)).trans_eq (Nat.log_pow (by decide) _)
  have h := Level.shell_ratio hi (S := P.filter (p < ·)) (by
    intro q hq
    obtain ⟨hq,hpq⟩ := mem_filter.mp hq
    exact ⟨hP q hq,(Nat.pow_log_le_self 2 (hP p hp).ne_zero).trans_lt hpq,hb q hq⟩)
  have hlt : p < 2^(Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  have h1 : (p:ℝ) ≤ (2:ℝ)^((Nat.log 2 p + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hlt.le
  refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have : ((Nat.log 2 p + 1 : ℕ) : ℚ) ≤ ((k:ℚ)-1) * density (P.filter (p < ·)) + 17/5 := by
    push_cast; linarith
  exact_mod_cast this

/-- The elementary scale: slack 17/5 from `Level.shell_ratio`, scale k − 1. -/
def floorScale {k : ℕ} (hk : 16 ≤ k) : Scale k where
  κ := 17/5
  c := (k:ℚ) - 1
  b := 68/5
  κ_pos := by norm_num
  b_log := by norm_num
  b_small := by norm_num
  fits := fun _ hP hb => fits_floor hP hb
  bound := fun P hP hb => by
    have := Level.shell_ratio (j := 16) (k := k) hk (S := P.filter (2^16 < ·))
      (fun p hp => ⟨hP p (mem_filter.mp hp).1, (mem_filter.mp hp).2, hb p (mem_filter.mp hp).1⟩)
    push_cast at this; linarith

/-! ## Signed errors -/

def delta (F : Family) (neg : Bool) (d : ℕ) (P : Finset ℕ) : ℚ :=
  (if neg then F.mass/d * density P - F.count d P else F.count d P - F.mass/d * density P)
    - F.loss d P

theorem delta_insert (F : Family) {P : Finset ℕ} (hP : primes P) {p : ℕ}
    (hp : p.Prime) (hf : p ∉ P) (neg : Bool) (d : ℕ) :
    delta F neg d (insert p P) ≤ delta F neg d P + delta F (!neg) (d*p) P := by
  unfold delta
  rw [← F.split d hP hp hf, density_insert hf, Nat.cast_mul, div_mul_eq_div_div]
  cases neg <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
    div_eq_mul_inv] <;> linarith only [F.separate d hP hp hf]

theorem trivial_lower (F : Family) (d : ℕ) (P : Finset ℕ) :
    delta F true d P ≤ F.mass/d * density P :=
  (sub_le_self _ (F.loss_nonneg d P)).trans (sub_le_self _ (F.count_nonneg d P))

/-- Empty masks below the budget: the remainder is part of the loss. -/
def Leaf (F : Family) : Prop :=
  ∀ d : ℕ, 0 < d → (d:ℚ) ≤ F.budget → |F.count d ∅ - F.mass/d| ≤ F.loss d ∅

theorem delta_leaf {F : Family} (hl : Leaf F) (neg : Bool) {d : ℕ} (hd : 0 < d)
    (hb : (d:ℚ) ≤ F.budget) : delta F neg d ∅ ≤ 0 := by
  have h := hl d hd hb
  unfold delta
  simp only [density, prod_empty, mul_one]
  cases neg
  · simp only [Bool.false_eq_true, ite_false]; linarith [le_abs_self (F.count d ∅ - F.mass/d)]
  · simp only [ite_true]; linarith [neg_abs_le (F.count d ∅ - F.mass/d)]

/-! ## Budgets -/

theorem budget_label {F : Family} {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x)
    (h : (2:ℝ)^x ≤ ((F.budget / d : ℚ) : ℝ)) : (d:ℚ) ≤ F.budget := by
  have h1 : (1:ℝ) ≤ ((F.budget / d : ℚ) : ℝ) := le_trans (Real.one_le_rpow (by norm_num) hx) h
  have h2 : (1:ℚ) ≤ F.budget / d := by exact_mod_cast h1
  rwa [le_div_iff₀ (by exact_mod_cast hd), one_mul] at h2

/-- Dividing by p costs its bit length. -/
theorem budget_child {B : ℚ} {d p : ℕ} (hp : 0 < p) {x y : ℝ}
    (hxy : (p:ℝ) ≤ (2:ℝ)^y) (h : (2:ℝ)^x ≤ ((B / d : ℚ) : ℝ)) :
    (2:ℝ)^(x - y) ≤ ((B / (d*p : ℕ) : ℚ) : ℝ) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  rw [Real.rpow_sub (by norm_num)]
  push_cast at h ⊢
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) y), show (B:ℝ) / (d*p) = B/d/p by ring,
    div_mul_eq_mul_div, le_div_iff₀ hp']
  calc (2:ℝ)^x * p ≤ (B/d) * 2^y := mul_le_mul h hxy hp'.le (le_trans (by positivity) h)
    _ = _ := by ring

/-! ## Rescaling a mask when its largest prime leaves -/

theorem density_top {P : Finset ℕ} {p q : ℕ} (hp : p ∈ P) (hmax : ∀ r ∈ P, r ≤ p) (hq : q < p)
    (lt : Bool) :
    density (P.filter (fun r => if lt then q < r else q ≤ r)) =
      (1 - 1/(p:ℚ)) * density ((P.erase p).filter (fun r => if lt then q < r else q ≤ r)) := by
  have he : P.filter (fun r => if lt then q < r else q ≤ r) =
      insert p ((P.erase p).filter (fun r => if lt then q < r else q ≤ r)) := by
    ext r
    simp only [mem_filter, mem_insert, mem_erase]
    constructor
    · rintro ⟨hr, hc⟩
      by_cases h : r = p
      · exact Or.inl h
      · exact Or.inr ⟨⟨h, hr⟩, hc⟩
    · rintro (rfl | ⟨⟨_, hr⟩, hc⟩)
      · exact ⟨hp, by cases lt <;> simp <;> omega⟩
      · exact ⟨hr, hc⟩
  rw [he, density_insert (by simp)]

/-- The small-prime certificate: every child costs at most its scale. -/
def SmallFits (P : Finset ℕ) (c : ℚ) : Prop :=
  ∀ p ∈ P, (p = 2 → 1/3 ≤ c * density (P.filter (p ≤ ·))) ∧
    (3 ≤ p → (p:ℝ) ≤ (2:ℝ)^(((c * density (P.filter (p ≤ ·)) : ℚ)) : ℝ))

theorem SmallFits.erase {P : Finset ℕ} {c : ℚ} (h : SmallFits P c) {p : ℕ} (hp : p ∈ P)
    (hmax : ∀ r ∈ P, r ≤ p) : SmallFits (P.erase p) (c * (1 - 1/p)) := by
  intro q hq
  have hqp : q < p := lt_of_le_of_ne (hmax q (mem_of_mem_erase hq)) (ne_of_mem_erase hq)
  have he := density_top hp hmax hqp false
  simp only [Bool.false_eq_true, ite_false] at he
  rw [mul_assoc, ← he]
  exact h q (mem_of_mem_erase hq)

/-- The scale-free fee algebra of one step. -/
private theorem combine {f f' fo M V : ℚ} {p : ℕ} (hp : 2 ≤ p) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hstep : (p/(p-1:ℚ)) * f' + (p/(p-1:ℚ) - 1) * fo ≤ f) :
    f' * (M * V) + fo * (M / p * V) ≤ f * (M * ((1 - 1/(p:ℚ)) * V)) := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  have h1 : (0:ℚ) < p - 1 := by linarith
  have hMV : 0 ≤ M * V := mul_nonneg hM hV
  have e : (1 - 1/(p:ℚ)) * (p/(p-1)) = 1 := by field_simp
  have := mul_le_mul_of_nonneg_left hstep (mul_nonneg hMV (show (0:ℚ) ≤ 1 - 1/p by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith))
  have e2 : (1 - 1/(p:ℚ)) * (p/(p-1) - 1) = 1/p := by field_simp; ring
  calc f' * (M * V) + fo * (M / p * V)
      = M * V * (1 - 1/(p:ℚ)) * ((p/(p-1:ℚ)) * f' + (p/(p-1:ℚ) - 1) * fo) := by
        have hp0 : (p:ℚ) ≠ 0 := by positivity
        field_simp
        ring
    _ ≤ M * V * (1 - 1/(p:ℚ)) * f := by linarith
    _ = f * (M * ((1 - 1/(p:ℚ)) * V)) := by ring


/-! ## Steps shared by both regimes -/

/-- The precision of a lower node that is not trivial is at least 640. -/
theorem lower_active {σ : ℚ} (h : ¬ 1 ≤ fee true σ) : 640 ≤ σ ∧ fee true σ < 1 := by
  refine ⟨?_, lt_of_not_ge h⟩
  by_contra hc
  push Not at hc
  exact h (by simp [fee, hc])

theorem density_le_one' {S : Finset ℕ} (hS : primes S) : density S ≤ 1 := by
  simpa [density] using density_subset hS (empty_subset S)

theorem density_single {p : ℕ} {P : Finset ℕ} (hp : p ∈ P) (hmax : ∀ r ∈ P, r ≤ p) :
    P.filter (p ≤ ·) = {p} := by
  ext r; simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hr, h⟩; exact le_antisymm (hmax r hr) h
  · rintro rfl; exact ⟨hp, le_rfl⟩

theorem filter_lt_empty {p : ℕ} {P : Finset ℕ} (hmax : ∀ r ∈ P, r ≤ p) :
    P.filter (p < ·) = ∅ := by
  ext r; simp only [mem_filter, notMem_empty, iff_false, not_and, not_lt]
  exact fun hr => hmax r hr

/-! ## Primes up to 2^16 -/

theorem small_claim (F : Family) (hl : Leaf F) :
    ∀ P : Finset ℕ, primes P → ∀ c : ℚ, 0 ≤ c → SmallFits P c →
    ∀ (neg : Bool) (σ : ℚ) (d : ℕ), 0 < σ → 0 < d →
    (2:ℝ)^(((c*σ/320 : ℚ)) : ℝ) ≤ ((F.budget/d : ℚ) : ℝ) →
    delta F neg d P ≤ fee neg σ * (F.mass/d * density P) := by
  intro P
  induction P using Finset.strongInductionOn with
  | _ P ih =>
  intro hP c hc hfit neg σ d hσ hd hB
  have hM : 0 ≤ F.mass / d := div_nonneg F.mass_nonneg (Nat.cast_nonneg d)
  have hfee := fee_nonneg neg (Or.inr hσ)
  rcases P.eq_empty_or_nonempty with rfl | hne
  · have h0 : (0:ℝ) ≤ (((c*σ/320 : ℚ)) : ℝ) := by
      have : (0:ℚ) ≤ c*σ/320 := by positivity
      exact_mod_cast this
    have := delta_leaf hl neg hd (budget_label hd h0 hB)
    simp only [density, prod_empty, mul_one]
    exact this.trans (mul_nonneg hfee hM)
  by_cases htriv : neg = true ∧ 1 ≤ fee true σ
  · obtain ⟨rfl, h1⟩ := htriv
    exact (trivial_lower F d P).trans
      (le_mul_of_one_le_left (mul_nonneg hM (density_pos hP).le) h1)
  have hl' : neg = true → 640 ≤ σ ∧ fee true σ < 1 := fun h =>
    lower_active (fun h' => htriv ⟨h, h'⟩)
  set p := P.max' hne with hpdef
  have hpP : p ∈ P := max'_mem P hne
  have hmax : ∀ r ∈ P, r ≤ p := fun r hr => le_max' P r hr
  have hpp : p.Prime := hP p hpP
  set P' := P.erase p with hP'def
  have hP' : primes P' := fun q hq => hP q (mem_of_mem_erase hq)
  have hins : insert p P' = P := insert_erase hpP
  have hnot : p ∉ P' := notMem_erase p P
  have hp2 : (2:ℚ) ≤ p := by exact_mod_cast hpp.two_le
  set c' := c * (1 - 1/p) with hc'def
  have hq1 : (0:ℚ) ≤ 1 - 1/p := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hc' : 0 ≤ c' := mul_nonneg hc hq1
  set ρ : ℚ := p/(p-1) with hρdef
  have hρ : 1 ≤ ρ := by rw [hρdef, le_div_iff₀ (by linarith)]; linarith
  set σ' := σ * ρ with hσ'def
  have hσσ' : σ ≤ σ' := le_mul_of_one_le_right hσ.le hρ
  have hσ'0 : 0 < σ' := lt_of_lt_of_le hσ hσσ'
  have hcs : c' * σ' = c * σ := by
    have hp1 : (p:ℚ) - 1 ≠ 0 := by linarith
    have hp0 : (p:ℚ) ≠ 0 := by linarith
    rw [hc'def, hσ'def, hρdef]; field_simp
  have hw : ρ * wQ σ ≤ wQ σ' := by
    have h3 := (wQ_lip hσ.le hσσ').2.2
    rw [hσ'def] at h3 ⊢
    nlinarith [wQ_pos hσ]
  have key := step neg hσ hl' hρ hσσ' hw
  have h1 := ih P' (erase_ssubset hpP) hP' c' hc' (hfit.erase hpP hmax) neg σ' d hσ'0 hd
    (by rw [hcs]; exact hB)
  have hcharge : c * density (P.filter (p ≤ ·)) = c' := by
    rw [density_single hpP hmax]; simp [density, hc'def]
  have hMp : 0 ≤ F.mass / (d*p : ℕ) := div_nonneg F.mass_nonneg (Nat.cast_nonneg _)
  have hDP' := density_pos hP'
  have hdp : 0 < d * p := Nat.mul_pos hd hpp.pos
  have h2 : delta F (!neg) (d*p) P' ≤ fee (!neg) (σ' - lag) * (F.mass/(d*p : ℕ) * density P') := by
    by_cases hct : (!neg) = true ∧ 1 ≤ fee true (σ' - lag)
    · rw [hct.1]
      exact (trivial_lower F _ P').trans (le_mul_of_one_le_left (mul_nonneg hMp hDP'.le) hct.2)
    -- the child is upper, or lower with fee below 1
    have h960 : (!neg) = false → 640 ≤ σ' := fun h => by
      cases neg
      · simp at h
      · exact le_trans (hl' rfl).1 hσσ'
    have hlow : (!neg) = true → 640 ≤ σ' - lag := fun h =>
      (lower_active (fun h' => hct ⟨h, h'⟩)).1
    have hlag : (320:ℚ) < lag := by unfold lag; norm_num
    have hpos : (!neg) = true ∨ 0 < σ' - lag := by
      cases h : (!neg)
      · right; have := h960 h; unfold lag; linarith
      · left; rfl
    have hfo := fee_nonneg (!neg) hpos
    have hσc : 320 ≤ σ' := by
      cases h : (!neg)
      · linarith [h960 h]
      · linarith [hlow h]
    have hexp : c' * (σ' - 320) / 320 = c * σ / 320 - c' := by rw [← hcs]; ring
    by_cases hP'e : P' = ∅
    · -- the child is a leaf
      have hge : (0:ℝ) ≤ (((c*σ/320 : ℚ)) : ℝ) - (if p = 2 then 1 else ((c':ℚ):ℝ)) := by
        split_ifs with h2
        · have hc3 : 1/3 ≤ c' := by rw [← hcharge]; exact ((hfit p hpP).1 h2)
          have hσ3 : 960 ≤ σ' := by
            cases h : (!neg)
            · have := (hl' (by cases neg <;> simp_all)).1
              rw [hσ'def, hρdef, h2]; push_cast; linarith
            · linarith [hlow h]
          have : (1:ℚ) ≤ c * σ / 320 := by rw [← hcs]; nlinarith
          have : (1:ℝ) ≤ (((c*σ/320 : ℚ)) : ℝ) := by exact_mod_cast this
          linarith
        · have : (0:ℚ) ≤ c * σ / 320 - c' := by rw [← hexp]; have := sub_nonneg.2 hσc; positivity
          have : (0:ℝ) ≤ (((c*σ/320 - c' : ℚ)) : ℝ) := by exact_mod_cast this
          push_cast at this ⊢; linarith
      have hpy : (p:ℝ) ≤ (2:ℝ)^(if p = 2 then (1:ℝ) else ((c':ℚ):ℝ)) := by
        split_ifs with h2
        · rw [h2]; norm_num
        · have h3 : 3 ≤ p := by have := hpp.two_le; omega
          have := (hfit p hpP).2 h3
          rwa [hcharge] at this
      have hbud := budget_child hpp.pos hpy hB
      have := delta_leaf hl (!neg) hdp (budget_label hdp hge hbud)
      rw [hP'e]
      simp only [density, prod_empty, mul_one]
      exact this.trans (mul_nonneg hfo hMp)
    -- the child has primes below p, so p ≥ 3
    have hp3 : 3 ≤ p := by
      obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr hP'e
      have hqp : q < p := lt_of_le_of_ne (hmax q (mem_of_mem_erase hq)) (ne_of_mem_erase hq)
      have := (hP' q hq).two_le
      omega
    have hpy : (p:ℝ) ≤ (2:ℝ)^(((c':ℚ)):ℝ) := by
      have := (hfit p hpP).2 hp3; rwa [hcharge] at this
    have hbud := budget_child hpp.pos hpy hB
    have hbud' : (2:ℝ)^(((c'*(σ'-320)/320 : ℚ)) : ℝ) ≤ ((F.budget/(d*p : ℕ) : ℚ) : ℝ) := by
      rw [hexp]; push_cast at hbud ⊢; exact hbud
    have hIH := ih P' (erase_ssubset hpP) hP' c' hc' (hfit.erase hpP hmax) (!neg) (σ' - 320)
      (d*p) (by
        cases h : (!neg)
        · linarith [h960 h]
        · linarith [hlow h]) hdp hbud'
    refine hIH.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hMp hDP'.le))
    exact fee_anti hpos (by linarith)
  have hdel : delta F neg d P ≤ delta F neg d P' + delta F (!neg) (d*p) P' := by
    rw [← hins]; exact delta_insert F hP' hpp hnot neg d
  have hden : density P = (1 - 1/(p:ℚ)) * density P' := by rw [← hins, density_insert hnot]
  rw [hden]
  refine hdel.trans ((add_le_add h1 h2).trans ?_)
  rw [Nat.cast_mul, ← div_div]
  exact combine hpp.two_le hM hDP'.le (by simpa [hρdef] using key)


/-! ## Primes above 2^16 -/

/-- The budget exponent: the level (c + κ)·σ/320 and the reserve for the
growth of the precision at the cap. -/
noncomputable def phi (κ c σ : ℚ) : ℝ :=
  (((c + κ) * σ / 320 : ℚ) : ℝ) + (κ : ℝ) * ((capM + 3 : ℝ)/320) * Real.log ((c:ℝ) / (4 * κ))

theorem phi_step {κ c σ σ' : ℚ} {p : ℕ} (hp : 2^16 < p) (hκ : 0 < κ) (hc : 4 * κ ≤ c)
    (hσ : 0 < σ) (h2 : σ' ≤ (p/(p-1)) * σ) (h3 : σ' - σ ≤ (capM + 2) * (p/(p-1) - 1)) :
    phi κ (c * (1 - 1/p)) σ' ≤ phi κ c σ := by
  have hpq : (65537:ℚ) ≤ p := by exact_mod_cast hp
  have hpr : (65537:ℝ) ≤ p := by exact_mod_cast hp
  have hM : (capM:ℚ) = 1920 := by norm_num [capM]
  have hMr : (capM:ℝ) = 1920 := by norm_num [capM]
  have hc0 : (0:ℚ) < c := by linarith
  -- the level part, in ℚ
  have hp1 : (p:ℚ) - 1 ≠ 0 := by linarith
  have hρ : (p:ℚ)/(p-1) - 1 = 1/(p-1) := by field_simp; ring
  have hlev : (c * (1 - 1/p) + κ) * σ' - (c + κ) * σ ≤ κ * ((1920 + 2) / ((p:ℚ) - 1)) := by
    have hcs : c * (1 - 1/p) * σ' ≤ c * σ := by
      have hpos : (0:ℚ) ≤ c * (1 - 1/p) :=
        mul_nonneg hc0.le (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
      have : c * (1 - 1/p) * ((p/(p-1)) * σ) = c * σ := by field_simp
      calc c * (1 - 1/p) * σ' ≤ c * (1 - 1/p) * ((p/(p-1)) * σ) :=
            mul_le_mul_of_nonneg_left h2 hpos
        _ = c * σ := this
    rw [hρ, hM] at h3
    have h3' : σ' - σ ≤ (1920 + 2) / ((p:ℚ) - 1) := by
      rw [show (1920 + 2) / ((p:ℚ) - 1) = (1920 + 2) * (1/((p:ℚ) - 1)) by ring]; exact h3
    calc (c * (1 - 1/p) + κ) * σ' - (c + κ) * σ
        = (c * (1 - 1/p) * σ' - c * σ) + κ * (σ' - σ) := by ring
      _ ≤ 0 + κ * ((1920 + 2) / ((p:ℚ) - 1)) := by
          apply add_le_add (by linarith)
          exact mul_le_mul_of_nonneg_left h3' hκ.le
      _ = _ := by ring
  -- the logarithm part
  have hκr : (0:ℝ) < κ := by exact_mod_cast hκ
  have hL : 1/(p:ℝ) ≤ Real.log ((c:ℝ) / (4 * κ)) - Real.log (((c * (1 - 1/p) : ℚ):ℝ) / (4 * κ)) := by
    have hc' : (0:ℝ) < ((c * (1 - 1/p) : ℚ):ℝ) := by
      have : (0:ℚ) < c * (1 - 1/p) := mul_pos hc0 (by rw [sub_pos, div_lt_one (by linarith)]; linarith)
      exact_mod_cast this
    rw [← Real.log_div (by positivity) (by positivity)]
    have he : (c:ℝ) / (4 * κ) / ((((c * (1 - 1/p) : ℚ)) : ℝ) / (4 * κ)) = p/(p-1) := by
      push_cast; field_simp
    rw [he]
    have := Real.one_sub_inv_le_log_of_pos (x := (p:ℝ)/(p-1)) (by apply div_pos <;> linarith)
    rw [inv_div] at this
    have e : 1 - ((p:ℝ)-1)/p = 1/p := by field_simp; ring
    linarith
  have hlevr : (((c * (1 - 1/p) + κ) * σ' / 320 : ℚ) : ℝ) - (((c + κ) * σ / 320 : ℚ) : ℝ) ≤
      κ * ((1920 + 2) / ((p:ℝ) - 1)) / 320 := by
    have : (c * (1 - 1/p) + κ) * σ' / 320 - (c + κ) * σ / 320 ≤
        κ * ((1920 + 2) / ((p:ℚ) - 1)) / 320 := by linarith
    have h := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h ⊢
    exact h
  unfold phi
  rw [hMr] at *
  have hkey : (κ:ℝ) * ((1920 + 2) / (p - 1)) / 320 ≤ κ * ((1920 + 3)/320) * (1/p) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 320)]
    have h1 : (0:ℝ) < p - 1 := by linarith
    have : (1920 + 2) / ((p:ℝ) - 1) ≤ (1920 + 3) / p := by
      rw [div_le_div_iff₀ h1 (by linarith)]; nlinarith
    have e : (κ:ℝ) * ((1920 + 3)/320) * (1/(p:ℝ)) * 320 = κ * ((1920 + 3)/p) := by
      field_simp
    rw [e]
    linarith [mul_le_mul_of_nonneg_left this hκr.le]
  have := mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ κ * ((1920 + 3)/320) by positivity)
  linarith

theorem phi_child {κ c σ' : ℚ} {p : ℕ} (hp : 2^16 < p) (hκ : 0 ≤ κ) (hc : 0 ≤ c) :
    phi κ (c * (1 - 1/p)) (σ' - lag) ≤ phi κ (c * (1 - 1/p)) σ' - (((c + κ : ℚ)) : ℝ) := by
  have hpq : (65537:ℚ) ≤ p := by exact_mod_cast hp
  have h : (c + κ) ≤ (c * (1 - 1/p) + κ) * lag / 320 := by
    unfold lag
    rw [le_div_iff₀ (by norm_num)]
    have hp0 : (0:ℚ) < p := by linarith
    have e : c * (1 - 1/p) = c - c/p := by ring
    have hcp : 320 * (c/p) ≤ (c - c/p)/128 := by
      rw [le_div_iff₀ (by norm_num : (0:ℚ) < 128)]
      have : c/p * (40961) ≤ c := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hp0]; nlinarith
      nlinarith
    rw [e]; nlinarith
  unfold phi
  have : ((c * (1 - 1/p) + κ) * (σ' - lag) / 320 : ℚ) =
      (c * (1 - 1/p) + κ) * σ' / 320 - (c * (1 - 1/p) + κ) * lag / 320 := by ring
  have h' : (((c + κ : ℚ)) : ℝ) ≤ ((((c * (1 - 1/p) + κ) * lag / 320 : ℚ)) : ℝ) := by
    exact_mod_cast h
  rw [this]; push_cast at h' ⊢; linarith

/-- The largest prime is at most 2^(c + κ). -/
theorem top_bound {κ : ℚ} {P : Finset ℕ} {c : ℚ} (hfit : Fits κ P c) {p : ℕ} (hp : p ∈ P)
    (hmax : ∀ r ∈ P, r ≤ p) (hbig : 2^16 < p) : (p:ℝ) ≤ (2:ℝ)^((((c + κ : ℚ))) : ℝ) := by
  have h := hfit p hp hbig
  rwa [filter_lt_empty hmax, density, prod_empty, mul_one] at h

theorem Fits.erase_top {κ : ℚ} {P : Finset ℕ} {c : ℚ} (h : Fits κ P c) {p : ℕ} (hp : p ∈ P)
    (hmax : ∀ r ∈ P, r ≤ p) : Fits κ (P.erase p) (c * (1 - 1/p)) := by
  intro q hq hbig
  have hqp : q < p := lt_of_le_of_ne (hmax q (mem_of_mem_erase hq)) (ne_of_mem_erase hq)
  have he := density_top hp hmax hqp true
  simp only [ite_true] at he
  rw [mul_assoc, ← he]
  exact h q (mem_of_mem_erase hq) hbig

theorem boundary_erase {b : ℚ} {P : Finset ℕ} {c : ℚ} (h : b ≤ c * density (P.filter (2^16 < ·)))
    {p : ℕ} (hp : p ∈ P) (hmax : ∀ r ∈ P, r ≤ p) (hbig : 2^16 < p) :
    b ≤ c * (1 - 1/p) * density ((P.erase p).filter (2^16 < ·)) := by
  have he := density_top hp hmax hbig true
  simp only [ite_true] at he
  rwa [mul_assoc, ← he]

/-- Small masks with an Euler scale of at least 16.01 are certified by `EulerSmall`. -/
theorem smallFits_of {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2^16) {c : ℚ}
    (hc : 1601/100 ≤ c) : SmallFits P c := by
  intro p hp
  have hsub : P.filter (p ≤ ·) ⊆ above (p-1) := by
    intro q hq
    obtain ⟨hqP, hpq⟩ := mem_filter.mp hq
    have hqp := hP q hqP
    simp only [above, through, mem_filter, mem_Ioc]
    exact ⟨⟨⟨hqp.pos, by simpa using hb q hqP⟩, hqp⟩, by have := (hP p hp).two_le; omega⟩
  have hD := density_subset (fun q hq => (mem_filter.mp (mem_filter.mp hq).1).2) hsub
  have hD0 : 0 ≤ density (above (p-1)) :=
    (density_pos (fun q hq => (mem_filter.mp (mem_filter.mp hq).1).2)).le
  have hmono : 1601/100 * density (above (p-1)) ≤ c * density (P.filter (p ≤ ·)) :=
    mul_le_mul hc hD hD0 (by linarith)
  have hg := small_good (hP p hp) (hb p hp)
  refine ⟨fun h2 => (hg.1 h2).trans hmono, fun h3 => (hg.2 h3).trans ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hmono)

theorem scale_ge {b c D : ℚ} (hb : 0 < b) (h : b ≤ c * D) (h0 : 0 < D) (h1 : D ≤ 1) : b ≤ c := by
  have hc0 : 0 < c := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc h0.le]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc0.le]

theorem large_claim (F : Family) (hl : Leaf F) {κ b : ℚ} (hκ : 0 < κ) (hb4 : 4 * κ ≤ b)
    (hbs : 1601/100 ≤ b + κ) :
    ∀ P : Finset ℕ, primes P → ∀ c : ℚ, Fits κ P c → b ≤ c * density (P.filter (2^16 < ·)) →
    ∀ (neg : Bool) (σ : ℚ) (d : ℕ), 0 < σ → 0 < d →
    (2:ℝ)^(phi κ c σ) ≤ ((F.budget/d : ℚ) : ℝ) →
    delta F neg d P ≤ fee neg σ * (F.mass/d * density P) := by
  intro P
  induction P using Finset.strongInductionOn with
  | _ P ih =>
  intro hP c hfit hbd neg σ d hσ hd hB
  have hM : 0 ≤ F.mass / d := div_nonneg F.mass_nonneg (Nat.cast_nonneg d)
  have hc : b ≤ c := scale_ge (by linarith) hbd
    (density_pos (fun q hq => hP q (mem_filter.mp hq).1))
    (density_le_one' (fun q hq => hP q (mem_filter.mp hq).1))
  have hc4 : 4 * κ ≤ c := hb4.trans hc
  have hlog : 0 ≤ Real.log ((c:ℝ) / (4 * κ)) := Real.log_nonneg (by
    have hκr : (0:ℝ) < κ := by exact_mod_cast hκ
    rw [le_div_iff₀ (by positivity)]
    have : ((4 * κ : ℚ):ℝ) ≤ c := by exact_mod_cast hc4
    push_cast at this; linarith)
  have hphi : (((c + κ) * σ / 320 : ℚ) : ℝ) ≤ phi κ c σ := by
    unfold phi
    have : (0:ℝ) ≤ κ * ((capM + 3 : ℝ)/320) := by
      have hκr : (0:ℝ) < κ := by exact_mod_cast hκ
      positivity
    nlinarith
  by_cases hsm : ∀ p ∈ P, p ≤ 2^16
  · -- switch to the exact small-prime scale c + κ
    exact small_claim F hl P hP (c + κ) (by linarith) (smallFits_of hP hsm (by linarith))
      neg σ d hσ hd (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hphi) hB)
  push Not at hsm
  have hne : P.Nonempty := let ⟨q, hq, _⟩ := hsm; ⟨q, hq⟩
  by_cases htriv : neg = true ∧ 1 ≤ fee true σ
  · obtain ⟨rfl, h1⟩ := htriv
    exact (trivial_lower F d P).trans
      (le_mul_of_one_le_left (mul_nonneg hM (density_pos hP).le) h1)
  have hl' : neg = true → 640 ≤ σ ∧ fee true σ < 1 := fun h =>
    lower_active (fun h' => htriv ⟨h, h'⟩)
  set p := P.max' hne with hpdef
  have hpP : p ∈ P := max'_mem P hne
  have hmax : ∀ r ∈ P, r ≤ p := fun r hr => le_max' P r hr
  have hpp : p.Prime := hP p hpP
  have hbig : 2^16 < p := let ⟨q, hq, hq'⟩ := hsm; lt_of_lt_of_le hq' (hmax q hq)
  set P' := P.erase p with hP'def
  have hP' : primes P' := fun q hq => hP q (mem_of_mem_erase hq)
  have hins : insert p P' = P := insert_erase hpP
  have hnot : p ∉ P' := notMem_erase p P
  have hpq : (65537:ℚ) ≤ p := by exact_mod_cast hbig
  set c' := c * (1 - 1/p) with hc'def
  set ρ : ℚ := p/(p-1) with hρdef
  have hρ : 1 ≤ ρ := by rw [hρdef, le_div_iff₀ (by linarith)]; linarith
  obtain ⟨σ', hσσ', hw, hσρ, hgrow⟩ := exists_step hσ hρ
  have hσ'0 : 0 < σ' := lt_of_lt_of_le hσ hσσ'
  have key := step neg hσ hl' hρ hσσ' (le_of_eq hw.symm)
  have hB' : (2:ℝ)^(phi κ c' σ') ≤ ((F.budget/d : ℚ) : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (phi_step hbig hκ hc4 hσ hσρ hgrow)) hB
  have h1 := ih P' (erase_ssubset hpP) hP' c' (Fits.erase_top hfit hpP hmax)
    (boundary_erase hbd hpP hmax hbig) neg σ' d hσ'0 hd hB'
  have hMp : 0 ≤ F.mass / (d*p : ℕ) := div_nonneg F.mass_nonneg (Nat.cast_nonneg _)
  have hDP' := density_pos hP'
  have hdp : 0 < d * p := Nat.mul_pos hd hpp.pos
  have h2 : delta F (!neg) (d*p) P' ≤ fee (!neg) (σ' - lag) * (F.mass/(d*p : ℕ) * density P') := by
    by_cases hct : (!neg) = true ∧ 1 ≤ fee true (σ' - lag)
    · rw [hct.1]
      exact (trivial_lower F _ P').trans (le_mul_of_one_le_left (mul_nonneg hMp hDP'.le) hct.2)
    have hpos : 0 < σ' - lag := by
      cases h : (!neg)
      · have : 640 ≤ σ := (hl' (by cases neg <;> simp_all)).1
        unfold lag; linarith
      · have := (lower_active (fun h' => hct ⟨h, h'⟩)).1; linarith
    have hbud := budget_child hpp.pos (top_bound hfit hpP hmax hbig) hB'
    have hbud' : (2:ℝ)^(phi κ c' (σ' - lag)) ≤ ((F.budget/(d*p : ℕ) : ℚ) : ℝ) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by have := phi_child (σ' := σ') hbig hκ.le (show (0:ℚ) ≤ c by linarith)
            linarith)) hbud
    exact ih P' (erase_ssubset hpP) hP' c' (Fits.erase_top hfit hpP hmax)
      (boundary_erase hbd hpP hmax hbig) (!neg) (σ' - lag) (d*p) hpos hdp hbud'
  have hdel : delta F neg d P ≤ delta F neg d P' + delta F (!neg) (d*p) P' := by
    rw [← hins]; exact delta_insert F hP' hpp hnot neg d
  have hden : density P = (1 - 1/(p:ℚ)) * density P' := by rw [← hins, density_insert hnot]
  rw [hden]
  refine hdel.trans ((add_le_add h1 h2).trans ?_)
  rw [Nat.cast_mul, ← div_div]
  exact combine hpp.two_le hM hDP'.le (by simpa [hρdef] using key)

/-! ## The profile -/

/-- **Euler-scale linear sieve.** For a mask of primes up to 2^k, a scale S and
any precision s > 0, the sifted count is within the fee of the expected count,
up to the family's loss, once the budget is at least 2^phi(S.κ, S.c, s), that is
2^((S.c + S.κ)·s/320 + S.κ·(1923/320)·log(S.c/(4·S.κ))). -/
theorem family_euler (F : Family) (hl : Leaf F) {k : ℕ} (S : Scale k)
    {P : Finset ℕ} (hP : primes P) (hb : ∀ p ∈ P, p ≤ 2^k) {s : ℚ} (hs : 0 < s)
    (hD : (2:ℝ)^(phi S.κ S.c s) ≤ F.budget) :
    (1 - fee true s) * (F.mass * density P) - F.loss 1 P ≤ F.count 1 P ∧
    F.count 1 P ≤ (1 + fee false s) * (F.mass * density P) + F.loss 1 P := by
  have hB : (2:ℝ)^(phi S.κ S.c s) ≤ ((F.budget / ((1:ℕ):ℚ) : ℚ) : ℝ) := by
    simpa using hD
  have hlo := large_claim F hl S.κ_pos S.b_log S.b_small P hP _ (S.fits P hP hb) (S.bound P hP hb)
    true s 1 hs one_pos hB
  have hhi := large_claim F hl S.κ_pos S.b_log S.b_small P hP _ (S.fits P hP hb) (S.bound P hP hb)
    false s 1 hs one_pos hB
  simp only [delta, Bool.false_eq_true, ite_false, ite_true, Nat.cast_one, div_one] at hlo hhi
  constructor <;> linarith

end Legendre.EulerSieve
