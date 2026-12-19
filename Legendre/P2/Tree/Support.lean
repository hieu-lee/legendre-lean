import Legendre.P2.Tree.Euler
import Legendre.P2.Interval.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace Legendre.P2.Tree

open Real

/-- A cofactor retains unit upper weight if each prime hit is above the
one-third log-level threshold. The tag bound is needed only at the hits. -/
theorem upper_credit (E : ℝ → ℝ) (ps : List ℕ) (m : ℕ) (d : ℝ)
    (hp : ∀ p ∈ ps, 1 < p)
    (hhit : ∀ p qs, p :: qs <:+ ps → p ∣ m →
      (1.1266 : ℝ) * d ≤ 3 * log p ∧ log p * density qs ≤ (1.1266 : ℝ)) :
    value (eulerTerms E ps true d) (divides m) = 1 := by
  classical
  unfold eulerTerms
  apply upper_one
  intro p qs hs hm hg
  have hpos := density_pos qs fun q hq => hp q (hs.sublist.subset (by simp [hq]))
  obtain ⟨hl, ht⟩ := hhit p qs hs hm
  have hh := mul_le_mul_of_nonneg_right hl hpos.le
  nlinarith only [hh, ht, hg.1]

/-- Inductive support bound. An upper row may keep the empty label, and
a lower row may also keep a singleton without testing its tag. -/
theorem support_of_gate {tag : List ℕ → ℕ → ℝ}
    {gate : List ℕ → ℕ → ℝ → Prop} [∀ qs p d, Decidable (gate qs p d)]
    {K : ℝ} (hK : 0 < K) (ps : List ℕ)
    (hgate : ∀ qs p d, gate qs p d → 3 * tag qs p < d)
    (hcost : ∀ p qs, p :: qs <:+ ps →
      (p : ℝ) ≤ exp (tag qs p) ∧
      (p : ℝ) ≤ K * exp (3 * tag qs p) ∧
      ∀ q ∈ qs, (p : ℝ) * q ≤ K * exp (3 * tag qs p))
    (upper : Bool) (d : ℝ) (t : Term) (ht : t ∈ terms tag gate ps upper d) :
    t.2 = 1 ∨ (upper = false ∧ t.2 ∈ ps) ∨ (t.2 : ℝ) < K * exp d := by
  induction ps generalizing upper d t with
  | nil =>
    have he : t = (true, 1) := by simpa [terms] using ht
    exact Or.inl (congrArg Prod.snd he)
  | cons p ps ih =>
    have hc := hcost p ps List.suffix_rfl
    have htail : ∀ q qs, q :: qs <:+ ps →
        (q : ℝ) ≤ exp (tag qs q) ∧
        (q : ℝ) ≤ K * exp (3 * tag qs q) ∧
        ∀ r ∈ qs, (q : ℝ) * r ≤ K * exp (3 * tag qs q) :=
      fun q qs h => hcost q qs (h.trans (List.suffix_cons p ps))
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · rcases ih htail upper d t ht with h | ⟨h, hm⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h, by simp [hm]⟩)
      · exact Or.inr (Or.inr h)
    · split at ht
      next hg =>
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
        have hi := ih htail (!upper) (d - tag ps p) v hv
        have hcombine (h : (v.2 : ℝ) < K * exp (d - tag ps p)) :
            ((p * v.2 : ℕ) : ℝ) < K * exp d := by
          push_cast
          calc
            (p : ℝ) * v.2 ≤ exp (tag ps p) * v.2 :=
              mul_le_mul_of_nonneg_right hc.1 (by positivity)
            _ < exp (tag ps p) * (K * exp (d - tag ps p)) :=
              mul_lt_mul_of_pos_left h (exp_pos _)
            _ = K * exp d := by
              rw [← mul_left_comm, ← exp_add, show tag ps p + (d - tag ps p) = d by ring]
        cases upper
        · rcases hi with h | ⟨h, _⟩ | h
          · exact Or.inr (Or.inl ⟨rfl, by simp [h]⟩)
          · cases h
          · exact Or.inr (Or.inr (hcombine h))
        · have hg' : gate ps p d := hg.resolve_left (by decide)
          have hlt := mul_lt_mul_of_pos_left (exp_lt_exp.mpr (hgate ps p d hg')) hK
          rcases hi with h | ⟨_, hm⟩ | h
          · exact Or.inr (Or.inr (by simpa [h] using hc.2.1.trans_lt hlt))
          · exact Or.inr (Or.inr (by push_cast; exact (hc.2.2 _ hm).trans_lt hlt))
          · exact Or.inr (Or.inr (hcombine h))
      next => simp at ht

set_option maxRecDepth 8000 in
private theorem small_three : (3 : ℝ) < 0.10331 * exp (3 * 1.1266) := by
  have h : (3 : ℝ) < (10331/100000) * exp (3 * (11266/10000)) := by
    interval_cert 32 16
  norm_num at h ⊢
  exact h

set_option maxRecDepth 8000 in
private theorem small_five : (15 : ℝ) < 0.10331 * exp (3 * (1.1266 / (2/3))) := by
  have h : (15 : ℝ) < (10331/100000) * exp (3 * ((11266/10000) / (2/3))) := by
    interval_cert 32 16
  norm_num at h ⊢
  exact h

set_option maxRecDepth 8000 in
private theorem small_seven : (35 : ℝ) < 0.10331 * exp (3 * (1.1266 / (8/15))) := by
  have h : (35 : ℝ) < (10331/100000) * exp (3 * ((11266/10000) / (8/15))) := by
    interval_cert 32 16
  norm_num at h ⊢
  exact h

private theorem odd_small {p : ℕ} (hp : p.Prime) (ho : 2 < p) (h : p < 11) :
    p = 3 ∨ p = 5 ∨ p = 7 := by
  interval_cases p <;> norm_num at *

/-- The final tested prime and its possible free child have the local
cost required by the strict 0.10331 support bound. -/
theorem odd_local_cost {p : ℕ} {v : ℝ} (hp : p.Prime) (ho : 2 < p)
    (hlog : log p ≤ v)
    (h3 : p = 3 → 1.1266 ≤ v) (h5 : p = 5 → 1.1266 / (2/3) ≤ v)
    (h7 : p = 7 → 1.1266 / (8/15) ≤ v) :
    (p : ℝ) ≤ exp v ∧ (p : ℝ) ≤ 0.10331 * exp (3 * v) ∧
      ∀ q : ℕ, q.Prime → 2 < q → q < p → (p : ℝ) * q ≤ 0.10331 * exp (3 * v) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hv := (log_le_iff_le_exp hp0).mp hlog
  have hcube : (p : ℝ)^3 ≤ exp (3 * v) := by
    calc
      _ ≤ exp v ^ 3 := pow_le_pow_left₀ hp0.le hv _
      _ = _ := by rw [← exp_nat_mul]; norm_num
  have hpos : 0 ≤ (0.10331 : ℝ) := by norm_num
  have move {x u : ℝ} (hx : x < 0.10331 * exp (3 * u)) (hu : u ≤ v) :
      x ≤ 0.10331 * exp (3 * v) :=
    hx.le.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hpos)
  refine ⟨hv, ?_⟩
  by_cases h11 : p < 11
  · rcases odd_small hp ho h11 with rfl | rfl | rfl
    · refine ⟨by simpa using move small_three (h3 rfl), ?_⟩
      intro q _ hq hqp
      omega
    · have hh := move small_five (h5 rfl)
      refine ⟨by norm_num; linarith, ?_⟩
      intro q hq hqo hqp
      have hq3 : q = 3 := by rcases odd_small hq hqo (by omega) with h | h | h <;> omega
      subst q
      norm_num at hh ⊢
      exact hh
    · have hh := move small_seven (h7 rfl)
      refine ⟨by norm_num; linarith, ?_⟩
      intro q hq hqo hqp
      have hq5 : q ≤ 5 := by rcases odd_small hq hqo (by omega) with h | h | h <;> omega
      have hq5' : (q : ℝ) ≤ 5 := by exact_mod_cast hq5
      push_cast
      linarith
  · have h11' : (11 : ℝ) ≤ p := by exact_mod_cast (le_of_not_gt h11)
    have hsq : (p : ℝ)^2 ≤ 0.10331 * exp (3 * v) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h11') (sq_nonneg (p : ℝ)),
        mul_le_mul_of_nonneg_left hcube (show (0 : ℝ) ≤ 0.10331 by norm_num), sq_nonneg (p : ℝ)]
    refine ⟨?_, fun q _ _ hqp => ?_⟩
    · exact (by nlinarith [mul_nonneg hp0.le (show 0 ≤ (p : ℝ) - 1 by linarith)] :
        (p : ℝ) ≤ (p : ℝ)^2).trans hsq
    · have hqp' : (q : ℝ) ≤ p := by exact_mod_cast hqp.le
      have hqq : (p : ℝ) * q ≤ (p : ℝ)^2 := by
        simpa [pow_two] using mul_le_mul_of_nonneg_left hqp' hp0.le
      exact hqq.trans hsq

end Legendre.P2.Tree
