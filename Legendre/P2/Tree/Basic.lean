import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Descending-prime sieve

The list is in descending order. The call at unchanged level accounts for
branches whose largest label prime lies in the tail of the list.
-/

namespace Legendre.P2.Tree

/-- A signed divisor term, with true denoting a positive sign. -/
abbrev Term := Bool × ℕ

/-- The upper gate receives the residual level before subtracting the tag. -/
def terms (tag : List ℕ → ℕ → ℝ) (takeChild : List ℕ → ℕ → ℝ → Prop)
    [∀ ps p d, Decidable (takeChild ps p d)] : List ℕ → Bool → ℝ → List Term
  | [], _, _ => [(true, 1)]
  | p :: ps, upper, d =>
    terms tag takeChild ps upper d ++
      if !upper = true ∨ takeChild ps p d then
        (terms tag takeChild ps (!upper) (d - tag ps p)).map
          (fun t => (!t.1, p * t.2))
      else []

def sign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def value (row : List Term) (f : ℕ → ℝ) : ℝ :=
  (row.map fun t => sign t.1 * f t.2).sum

private theorem value_append (a b : List Term) (f : ℕ → ℝ) :
    value (a ++ b) f = value a f + value b f := by
  simp [value, List.sum_append]

private theorem value_child (row : List Term) (p : ℕ) (f : ℕ → ℝ) :
    value (row.map fun t => (!t.1, p * t.2)) f =
      -value row (fun m => f (p * m)) := by
  induction row with
  | nil => simp [value]
  | cons t row ih =>
    rcases t with ⟨b, m⟩
    simp only [value, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases b <;> simp [sign] <;> exact add_comm _ _

variable {tag : List ℕ → ℕ → ℝ} {takeChild : List ℕ → ℕ → ℝ → Prop}
variable [∀ ps p d, Decidable (takeChild ps p d)]

theorem value_lower_cons (p : ℕ) (ps : List ℕ) (d : ℝ) (f : ℕ → ℝ) :
    value (terms tag takeChild (p :: ps) false d) f =
      value (terms tag takeChild ps false d) f -
        value (terms tag takeChild ps true (d - tag ps p)) (fun m => f (p * m)) := by
  simp [terms, value_append, value_child, sub_eq_add_neg]

theorem value_upper_cons (p : ℕ) (ps : List ℕ) (d : ℝ) (f : ℕ → ℝ) :
    value (terms tag takeChild (p :: ps) true d) f =
      value (terms tag takeChild ps true d) f -
        if takeChild ps p d then
          value (terms tag takeChild ps false (d - tag ps p)) (fun m => f (p * m))
        else 0 := by
  by_cases h : takeChild ps p d
  · simp [terms, h, value_append, value_child, sub_eq_add_neg]
  · simp [terms, h, value, sub_eq_add_neg]

noncomputable def survival (x : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | p :: ps => (1 - x p) * survival x ps

private theorem survival_nonneg {x : ℕ → ℝ} (hx : ∀ p, x p ≤ 1) (ps : List ℕ) :
    0 ≤ survival x ps := by
  induction ps with
  | nil => simp [survival]
  | cons p ps ih => exact mul_nonneg (sub_nonneg.mpr (hx p)) ih

theorem value_scale (row : List Term) (f g : ℕ → ℝ) (c : ℝ)
    (hf : ∀ t ∈ row, f t.2 = c * g t.2) :
    value row f = c * value row g := by
  induction row with
  | nil => simp [value]
  | cons t row ih =>
    have ht := hf t (by simp)
    specialize ih (fun s hs => hf s (by simp [hs]))
    simp only [value, List.map_cons, List.sum_cons] at ih ⊢
    rw [ht, ih]
    ring

private theorem prime_of_dvd_label {ps : List ℕ} {u : Bool} {d : ℝ}
    {t : Term} (ht : t ∈ terms tag takeChild ps u d) {q : ℕ} (hq : q.Prime)
    (hd : q ∣ t.2) : ∃ p ∈ ps, q ∣ p := by
  induction ps generalizing u d t with
  | nil =>
    simp [terms] at ht
    subst t
    exact (hq.not_dvd_one hd).elim
  | cons p ps ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨r, hr, hqr⟩ := ih ht hd
      exact ⟨r, by simp [hr], hqr⟩
    · split at ht
      next =>
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
        rcases hq.dvd_mul.mp hd with hp | hv'
        · exact ⟨p, by simp, hp⟩
        · obtain ⟨r, hr, hqr⟩ := ih hv hv'
          exact ⟨r, by simp [hr], hqr⟩
      next => simp at ht

/-- Each squarefree label has at most one descending path. -/
theorem labels_nodup (ps : List ℕ) (hps : ps.Pairwise (· > ·))
    (hprime : ∀ p ∈ ps, p.Prime) (upper : Bool) (d : ℝ) :
    ((terms tag takeChild ps upper d).map Prod.snd).Nodup := by
  induction ps generalizing upper d with
  | nil => simp [terms]
  | cons p ps ih =>
    obtain ⟨hlt, hs⟩ := List.pairwise_cons.mp hps
    have hp := hprime p (by simp)
    have htail : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (by simp [hq])
    simp only [terms, List.map_append]
    split
    next =>
      rw [List.map_map, List.nodup_append']
      refine ⟨ih hs htail _ _, ?_, ?_⟩
      · rw [show Prod.snd ∘ (fun t : Term => (!t.1, p * t.2)) =
            (fun n => p * n) ∘ Prod.snd from rfl, ← List.map_map]
        exact (ih hs htail _ _).map (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)
      · intro n hn hn'
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
        obtain ⟨b, _, hb⟩ := List.mem_map.mp hn'
        have hd : p ∣ a.2 := ⟨b.2, hb.symm⟩
        obtain ⟨q, hq, hdq⟩ := prime_of_dvd_label ha hp hd
        exact (not_le_of_gt (hlt q hq)) (Nat.le_of_dvd (htail q hq).pos hdq)
    next => simpa using ih hs htail upper d

noncomputable def divides (m n : ℕ) : ℝ := if n ∣ m then 1 else 0

/-- The Euler product of divisor indicators is the sifted indicator. -/
theorem survival_indicator (ps : List ℕ) (m : ℕ) :
    survival (divides m) ps = if ∃ p ∈ ps, p ∣ m then 0 else 1 := by
  classical
  induction ps with
  | nil => simp [survival]
  | cons p ps ih =>
    have he : (∃ q ∈ p :: ps, q ∣ m) ↔ p ∣ m ∨ ∃ q ∈ ps, q ∣ m := by
      constructor
      · rintro ⟨q, hq, hqm⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl hqm
        · exact Or.inr ⟨q, hq, hqm⟩
      · rintro (h | ⟨q, hq, hqm⟩)
        · exact ⟨p, by simp, h⟩
        · exact ⟨q, by simp [hq], hqm⟩
    simp only [survival, ih, he]
    by_cases h : p ∣ m <;> simp [divides, h]

private theorem divides_mul_of_prime {p n m : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) :
    divides m (p * n) = divides m p * divides m n := by
  have hd : p * n ∣ m ↔ p ∣ m ∧ n ∣ m := by
    constructor
    · exact fun h => ⟨(dvd_mul_right p n).trans h, (dvd_mul_left n p).trans h⟩
    · rintro ⟨h₁, h₂⟩
      exact (hp.coprime_iff_not_dvd.mpr hpn).mul_dvd_of_dvd_of_dvd h₁ h₂
  by_cases h₁ : p ∣ m <;> by_cases h₂ : n ∣ m <;> simp [divides, hd, h₁, h₂]

/-- The pointwise lower and upper polynomials bound the sifted indicator. -/
theorem pointwise (ps : List ℕ) (hps : ps.Pairwise (· > ·))
    (hprime : ∀ p ∈ ps, p.Prime) (m : ℕ) (d : ℝ) :
    value (terms tag takeChild ps false d) (divides m) ≤ survival (divides m) ps ∧
    survival (divides m) ps ≤ value (terms tag takeChild ps true d) (divides m) := by
  induction ps generalizing d with
  | nil => simp [terms, value, sign, survival, divides]
  | cons p ps ih =>
    obtain ⟨hlt, hs⟩ := List.pairwise_cons.mp hps
    have hp := hprime p (by simp)
    have htail : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (by simp [hq])
    have h₁ := ih hs htail d
    have h₂ := ih hs htail (d - tag ps p)
    have hc (u : Bool) :
        value (terms tag takeChild ps u (d - tag ps p)) (fun n => divides m (p * n)) =
          divides m p * value (terms tag takeChild ps u (d - tag ps p)) (divides m) := by
      apply value_scale
      intro t ht
      apply divides_mul_of_prime hp
      intro hd
      obtain ⟨q, hq, hpq⟩ := prime_of_dvd_label ht hp hd
      exact (not_le_of_gt (hlt q hq)) (Nat.le_of_dvd (htail q hq).pos hpq)
    have hx : 0 ≤ divides m p := by unfold divides; split <;> norm_num
    have hsurv := survival_nonneg (x := divides m) (fun q => by unfold divides; split <;> norm_num) ps
    rw [value_lower_cons, value_upper_cons, hc true, survival]
    constructor
    · have h := mul_le_mul_of_nonneg_left h₂.2 hx
      linarith
    · by_cases h : takeChild ps p d
      · rw [ite_eq_left h, hc false]
        have hh := mul_le_mul_of_nonneg_left h₂.1 hx
        linarith
      · rw [ite_eq_right h]
        have hh := mul_nonneg hx hsurv
        linarith

private theorem value_zero (row : List Term) (f : ℕ → ℝ)
    (h : ∀ t ∈ row, f t.2 = 0) : value row f = 0 := by
  have hh := value_scale row f (fun _ => 0) 0 (by simpa using h)
  simpa using hh

/-- The upper polynomial keeps full weight when every prime hit is either
absent from the cut or skipped by the gate along the unchanged-level calls. -/
theorem upper_one (ps : List ℕ) (d : ℝ) (m : ℕ)
    (hskip : ∀ p qs, p :: qs <:+ ps → p ∣ m → ¬ takeChild qs p d) :
    value (terms tag takeChild ps true d) (divides m) = 1 := by
  induction ps with
  | nil => simp [terms, value, sign, divides]
  | cons p ps ih =>
    rw [value_upper_cons, ih (fun q qs h => hskip q qs (h.trans (List.suffix_cons p ps)))]
    by_cases hp : p ∣ m
    · rw [ite_eq_right (hskip p ps List.suffix_rfl hp), sub_zero]
    · by_cases hc : takeChild ps p d
      · rw [ite_eq_left hc, value_zero, sub_zero]
        intro t _
        exact ite_eq_right (fun h => hp ((dvd_mul_right p t.2).trans h))
      · rw [ite_eq_right hc, sub_zero]

open scoped BigOperators

/-- Divisor mass on a finite indexed measure. Using Int.natAbs as the label
map gives integer inputs, including both signs of the same magnitude. -/
noncomputable def count {α : Type*} (A : Finset α) (w : α → ℝ) (label : α → ℕ) (n : ℕ) : ℝ :=
  ∑ m ∈ A, w m * divides (label m) n

private theorem value_count {α : Type*} (row : List Term) (A : Finset α)
    (w : α → ℝ) (label : α → ℕ) :
    value row (count A w label) = ∑ m ∈ A, w m * value row (divides (label m)) := by
  induction row with
  | nil => simp [value]
  | cons t row ih =>
    simp only [value, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [count, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    ring

theorem weighted_bounds {α : Type*} (ps : List ℕ) (hps : ps.Pairwise (· > ·))
    (hprime : ∀ p ∈ ps, p.Prime) (d : ℝ) (A : Finset α) (w : α → ℝ)
    (label : α → ℕ) (hw : ∀ m ∈ A, 0 ≤ w m) :
    value (terms tag takeChild ps false d) (count A w label) ≤
        ∑ m ∈ A, w m * survival (divides (label m)) ps ∧
      ∑ m ∈ A, w m * survival (divides (label m)) ps ≤
        value (terms tag takeChild ps true d) (count A w label) := by
  rw [value_count, value_count]
  exact ⟨Finset.sum_le_sum fun m hm =>
    mul_le_mul_of_nonneg_left (pointwise ps hps hprime (label m) d).1 (hw m hm),
    Finset.sum_le_sum fun m hm =>
    mul_le_mul_of_nonneg_left (pointwise ps hps hprime (label m) d).2 (hw m hm)⟩

/-- A divisor-count model with an absolute error allowance for each label. -/
theorem discrepancy (row : List Term) (f R : ℕ → ℝ) (h : ℝ)
    (hf : ∀ t ∈ row, |f t.2 - h / (t.2 : ℝ)| ≤ R t.2) :
    |value row f - h * value row (fun n => 1 / (n : ℝ))| ≤
      (row.map fun t => R t.2).sum := by
  induction row with
  | nil => simp [value]
  | cons t row ih =>
    specialize ih (fun s hs => hf s (by simp [hs]))
    have ht := hf t (by simp)
    simp only [value, List.map_cons, List.sum_cons] at ih ⊢
    rw [show sign t.1 * f t.2 + (row.map fun t => sign t.1 * f t.2).sum -
        h * (sign t.1 * (1 / (t.2 : ℝ)) +
          (row.map fun t => sign t.1 * (1 / (t.2 : ℝ))).sum) =
        sign t.1 * (f t.2 - h / (t.2 : ℝ)) +
          ((row.map fun t => sign t.1 * f t.2).sum -
            h * (row.map fun t => sign t.1 * (1 / (t.2 : ℝ))).sum) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    simpa [abs_mul, show |sign t.1| = 1 by cases t.1 <;> norm_num [sign]] using ht

end Legendre.P2.Tree
