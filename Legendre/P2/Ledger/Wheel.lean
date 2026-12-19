import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Wheel counts

The integers coprime to M are periodic modulo M with φ(M) per period. Writing
C(n) = #{m < n : (m, M) = 1}, the deviation M·C(n) − φ(M)·n depends only on
n mod M (`wcount_period`), so bounds lo ≤ M·C(r) − φ(M)·r ≤ hi checked for
r < M hold for every n. Then every interval (u, w] has at most
(φ(M)·(w − u) + hi − lo)/M integers coprime to M (`wcount_interval_le`).

The check walks r = 0, …, M − 1 once with a running count, split as a balanced
tree so that the kernel recursion stays shallow (`devTree`, `devTree_sound`).
For M = 30030 = 2·3·5·7·11·13 the deviation lies in [−106530, 100770]
(`wheel_30030`), so an interval has at most (5760·(w − u) + 207300)/30030
integers free of the primes up to 13.
-/

namespace Legendre.P2.Ledger

/-- C(n) = #{m < n : (m, M) = 1}. -/
def wcount (M n : ℕ) : ℕ := Nat.count (fun m => m.Coprime M) n

private theorem wcount_shift (M a b : ℕ) : wcount M (M * a + b) = wcount M (M * a) + wcount M b := by
  rw [wcount, Nat.count_add]
  congr 1
  simp only [Nat.coprime_mul_left_add_left]
  rfl

private theorem wcount_mul (M q : ℕ) : wcount M (M * q) = M.totient * q := by
  have hM : wcount M M = M.totient := by
    rw [wcount, Nat.count_eq_card_filter_range, Nat.totient]
    congr 1
    ext a
    simp only [Finset.mem_filter, Nat.coprime_comm]
  induction q with
  | zero => simp [wcount]
  | succ q ih => rw [Nat.mul_succ, wcount_shift, ih, hM, Nat.mul_succ]

theorem wcount_period (M q r : ℕ) :
    wcount M (M * q + r) = M.totient * q + wcount M r := by
  rw [wcount_shift, wcount_mul]

/-- One step of the walk: the deviation at r with running count c lies in [lo, hi]. -/
def devOk (M φ : ℕ) (lo hi : ℤ) (r c : ℕ) : Bool :=
  decide (lo ≤ (M : ℤ) * c - φ * r) && decide ((M : ℤ) * c - φ * r ≤ hi)

/-- Walk n steps from a with running count c; returns the count at a + n. -/
def devLeaf (M φ : ℕ) (lo hi : ℤ) : ℕ → ℕ → ℕ → Option ℕ
  | _, 0, c => some c
  | a, n + 1, c =>
    if devOk M φ lo hi a c then devLeaf M φ lo hi (a + 1) n (c + if Nat.gcd a M = 1 then 1 else 0)
    else none

/-- The walk on [a, a + n) split k times into halves. -/
def devTree (M φ : ℕ) (lo hi : ℤ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, a, n, c => devLeaf M φ lo hi a n c
  | k + 1, a, n, c =>
    match devTree M φ lo hi k a (n / 2) c with
    | none => none
    | some c' => devTree M φ lo hi k (a + n / 2) (n - n / 2) c'

private theorem wcount_succ (M a : ℕ) :
    wcount M (a + 1) = wcount M a + if Nat.gcd a M = 1 then 1 else 0 := by
  rw [wcount, Nat.count_succ, ← wcount]

private theorem devLeaf_sound (M φ : ℕ) (lo hi : ℤ) :
    ∀ n a c c', devLeaf M φ lo hi a n c = some c' → c = wcount M a →
      (∀ r, a ≤ r → r < a + n → devOk M φ lo hi r (wcount M r) = true) ∧ c' = wcount M (a + n) := by
  intro n
  induction n with
  | zero =>
    intro a c c' h hc
    simp only [devLeaf, Option.some.injEq] at h
    exact ⟨fun r h1 h2 => by omega, by rw [← h, hc, Nat.add_zero]⟩
  | succ n ih =>
    intro a c c' h hc
    simp only [devLeaf] at h
    cases hok : devOk M φ lo hi a c
    · simp [hok] at h
    simp only [hok, ite_true] at h
    obtain ⟨h1, h2⟩ := ih (a + 1) _ c' h (by rw [hc, wcount_succ])
    refine ⟨fun r hr1 hr2 => ?_, by rw [h2]; ring_nf⟩
    rcases Nat.eq_or_lt_of_le hr1 with rfl | hlt
    · rw [← hc]; exact hok
    · exact h1 r hlt (by omega)

theorem devTree_sound (M φ : ℕ) (lo hi : ℤ) :
    ∀ k a n c c', devTree M φ lo hi k a n c = some c' → c = wcount M a →
      (∀ r, a ≤ r → r < a + n → devOk M φ lo hi r (wcount M r) = true) ∧ c' = wcount M (a + n) := by
  intro k
  induction k with
  | zero => exact fun a n c c' h hc => devLeaf_sound M φ lo hi n a c c' h hc
  | succ k ih =>
    intro a n c c' h hc
    simp only [devTree] at h
    split at h
    · exact absurd h (by simp)
    · rename_i c₁ h₁
      obtain ⟨g₁, e₁⟩ := ih a (n / 2) c c₁ h₁ hc
      obtain ⟨g₂, e₂⟩ := ih (a + n / 2) (n - n / 2) c₁ c' h e₁
      refine ⟨fun r hr1 hr2 => ?_, by rw [e₂]; congr 1; omega⟩
      by_cases hr : r < a + n / 2
      · exact g₁ r hr1 hr
      · exact g₂ r (by omega) (by omega)

/-- **Wheel deviation.** If the walk over one period succeeds, the deviation
M·C(n) − φ(M)·n lies in [lo, hi] for every n. -/
theorem wcount_dev {M : ℕ} (hM : 0 < M) {lo hi : ℤ} {k : ℕ}
    (h : devTree M M.totient lo hi k 0 M 0 = some M.totient) (n : ℕ) :
    lo ≤ (M : ℤ) * wcount M n - M.totient * n ∧ (M : ℤ) * wcount M n - M.totient * n ≤ hi := by
  have hs := (devTree_sound M M.totient lo hi k 0 M 0 _ h (by simp [wcount])).1
  obtain ⟨Q, R, hR, rfl⟩ : ∃ Q R, R < M ∧ n = M * Q + R :=
    ⟨n / M, n % M, Nat.mod_lt _ hM, (Nat.div_add_mod n M).symm⟩
  have hr := hs R (Nat.zero_le _) (by rw [Nat.zero_add]; exact hR)
  simp only [devOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  have e : (M : ℤ) * (wcount M (M * Q + R) : ℕ) - M.totient * ((M * Q + R : ℕ) : ℤ) =
      M * wcount M R - M.totient * R := by
    rw [wcount_period]; push_cast; ring
  rw [e]
  exact hr

/-- **Wheel count.** Under the period check, (u, w] has at most
(φ(M)·(w − u) + hi − lo)/M integers coprime to M. -/
theorem wcount_interval_le {M : ℕ} (hM : 0 < M) {lo hi : ℤ} {k : ℕ}
    (h : devTree M M.totient lo hi k 0 M 0 = some M.totient) {u w : ℕ} (huw : u ≤ w) :
    (((Finset.Ioc u w).filter (fun m => m.Coprime M)).card : ℝ) ≤
      ((M.totient : ℝ) * ((w - u : ℕ) : ℝ) + ((hi - lo : ℤ) : ℝ)) / (M : ℝ) := by
  have hcard : ((Finset.Ioc u w).filter (fun m => m.Coprime M)).card =
      wcount M (w + 1) - wcount M (u + 1) := by
    rw [wcount, wcount, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    have hsub : (Finset.range (u + 1)).filter (fun m => m.Coprime M) ⊆
        (Finset.range (w + 1)).filter (fun m => m.Coprime M) :=
      Finset.filter_subset_filter _ fun x hx =>
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) (by omega))
    rw [← Finset.card_sdiff_of_subset hsub]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h3⟩, fun h => by omega⟩
    · rintro ⟨⟨h1, h3⟩, h4⟩
      refine ⟨⟨?_, by omega⟩, h3⟩
      by_contra hc
      exact h4 ⟨by omega, h3⟩
  have hle : wcount M (u + 1) ≤ wcount M (w + 1) :=
    Nat.count_monotone _ (by omega : u + 1 ≤ w + 1)
  obtain ⟨a1, a2⟩ := wcount_dev hM h (w + 1)
  obtain ⟨b1, b2⟩ := wcount_dev hM h (u + 1)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [hcard, le_div_iff₀ hM', Nat.cast_sub hle, Nat.cast_sub huw]
  have key : (M : ℤ) * ((wcount M (w + 1) : ℤ) - wcount M (u + 1)) ≤
      M.totient * ((w : ℤ) - u) + (hi - lo) := by
    push_cast at a1 a2 b1 b2
    nlinarith
  have := (Int.cast_le (R := ℝ)).mpr key
  push_cast at this ⊢
  linarith

/-- The period walk for the wheel M = 30030, checked by the kernel. -/
theorem wheel_30030 :
    devTree 30030 (Nat.totient 30030) (-106530) 100770 8 0 30030 0 = some (Nat.totient 30030) := by
  rw [show Nat.totient 30030 = 5760 by decide +kernel]
  decide +kernel

end Legendre.P2.Ledger
