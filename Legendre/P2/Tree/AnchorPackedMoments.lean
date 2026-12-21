import Legendre.P2.Tree.AnchorPackedSieve

/-!
# Count and index sum of the set bits of a packed block

Split the bits `i = 32 j + r` into 32 planes. Plane `r` is a sum of powers
`R^j` with `R = 2^32`, and `R^j ≡ 1 + j (R - 1) (mod (R - 1)^2)`, so one
remainder recovers both the number of its bits and the sum of their `j`.
-/

namespace Legendre.P2.Tree.Anchor
open Finset

/-- Number of selected indices below `c`. -/
def selCount (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | c+1 => (if s c then 1 else 0) + selCount s c

/-- Sum of the selected indices below `c`. -/
def selSum (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | c+1 => (if s c then c else 0) + selSum s c

theorem selCount_le (s : ℕ → Bool) : ∀ c, selCount s c ≤ c
  | 0 => le_rfl
  | c+1 => by
    have := selCount_le s c
    simp only [selCount]
    split <;> omega

theorem selSum_le (s : ℕ → Bool) : ∀ c, 2 * selSum s c ≤ c * c
  | 0 => le_rfl
  | c+1 => by
    have := selSum_le s c
    simp only [selSum]
    split <;> nlinarith

private theorem pow_mod_sq (D : ℕ) : ∀ t, ∃ X, (D+1)^t = 1 + t*D + D^2*X
  | 0 => ⟨0, by simp⟩
  | t+1 => by
    obtain ⟨X, hX⟩ := pow_mod_sq D t
    exact ⟨X + t + D*X, by rw [pow_succ, hX]; ring⟩

theorem selStride_decomp {w : ℕ} (s : ℕ → Bool) :
    ∀ c, ∃ Y, selStride w s c = selCount s c + (2^w - 1) * selSum s c + (2^w - 1)^2 * Y
  | 0 => ⟨0, by simp [selStride, selCount, selSum]⟩
  | c+1 => by
    obtain ⟨Y, hY⟩ := selStride_decomp (w := w) s c
    set D := 2^w - 1
    have hR : 2^w = D + 1 := by have := Nat.one_le_two_pow (n := w); omega
    obtain ⟨X, hX⟩ := pow_mod_sq D c
    have hp : 2^(w*c) = 1 + c*D + D^2*X := by rw [pow_mul, hR, hX]
    simp only [selStride, selCount, selSum, hY]
    by_cases hs : s c = true
    · simp only [hs, ite_true, hp]
      exact ⟨X + Y, by ring⟩
    · simp only [hs, Bool.false_eq_true, ite_false]
      exact ⟨Y, by ring⟩

/-- One remainder decodes the count and index sum of a plane. -/
theorem selStride_decode {w : ℕ} (s : ℕ → Bool) (c : ℕ)
    (hc : selCount s c < 2^w - 1) (hs : selSum s c < 2^w - 1) :
    selStride w s c % (2^w - 1)^2 % (2^w - 1) = selCount s c ∧
      selStride w s c % (2^w - 1)^2 / (2^w - 1) = selSum s c := by
  obtain ⟨Y, hY⟩ := selStride_decomp (w := w) s c
  set D := 2^w - 1
  have hD : 0 < D := by omega
  have hlt : selCount s c + D * selSum s c < D^2 := by
    calc selCount s c + D * selSum s c < D + D * selSum s c := by omega
      _ = D * (selSum s c + 1) := by ring
      _ ≤ D * D := Nat.mul_le_mul_left D (by omega)
      _ = D^2 := by ring
  have hmod : selStride w s c % D^2 = selCount s c + D * selSum s c := by
    rw [hY, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmod]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hc, zero_add]

/-- Plane `r` of `B`: the bits `r + 32 j` for `j < L`, moved to positions `32 j`. -/
theorem plane_eq (B r L : ℕ) :
    (B >>> r) &&& stride 32 L = selStride 32 (fun j => B.testBit (r + 32*j)) L := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_stride (by decide),
    testBit_selStride (by decide)]
  by_cases h : ∃ t < L, k = 32 * t
  · obtain ⟨t, ht, rfl⟩ := h
    have hd : decide (∃ t' < L, 32 * t = 32 * t') = true := decide_eq_true ⟨t, ht, rfl⟩
    rw [hd, Bool.and_true]
    by_cases hb : B.testBit (r + 32*t) = true
    · rw [hb]; symm; exact decide_eq_true ⟨t, ht, hb, rfl⟩
    · rw [Bool.not_eq_true] at hb
      rw [hb]; symm
      apply decide_eq_false
      rintro ⟨t', -, hb', ht'⟩
      have : t' = t := by omega
      subst this
      rw [hb] at hb'
      exact Bool.false_ne_true hb'
  · rw [decide_eq_false h, Bool.and_false]
    symm
    apply decide_eq_false
    rintro ⟨t, ht, -, rfl⟩
    exact h ⟨t, ht, rfl⟩

/-- Moments of planes `0, …, r-1` of a block of `L` lanes. -/
def planeMoments (B L : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | r+1 =>
    let D := 2^32 - 1
    let x := ((B >>> r) &&& ((2^(32*L) - 1) / D)) % D^2
    let prev := planeMoments B L r
    (prev.1 + x % D, prev.2 + 32 * (x / D) + r * (x % D))

private theorem planeMoments_eq {B L : ℕ} (hL : L ≤ 65536) :
    ∀ r, planeMoments B L r =
      (∑ q ∈ range r, selCount (fun j => B.testBit (q + 32*j)) L,
       ∑ q ∈ range r, (32 * selSum (fun j => B.testBit (q + 32*j)) L +
          q * selCount (fun j => B.testBit (q + 32*j)) L))
  | 0 => by simp [planeMoments]
  | r+1 => by
    have ih := planeMoments_eq (B := B) hL r
    set s := fun j => B.testBit (r + 32*j)
    have hc : selCount s L < 2^32 - 1 := by have := selCount_le s L; omega
    have hs : selSum s L < 2^32 - 1 := by
      have := selSum_le s L
      have : L * L ≤ 65536 * 65536 := Nat.mul_le_mul hL hL
      omega
    obtain ⟨h1, h2⟩ := selStride_decode (w := 32) s L hc hs
    have hpl := plane_eq B r L
    rw [stride_eq_div (by decide)] at hpl
    simp only [planeMoments, sum_range_succ, ih]
    rw [hpl, h1, h2, add_assoc]

/-- Indicator sums over the bits below `32 L`, gathered plane by plane. -/
private theorem planes_sum (B : ℕ) :
    ∀ L, ∑ q ∈ range 32, (32 * selSum (fun j => B.testBit (q + 32*j)) L +
          q * selCount (fun j => B.testBit (q + 32*j)) L) =
        ∑ i ∈ range (32*L), if B.testBit i then i else 0
  | 0 => by simp [selSum, selCount]
  | L+1 => by
    have ih := planes_sum B L
    rw [show 32*(L+1) = 32*L + 32 by ring, sum_range_add, ← ih, ← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    simp only [selSum, selCount]
    rw [show 32*L + q = q + 32*L by ring]
    split <;> ring

private theorem planes_count (B : ℕ) :
    ∀ L, ∑ q ∈ range 32, selCount (fun j => B.testBit (q + 32*j)) L =
        ∑ i ∈ range (32*L), if B.testBit i then 1 else 0
  | 0 => by simp [selCount]
  | L+1 => by
    have ih := planes_count B L
    rw [show 32*(L+1) = 32*L + 32 by ring, sum_range_add, ← ih, ← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    simp only [selCount]
    rw [show 32*L + q = q + 32*L by ring]
    ring

/-- The count and index sum of the set bits below `32 L`. -/
theorem planeMoments_spec {B L : ℕ} (hL : L ≤ 65536) :
    planeMoments B L 32 =
      (∑ i ∈ range (32*L), if B.testBit i then 1 else 0,
       ∑ i ∈ range (32*L), if B.testBit i then i else 0) := by
  rw [planeMoments_eq hL, planes_count, planes_sum]

end Legendre.P2.Tree.Anchor
