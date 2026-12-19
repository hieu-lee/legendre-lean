import Legendre.P2.Tree.Certificates
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Legendre.P2.Tree

noncomputable def height (row : Array (ℕ × ℕ)) (i : ℕ) : ℝ := entry row i / (scale : ℝ)

noncomputable def mass (row : Array (ℕ × ℕ)) (i : ℕ) : ℝ :=
  area row i / (128 * (scale : ℝ))

noncomputable def chord (a b t : ℝ) : ℝ := (1 - t) * a + t * b

/-- Trapezoid from fraction t of a grid cell to its right endpoint. -/
noncomputable def segmentMass (a b t : ℝ) : ℝ := (1 - t) * (chord a b t + b) / 128

theorem chord_antitone {a b : ℝ} (hab : b ≤ a) : Antitone (chord a b) := by
  intro x y hxy
  unfold chord
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy)]

/-- The integral is convex on a cell, so it lies below its endpoint chord. -/
theorem segment_chord {a b t : ℝ} (hab : b ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    segmentMass a b t ≤ chord ((a + b) / 128) 0 t := by
  unfold segmentMass chord
  have h := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sub_nonneg.mpr hab)
  nlinarith only [h]

/-- Multiplying a decreasing chord by the increasing level gives a concave
quadratic. Together with the convex integral this transfers the two
integer checks to every real point of the cell. -/
theorem cell_price {a b x y left right t : ℝ} (hab : b ≤ a) (hxy : x ≤ y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : left ≤ x * a) (hr : right ≤ y * b) :
    chord left right t ≤ chord x y t * chord a b t := by
  have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht')
  have h₂ := mul_le_mul_of_nonneg_left hr ht
  have h₃ := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
    (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hab))
  unfold chord
  nlinarith only [h₁, h₂, h₃]

/-- The exact short upper expression is bounded by the polygon when each
endpoint satisfies the integer inequality for level times (1 + height). -/
theorem short_cell_price {a b x y A t : ℝ} (hab : b ≤ a) (hxy : x ≤ y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : A ≤ x * (1 + a)) (hr : A ≤ y * (1 + b)) :
    A - chord x y t ≤ chord x y t * chord a b t := by
  have h := cell_price (a := 1 + a) (b := 1 + b) (by linarith) hxy ht ht' hl hr
  unfold chord at *
  nlinarith only [h]

/-- On dyadic tail cell k+1 the source mass at the shifted query is at most
4·source(8)/2^(k+1), and the new row is at least 9·target(8)/2^(k+1)
after multiplication by the level. -/
theorem tail_price {source target s : ℝ} (ht : 0 ≤ target)
    (hc : 4 * source ≤ 9 * target) (hs : 9 ≤ s) (k : ℕ) :
    4 * source / (2 : ℝ)^k ≤ s * (target / (2 : ℝ)^k) := by
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_right hs ht)) (by positivity : (0 : ℝ) ≤ 2 ^ k)

/-- The profile follows the polygon up to 8 and the dyadic step tail
past 8. Arguments below the first knot are clamped there. -/
noncomputable def gridProfile (row : Array (ℕ × ℕ)) (start last : ℕ) (s : ℝ) : ℝ :=
  if 8 ≤ s then height row last / (2 : ℝ) ^ ⌊s - 8⌋₊
  else
    let x := max 0 (64 * s - start)
    let i := ⌊x⌋₊
    chord (height row i) (height row (i + 1)) (x - i)

/-- The continuous tail primitive agrees with the areas at stored knots.
In the dyadic tail its slope is minus the corresponding step height. -/
noncomputable def gridMass (row : Array (ℕ × ℕ)) (start last : ℕ) (s : ℝ) : ℝ :=
  if 8 ≤ s then
    let k := ⌊s - 8⌋₊
    (2 - (s - 8 - k)) * (height row last / (2 : ℝ)^k)
  else
    let x := max 0 (64 * s - start)
    let i := ⌊x⌋₊
    mass row (i + 1) + segmentMass (height row i) (height row (i + 1)) (x - i)

noncomputable def E : ℝ → ℝ := gridProfile lowerGrid 128 384

noncomputable def O : ℝ → ℝ := gridProfile upperGrid 64 448

noncomputable def lowerBudget (s : ℝ) : ℝ := gridMass upperGrid 64 448 (s - 1)

noncomputable def upperBudget (s : ℝ) : ℝ :=
  if s ≤ 3 then 3 - s + gridMass lowerGrid 128 384 2
  else gridMass lowerGrid 128 384 (s - 1)

end Legendre.P2.Tree

namespace Legendre.P2.Tree

private theorem height_nonneg (row : Array (ℕ × ℕ)) (i : ℕ) : 0 ≤ height row i := by
  unfold height
  positivity

private theorem scale_pos : (0 : ℝ) < scale := by norm_num [scale]

private theorem cast_cell {row : Array (ℕ × ℕ)} {i : ℕ}
    (h : entry row (i + 1) ≤ entry row i ∧
      area row i = entry row i + entry row (i + 1) + area row (i + 1)) :
    height row (i + 1) ≤ height row i ∧
      mass row i = (height row i + height row (i + 1)) / 128 + mass row (i + 1) := by
  have hr : (area row i : ℝ) = entry row i + entry row (i + 1) + area row (i + 1) := by
    exact_mod_cast h.2
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast h.1) scale_pos.le, by
    unfold mass height
    rw [hr]
    ring⟩

private theorem cell_mass_le {row : Array (ℕ × ℕ)} {i : ℕ} {t : ℝ}
    (h : entry row (i + 1) ≤ entry row i ∧
      area row i = entry row i + entry row (i + 1) + area row (i + 1))
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    mass row (i + 1) + segmentMass (height row i) (height row (i + 1)) t ≤
      chord (mass row i) (mass row (i + 1)) t := by
  have hc := cast_cell h
  have hl := segment_chord hc.1 ht ht'
  rw [hc.2]
  unfold chord at *
  nlinarith only [hl]

private theorem cast_node {source target : Array (ℕ × ℕ)} {j i k : ℕ}
    (h : area source j ≤ 2 * k * entry target i) :
    mass source j ≤ ((k : ℝ) / 64) * height target i := by
  have hr : (area source j : ℝ) ≤ 2 * k * entry target i := by exact_mod_cast h
  unfold mass height
  rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 128) scale_pos)]
  nlinarith only [hr, show ((k : ℝ) / 64) * (entry target i / (scale : ℝ)) *
      (128 * scale) = 2 * k * entry target i by field_simp [scale_pos.ne']; ring]

/-- The lower-price comparison on every real cell below the tail. -/
theorem lower_interpolated {s : ℝ} (hs : 2 ≤ s) (hs' : s < 8) :
    lowerBudget s ≤ s * E s := by
  let x := 64 * s - 128
  let i := ⌊x⌋₊
  let t := x - (i : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hi : i < 384 := (Nat.floor_lt hx).mpr (by dsimp [x]; linarith)
  have hi' : i + 1 < 385 := by omega
  have ht : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hx)
  have ht' : t ≤ 1 := by dsimp [t, i]; linarith [Nat.lt_floor_add_one x]
  have hO := upper_cells ⟨i, by omega⟩
  have hE := lower_cells ⟨i, hi⟩
  have hleft := cast_node (lower_nodes ⟨i, by omega⟩)
  have hright := cast_node (lower_nodes ⟨i + 1, hi'⟩)
  have hlevel : s = chord (((128 + i : ℕ) : ℝ) / 64)
      (((128 + (i + 1) : ℕ) : ℝ) / 64) t := by
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, chord, t, x]
    ring
  have harg : max 0 (64 * (s - 1) - ((64 : ℕ) : ℝ)) = x := by
    push_cast
    rw [show 64 * (s - 1) - (64 : ℝ) = x by dsimp [x]; ring, max_eq_right hx]
  have harg' : max 0 (64 * s - ((128 : ℕ) : ℝ)) = x := by
    push_cast
    exact max_eq_right hx
  unfold lowerBudget E gridMass gridProfile
  rw [ite_eq_right (by linarith : ¬ 8 ≤ s - 1), ite_eq_right (not_le.mpr hs'), harg, harg']
  change mass upperGrid (i + 1) +
    segmentMass (height upperGrid i) (height upperGrid (i + 1)) t ≤
      s * chord (height lowerGrid i) (height lowerGrid (i + 1)) t
  rw [hlevel]
  exact (cell_mass_le hO ht ht').trans
    (cell_price (cast_cell hE).1 (by push_cast; linarith) ht ht' hleft hright)

/-- The long upper-price comparison on every real cell below the tail. -/
theorem upper_interpolated {s : ℝ} (hs : 3 < s) (hs' : s < 8) :
    upperBudget s ≤ s * O s := by
  let x := 64 * s - 192
  let i := ⌊x⌋₊
  let t := x - (i : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hi : i < 320 := (Nat.floor_lt hx).mpr (by dsimp [x]; linarith)
  have ht : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hx)
  have ht' : t ≤ 1 := by dsimp [t, i]; linarith [Nat.lt_floor_add_one x]
  have hE := lower_cells ⟨i, by omega⟩
  have hO := upper_cells ⟨i + 128, by omega⟩
  have hleft := cast_node (upper_nodes ⟨i, by omega⟩)
  have hright := cast_node (upper_nodes ⟨i + 1, by omega⟩)
  have hlevel : s = chord (((192 + i : ℕ) : ℝ) / 64)
      (((192 + (i + 1) : ℕ) : ℝ) / 64) t := by
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, chord, t, x]
    ring
  have harg : max 0 (64 * (s - 1) - ((128 : ℕ) : ℝ)) = x := by
    push_cast
    rw [show 64 * (s - 1) - (128 : ℝ) = x by dsimp [x]; ring, max_eq_right hx]
  have harg' : max 0 (64 * s - ((64 : ℕ) : ℝ)) = x + (128 : ℕ) := by
    push_cast
    rw [max_eq_right (by dsimp [x] at hx; linarith)]
    dsimp [x]
    ring
  unfold upperBudget O gridMass gridProfile
  rw [ite_eq_right (not_le.mpr hs), ite_eq_right (by linarith : ¬ 8 ≤ s - 1),
    ite_eq_right (not_le.mpr hs'), harg, harg']
  dsimp only
  rw [Nat.floor_add_natCast hx]
  have htEq : x + (128 : ℕ) - ((i + 128 : ℕ) : ℝ) = t := by
    simp only [Nat.cast_add, t]
    ring
  rw [htEq, show i + 128 + 1 = i + 1 + 128 by omega, hlevel]
  exact (cell_mass_le hE ht ht').trans
    (cell_price (by simpa [Nat.add_right_comm] using (cast_cell hO).1)
      (by push_cast; linarith) ht ht' hleft hright)

end Legendre.P2.Tree

namespace Legendre.P2.Tree

private theorem cast_short {i : ℕ} (h : 192 * (entry upperGrid 128 + scale) ≤
    (64 + i) * (entry upperGrid i + scale)) :
    3 * (1 + height upperGrid 128) ≤ (((64 + i : ℕ) : ℝ) / 64) *
      (1 + height upperGrid i) := by
  have hr : (192 : ℝ) * (entry upperGrid 128 + scale) ≤
      (64 + (i : ℝ)) * (entry upperGrid i + scale) := by exact_mod_cast h
  unfold height
  push_cast
  apply (mul_le_mul_iff_left₀ scale_pos).mp
  convert (div_le_div_of_nonneg_right hr (by norm_num : 0 ≤ (64 : ℝ))) using 1 <;>
    field_simp [scale_pos.ne'] <;> ring

private theorem lower_start_mass :
    gridMass lowerGrid 128 384 2 = mass lowerGrid 0 := by
  have h := (cast_cell (lower_cells ⟨0, by decide⟩)).2
  norm_num [gridMass, segmentMass, chord, Nat.floor_zero]
  simpa [add_comm] using h.symm

/-- The exact short upper rule is at most the checked upper polygon. -/
theorem short_upper_enclosure {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 3) :
    3 * (1 + height upperGrid 128) - s ≤ s * O s := by
  rcases hs'.eq_or_lt with rfl | hs'
  · have hf : ⌊(128 : ℝ)⌋₊ = 128 := by exact Nat.floor_natCast (R := ℝ) 128
    norm_num [O, gridProfile, chord, hf]
    nlinarith only []
  let x := 64 * s - 64
  let i := ⌊x⌋₊
  let t := x - (i : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hi : i < 128 := (Nat.floor_lt hx).mpr (by dsimp [x]; linarith)
  have ht : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hx)
  have ht' : t ≤ 1 := by dsimp [t, i]; linarith [Nat.lt_floor_add_one x]
  have hlevel : s = chord (((64 + i : ℕ) : ℝ) / 64)
      (((64 + (i + 1) : ℕ) : ℝ) / 64) t := by
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, chord, t, x]
    ring
  unfold O gridProfile
  rw [ite_eq_right (by linarith : ¬ 8 ≤ s), max_eq_right (show 0 ≤ 64 * s - ↑(64 : ℕ) by
    exact hx)]
  change _ ≤ s * chord (height upperGrid i) (height upperGrid (i + 1)) t
  rw [hlevel]
  exact short_cell_price (cast_cell (upper_cells ⟨i, by omega⟩)).1
    (by push_cast; linarith) ht ht'
    (cast_short (short_upper_nodes ⟨i, by omega⟩))
    (cast_short (short_upper_nodes ⟨i + 1, by omega⟩))

/-- The short upper branch has a separate, sharper budget. -/
theorem short_upper_budget {s : ℝ} (hs : s ≤ 3) :
    upperBudget s ≤ 3 * (1 + height upperGrid 128) - s := by
  rw [upperBudget, ite_eq_left hs, lower_start_mass]
  have h := cast_node (upper_nodes ⟨0, by decide⟩)
  change mass lowerGrid 0 ≤ ((192 : ℕ) : ℝ) / 64 * height upperGrid 128 at h
  norm_num at h
  linarith

private theorem height_tail_mass (row : Array (ℕ × ℕ)) (last : ℕ)
    (h : area row last = 256 * entry row last) :
    mass row last = 2 * height row last := by
  have hr : (area row last : ℝ) = 256 * entry row last := by exact_mod_cast h
  unfold mass height
  rw [hr]
  ring

private theorem height_tail_cross {r t : Array (ℕ × ℕ)} {i j : ℕ}
    (h : 4 * entry r i ≤ 9 * entry t j) :
    4 * height r i ≤ 9 * height t j := by
  have hr : (4 : ℝ) * entry r i ≤ 9 * entry t j := by exact_mod_cast h
  simpa only [height, ← mul_div_assoc] using div_le_div_of_nonneg_right hr scale_pos.le

private theorem area_antitone {row : Array (ℕ × ℕ)} {limit : ℕ}
    (hcell : ∀ i < limit, entry row (i + 1) ≤ entry row i ∧
      area row i = entry row i + entry row (i + 1) + area row (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ limit) : mass row j ≤ mass row i := by
  have hnat : area row j ≤ area row i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have h := (hcell k (by omega)).2
      exact (by omega : area row (k + 1) ≤ area row k).trans (ih (by omega))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)

private theorem price_tail {r row : Array (ℕ × ℕ)} {first last target : ℕ}
    (hlen : first + last = 512) (hfirst : first ≤ 448)
    (hcell : ∀ i < last, entry row (i + 1) ≤ entry row i ∧
      area row i = entry row i + entry row (i + 1) + area row (i + 1))
    (hstart : mass row (448 - first) ≤ 8 * height r target)
    (hcross : 4 * height row last ≤ 9 * height r target)
    {s : ℝ} (hs : 8 ≤ s) :
    gridMass row first last (s - 1) ≤ s * (height r target / (2 : ℝ)^⌊s - 8⌋₊) := by
  by_cases hs' : s < 9
  · have hf : ⌊s - 8⌋₊ = 0 := by
      have hx : 0 ≤ s - 8 := by linarith
      exact Nat.lt_one_iff.mp ((Nat.floor_lt_one hx).mpr (by linarith))
    rw [hf, pow_zero, div_one, gridMass, ite_eq_right (by linarith : ¬ 8 ≤ s - 1)]
    let x := 64 * (s - 1) - (first : ℝ)
    have hfn : (first : ℝ) ≤ 448 := by exact_mod_cast hfirst
    have hx : 0 ≤ x := by dsimp [x]; linarith
    rw [max_eq_right hx]
    let i := ⌊x⌋₊
    let t := x - (i : ℝ)
    have hi₀ : 448 - first ≤ i := Nat.le_floor (show ((448 - first : ℕ) : ℝ) ≤ x by
      rw [Nat.cast_sub hfirst]
      dsimp [x]
      norm_num
      linarith)
    have hcast : (first : ℝ) + last = 512 := by exact_mod_cast hlen
    have hi : i < last := (Nat.floor_lt hx).mpr (by dsimp [x]; linarith)
    change mass row (i + 1) + segmentMass (height row i) (height row (i + 1)) t ≤
      s * height r target
    have ht : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hx)
    have ht' : t ≤ 1 := by dsimp [t, i]; linarith [Nat.lt_floor_add_one x]
    have ha := area_antitone hcell hi₀ hi.le
    have hb := area_antitone hcell (Nat.le_succ i) (by omega)
    have hc := cell_mass_le (hcell i hi) ht ht'
    have hm : chord (mass row i) (mass row (i + 1)) t ≤ mass row i := by
      unfold chord
      nlinarith only [mul_nonneg ht (sub_nonneg.mpr hb)]
    exact hc.trans (hm.trans (ha.trans (hstart.trans
      (mul_le_mul_of_nonneg_right hs (height_nonneg r target)))))
  · have hs'' : 9 ≤ s := le_of_not_gt hs'
    have hx : 0 ≤ s - 9 := by linarith
    let k := ⌊s - 9⌋₊
    have hk : ⌊s - 8⌋₊ = k + 1 := by
      rw [show s - 8 = s - 9 + (1 : ℕ) by push_cast; ring, Nat.floor_add_natCast hx]
    rw [gridMass, ite_eq_left (by linarith : 8 ≤ s - 1), hk]
    have hk' : ⌊s - 1 - 8⌋₊ = k := by congr 1; ring
    rw [hk']
    change (2 - (s - 1 - 8 - (k : ℝ))) * (height row last / (2 : ℝ)^k) ≤ _
    have hh : s - 1 - 8 - (k : ℝ) ≥ 0 := by linarith [Nat.floor_le hx]
    calc
      _ ≤ 2 * (height row last / (2 : ℝ)^k) :=
        mul_le_mul_of_nonneg_right (by linarith) (by unfold height; positivity)
      _ = 4 * height row last / (2 : ℝ)^(k + 1) := by rw [pow_succ, ← div_div]; ring
      _ ≤ s * (height r target / (2 : ℝ)^(k + 1)) :=
        tail_price (height_nonneg r target) hcross hs'' _

theorem lower_profile_price {s : ℝ} (hs : 2 ≤ s) : lowerBudget s ≤ s * E s := by
  by_cases h : s < 8
  · exact lower_interpolated hs h
  · rw [lowerBudget, E, gridProfile, ite_eq_left (le_of_not_gt h)]
    apply price_tail (first := 64) (by decide) (by decide) _ _ _ (le_of_not_gt h)
    · exact fun i hi => upper_cells ⟨i, hi⟩
    · have hn := cast_node (lower_nodes ⟨384, by decide⟩)
      norm_num at hn ⊢
      exact hn
    · exact height_tail_cross ends.2.2.2.2

theorem upper_profile_price {s : ℝ} (hs : 1 ≤ s) : upperBudget s ≤ s * O s := by
  by_cases h₃ : s ≤ 3
  · exact (short_upper_budget h₃).trans (short_upper_enclosure hs h₃)
  by_cases h : s < 8
  · exact upper_interpolated (lt_of_not_ge h₃) h
  · rw [upperBudget, ite_eq_right h₃, O, gridProfile, ite_eq_left (le_of_not_gt h)]
    apply price_tail (first := 128) (by decide) (by decide) _ _ _ (le_of_not_gt h)
    · exact fun i hi => lower_cells ⟨i, hi⟩
    · have hn := cast_node (upper_nodes ⟨320, by decide⟩)
      norm_num at hn ⊢
      exact hn
    · exact height_tail_cross ends.2.2.2.1

end Legendre.P2.Tree

namespace Legendre.P2.Tree

/-- Gluing rule for consecutive linear cells with downward jumps allowed at
the knots. Heights are specified on either side of a knot. -/
private theorem cell_chain (a b M : ℕ → ℝ) (w : ℝ) (hw : 0 ≤ w)
    {i j : ℕ} (hij : i ≤ j)
    (hcell : ∀ k < j, b k ≤ a k ∧ a (k + 1) ≤ b k ∧
      M k = M (k + 1) + w * (a k + b k) / 2) :
    a j ≤ a i ∧ w * (j - (i : ℝ)) * a j ≤ M i - M j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hc := hcell k (Nat.lt_succ_self k)
    have hk' : ∀ n < k, b n ≤ a n ∧ a (n + 1) ≤ b n ∧
        M n = M (n + 1) + w * (a n + b n) / 2 :=
      fun n hn => hcell n (Nat.lt_succ_of_lt hn)
    have hki := ih hk'
    have ha := hc.2.1.trans hc.1
    refine ⟨ha.trans hki.1, ?_⟩
    push_cast
    have hn : (i : ℝ) ≤ k := by exact_mod_cast hk
    have h₁ := mul_le_mul_of_nonneg_left ha (mul_nonneg hw (sub_nonneg.mpr hn))
    have h₂ := mul_le_mul_of_nonneg_left (le_trans hc.2.1 hc.1) hw
    have h₃ := mul_le_mul_of_nonneg_left hc.2.1 hw
    nlinarith only [hki.2, hc.2.2, h₁, h₂, h₃]

private noncomputable def withinMass (a b w t : ℝ) : ℝ :=
  w * (1 - t) * (chord a b t + b) / 2

private theorem withinMass_diff {a b w x y : ℝ} (hab : b ≤ a) (hw : 0 ≤ w) (_hxy : x ≤ y) :
    w * (y - x) * chord a b y ≤ withinMass a b w x - withinMass a b w y := by
  unfold withinMass chord
  nlinarith only [mul_nonneg hw (mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (y - x)))]

private theorem chord_between {a b t : ℝ} (hab : b ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    b ≤ chord a b t ∧ chord a b t ≤ a := by
  unfold chord
  exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hab)],
    by nlinarith only [mul_nonneg ht (sub_nonneg.mpr hab)]⟩

private theorem interpolate_increment (a b M : ℕ → ℝ) {w : ℝ} (hw : 0 ≤ w)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hcell : ∀ k ≤ ⌊y⌋₊, b k ≤ a k ∧ a (k + 1) ≤ b k ∧
      M k = M (k + 1) + withinMass (a k) (b k) w 0) :
    let i := ⌊x⌋₊
    let j := ⌊y⌋₊
    let u := x - (i : ℝ)
    let v := y - (j : ℝ)
    chord (a j) (b j) v ≤ chord (a i) (b i) u ∧
    w * (y - x) * chord (a j) (b j) v ≤
      (M (i + 1) + withinMass (a i) (b i) w u) -
      (M (j + 1) + withinMass (a j) (b j) w v) := by
  dsimp only
  let i := ⌊x⌋₊
  let j := ⌊y⌋₊
  let u := x - (i : ℝ)
  let v := y - (j : ℝ)
  change chord (a j) (b j) v ≤ chord (a i) (b i) u ∧
    w * (y - x) * chord (a j) (b j) v ≤
      (M (i + 1) + withinMass (a i) (b i) w u) -
      (M (j + 1) + withinMass (a j) (b j) w v)
  have hy := hx.trans hxy
  have hij : i ≤ j := Nat.floor_mono hxy
  have hu : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le hx)
  have hu' : u ≤ 1 := by dsimp [u, i]; linarith [Nat.lt_floor_add_one x]
  have hv : 0 ≤ v := sub_nonneg.mpr (Nat.floor_le hy)
  have hv' : v ≤ 1 := by dsimp [v, j]; linarith [Nat.lt_floor_add_one y]
  have hj := hcell j le_rfl
  rcases hij.eq_or_lt with he | he
  · have huv : u ≤ v := by dsimp [u, v]; rw [he]; linarith
    have hdiff : v - u = y - x := by dsimp [u, v]; rw [he]; ring
    rw [he]
    have hm := withinMass_diff hj.1 hw huv
    rw [hdiff] at hm
    exact ⟨chord_antitone hj.1 huv, by linarith only [hm]⟩
  · have hi := hcell i he.le
    have hchain := cell_chain a b M w hw (Nat.succ_le_of_lt he) (fun k hk => by
      have hc := hcell k hk.le
      simpa [withinMass, chord] using hc)
    have hs₁ := chord_between hi.1 hu hu'
    have hs₂ := chord_between hj.1 hv hv'
    have hb := hs₂.2.trans (hchain.1.trans hi.2.1)
    refine ⟨hb.trans hs₁.1, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_left hb (mul_nonneg hw (sub_nonneg.mpr hu'))
    have h₂ := withinMass_diff hi.1 hw hu'
    rw [show chord (a i) (b i) 1 = b i by simp [chord],
      show withinMass (a i) (b i) w 1 = 0 by simp [withinMass], sub_zero] at h₂
    have hij' : ((i + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast he
    have h₃ := mul_le_mul_of_nonneg_left hs₂.2 (mul_nonneg hw (sub_nonneg.mpr hij'))
    have h₄ := withinMass_diff hj.1 hw hv
    rw [sub_zero] at h₄
    have hdiff : y - x = (1 - u) + (j - ((i + 1 : ℕ) : ℝ)) + v := by
      simp only [u, v, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff]
    nlinarith only [h₁, h₂, hchain.2, h₃, h₄, hj.2.2]

end Legendre.P2.Tree

namespace Legendre.P2.Tree

private theorem grid_interval {row : Array (ℕ × ℕ)} {first last : ℕ}
    (hlen : first + last = 512)
    (hcell : ∀ i < last, entry row (i + 1) ≤ entry row i ∧
      area row i = entry row i + entry row (i + 1) + area row (i + 1))
    (hend : area row last = 256 * entry row last)
    {s t : ℝ} (hs : (first : ℝ) / 64 ≤ s) (hst : s ≤ t) (ht : t ≤ 8) :
    gridProfile row first last t ≤ gridProfile row first last s ∧
    (t - s) * gridProfile row first last t ≤
      gridMass row first last s - gridMass row first last t := by
  let a : ℕ → ℝ := fun i => height row (min i last)
  let M : ℕ → ℝ := fun i =>
    if i ≤ last then mass row i else mass row last - height row last / 64
  let X := fun z : ℝ => 64 * z - (first : ℝ)
  have hcast : (first : ℝ) + last = 512 := by exact_mod_cast hlen
  have hformat (z : ℝ) (hz : (first : ℝ) / 64 ≤ z) (hz' : z ≤ 8) :
      let i := ⌊X z⌋₊
      let u := X z - (i : ℝ)
      gridProfile row first last z = chord (a i) (a (i + 1)) u ∧
      gridMass row first last z = M (i + 1) + withinMass (a i) (a (i + 1)) (1 / 64) u := by
    dsimp only
    rcases hz'.eq_or_lt with rfl | hz'
    · have he : X 8 = (last : ℝ) := by dsimp [X]; linarith
      rw [he, Nat.floor_natCast, sub_self]
      simp [gridProfile, gridMass, a, M, withinMass, chord, height_tail_mass _ _ hend]
      ring
    · have hX : 0 ≤ X z := by dsimp [X]; linarith
      have hi : ⌊X z⌋₊ < last := (Nat.floor_lt hX).mpr (by dsimp [X]; linarith)
      simp only [gridProfile, gridMass, ite_eq_right (not_le.mpr hz'), X] at *
      rw [max_eq_right hX]
      dsimp only [a, M]
      rw [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi), ite_eq_left (Nat.succ_le_of_lt hi)]
      exact ⟨rfl, by unfold segmentMass withinMass; ring⟩
  have hX : 0 ≤ X s := by dsimp [X]; linarith
  have hXY : X s ≤ X t := by dsimp [X]; linarith
  have hi : ⌊X t⌋₊ ≤ last := by
    have hh : X t ≤ (last : ℝ) := by dsimp [X]; linarith
    simpa using Nat.floor_mono hh
  have h := interpolate_increment a (fun i => a (i + 1)) M (w := (1 / 64 : ℝ))
    (by norm_num) hX hXY (fun k hk => by
      have hk' := hk.trans hi
      rcases hk'.eq_or_lt with rfl | hk'
      · constructor
        · simp [a]
        · constructor
          · exact le_rfl
          · simp [M, a, withinMass, chord]
            ring
      · have hc := cast_cell (hcell k hk')
        simp only [a, min_eq_left hk'.le, min_eq_left (Nat.succ_le_of_lt hk'),
          M, ite_eq_left hk'.le, ite_eq_left (Nat.succ_le_of_lt hk'), withinMass, chord]
        refine ⟨hc.1, le_rfl, ?_⟩
        rw [hc.2]
        ring)
  dsimp only at h
  rw [← (hformat t (hs.trans hst) ht).1, ← (hformat s hs (hst.trans ht)).1,
    ← (hformat s hs (hst.trans ht)).2, ← (hformat t (hs.trans hst) ht).2] at h
  simpa only [show (1 / 64 : ℝ) * (X t - X s) = t - s by dsimp [X]; ring] using h

private theorem tail_interval (row : Array (ℕ × ℕ)) (first last : ℕ)
    {s t : ℝ} (hs : 8 ≤ s) (hst : s ≤ t) :
    gridProfile row first last t ≤ gridProfile row first last s ∧
    (t - s) * gridProfile row first last t ≤
      gridMass row first last s - gridMass row first last t := by
  let a := fun i : ℕ => height row last / (2 : ℝ)^i
  have hhalf (i : ℕ) : a (i + 1) = a i / 2 := by
    dsimp [a]
    rw [pow_succ, div_div]
  have ha (i : ℕ) : 0 ≤ a i := by dsimp [a, height]; positivity
  have h := interpolate_increment a a (fun i => 2 * a i) (w := (1 : ℝ)) zero_le_one
    (show 0 ≤ s - 8 by linarith) (show s - 8 ≤ t - 8 by linarith) fun i _ => by
      refine ⟨le_rfl, ?_, ?_⟩
      · rw [hhalf]
        linarith [ha i]
      · simp only [withinMass, chord, hhalf]
        ring
  have hformat (z : ℝ) (hz : 8 ≤ z) :
      let i := ⌊z - 8⌋₊
      let u := z - 8 - (i : ℝ)
      gridProfile row first last z = chord (a i) (a i) u ∧
      gridMass row first last z = 2 * a (i + 1) + withinMass (a i) (a i) 1 u := by
    dsimp only
    rw [gridProfile, gridMass, ite_eq_left hz, ite_eq_left hz, hhalf, withinMass, chord]
    change a ⌊z - 8⌋₊ = _ ∧ (2 - _) * a ⌊z - 8⌋₊ = _
    constructor <;> ring
  dsimp only at h
  rw [← (hformat t (hs.trans hst)).1, ← (hformat s hs).1,
    ← (hformat s hs).2, ← (hformat t (hs.trans hst)).2] at h
  simpa only [one_mul, show t - 8 - (s - 8) = t - s by ring] using h

private theorem profile_interval {row : Array (ℕ × ℕ)} {first last : ℕ}
    (hlen : first + last = 512)
    (hcell : ∀ i < last, entry row (i + 1) ≤ entry row i ∧
      area row i = entry row i + entry row (i + 1) + area row (i + 1))
    (hend : area row last = 256 * entry row last)
    {s t : ℝ} (hs : (first : ℝ) / 64 ≤ s) (hst : s ≤ t) :
    gridProfile row first last t ≤ gridProfile row first last s ∧
    (t - s) * gridProfile row first last t ≤
      gridMass row first last s - gridMass row first last t := by
  by_cases ht : t ≤ 8
  · exact grid_interval hlen hcell hend hs hst ht
  by_cases hs' : 8 ≤ s
  · exact tail_interval row first last hs' hst
  have h₁ := grid_interval hlen hcell hend hs (le_of_not_ge hs') le_rfl
  have h₂ := tail_interval row first last le_rfl (le_of_not_ge ht)
  have h₃ := mul_le_mul_of_nonneg_left h₂.1 (sub_nonneg.mpr (le_of_not_ge hs'))
  exact ⟨h₂.1.trans h₁.1, by nlinarith only [h₁.2, h₂.2, h₃]⟩

theorem lower_profile_interval {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    E t ≤ E s ∧ (t - s) * E t ≤ gridMass lowerGrid 128 384 s - gridMass lowerGrid 128 384 t := by
  have h := profile_interval (row := lowerGrid) (first := 128) (last := 384)
    (by decide) (fun i hi => lower_cells ⟨i, hi⟩) ends.2.1 (by norm_num; exact hs) hst
  exact h

theorem upper_profile_interval {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    O t ≤ O s ∧ (t - s) * O t ≤ lowerBudget (s + 1) - lowerBudget (t + 1) := by
  have h := profile_interval (row := upperGrid) (first := 64) (last := 448)
    (by decide) (fun i hi => upper_cells ⟨i, hi⟩) ends.2.2.1 (by norm_num; exact hs) hst
  simpa [O, lowerBudget] using h

end Legendre.P2.Tree

namespace Legendre.P2.Tree

theorem grid_nonneg (row : Array (ℕ × ℕ)) (first last : ℕ) (s : ℝ) :
    0 ≤ gridProfile row first last s ∧ 0 ≤ gridMass row first last s := by
  unfold gridProfile gridMass
  by_cases h : 8 ≤ s
  · rw [ite_eq_left h, ite_eq_left h]
    have ht := Nat.lt_floor_add_one (s - 8)
    exact ⟨div_nonneg (height_nonneg _ _) (by positivity), mul_nonneg
      (by linarith) (div_nonneg (height_nonneg _ _) (by positivity))⟩
  · rw [ite_eq_right h, ite_eq_right h]
    let x := max 0 (64 * s - (first : ℝ))
    let i := ⌊x⌋₊
    let t := x - (i : ℝ)
    have hx : 0 ≤ x := le_max_left _ _
    have ht : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hx)
    have ht' : 0 ≤ 1 - t := by dsimp [t, i]; linarith [Nat.lt_floor_add_one x]
    have hc : 0 ≤ chord (height row i) (height row (i + 1)) t :=
      add_nonneg (mul_nonneg ht' (height_nonneg _ _)) (mul_nonneg ht (height_nonneg _ _))
    exact ⟨hc, add_nonneg (by unfold mass; positivity)
      (div_nonneg (mul_nonneg ht' (add_nonneg hc (height_nonneg _ _))) (by norm_num))⟩

end Legendre.P2.Tree
