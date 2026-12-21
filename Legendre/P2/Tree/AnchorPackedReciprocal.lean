import Legendre.P2.Tree.AnchorPackedMoments
import Legendre.P2.Tree.AnchorReciprocalCell

/-!
# Packed reciprocal receipts

A cell of `w` odd positions after an even `x` contributes
`∑ 1/(x+u)` over its primes `x + u`. With `n` primes and `S = ∑ u`, the
tangent and secant of `1/t` give `(n x - S)/x²` and `(n (x+2w) - S)/(x (x+2w))`
as lower and upper bounds. The block checker reads `n` and `S` from the packed
sieve, carries rounded bounds on the scaled inclusive sum, and runs the
existing cell check on every cell.
-/

namespace Legendre.P2.Tree.Anchor
open Finset Real

/-- Lower and upper bounds on the scaled inclusive reciprocal prime sum at `a`. -/
def PackedState (a lo hi : ℕ) : Prop :=
  (lo : ℝ) ≤ (reciprocalScale : ℝ) * primeH (a : ℝ) ∧
    (reciprocalScale : ℝ) * primeH (a : ℝ) ≤ (hi : ℝ)

private theorem primeH_succ (n : ℕ) :
    primeH ((n+1 : ℕ) : ℝ) =
      primeH (n : ℝ) + if (n+1).Prime then ((n+1 : ℕ) : ℝ)⁻¹ else 0 := by
  simp only [primeH, Nat.floor_natCast, primesLE]
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [sum_insert (by simp)]
    ring
  · ring

/-- The primes in `(x, x + 2 w]` are the odd ones, for even `x ≥ 2`. -/
theorem primeH_cell {x : ℕ} (hx : x % 2 = 0) (hx2 : 2 ≤ x) : ∀ w : ℕ,
    primeH ((x + 2*w : ℕ) : ℝ) = primeH (x : ℝ) +
      ∑ i ∈ range w, if (x + 1 + 2*i).Prime then ((x + 1 + 2*i : ℕ) : ℝ)⁻¹ else 0
  | 0 => by simp
  | w+1 => by
    have hev : ¬ (x + 2*w + 1 + 1).Prime := by
      intro hp
      have := hp.eq_one_or_self_of_dvd 2 ⟨x/2 + w + 1, by omega⟩
      omega
    rw [sum_range_succ, ← add_assoc, ← primeH_cell hx hx2 w,
      show x + 2*(w+1) = (x + 2*w + 1) + 1 by ring, primeH_succ, primeH_succ,
      show x + 1 + 2*w = x + 2*w + 1 by ring]
    simp only [hev, ↓reduceIte, add_zero]

private theorem recip_between {x u W : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (huW : u ≤ W) :
    1/x - u/x^2 ≤ 1/(x+u) ∧ 1/(x+u) ≤ (x + W - u)/(x*(x+W)) := by
  have hxu : 0 < x + u := by linarith
  have hxW : 0 < x + W := by linarith
  constructor
  · rw [show 1/x - u/x^2 = (x-u)/x^2 by field_simp,
      div_le_div_iff₀ (by positivity) hxu]
    nlinarith [sq_nonneg u]
  · rw [div_le_div_iff₀ hxu (by positivity)]
    nlinarith [mul_nonneg hu (sub_nonneg.mpr huW)]

/-- Tangent and secant bounds for the reciprocal sum over the primes of a cell. -/
theorem cell_sum_bounds (P : ℕ → Prop) [DecidablePred P] {x : ℝ} (hx : 0 < x) (w : ℕ) :
    let N := ∑ i ∈ range w, if P i then (1 : ℝ) else 0
    let U := ∑ i ∈ range w, if P i then (1 + 2*(i : ℝ)) else 0
    (N*x - U)/x^2 ≤ ∑ i ∈ range w, (if P i then 1/(x + (1 + 2*(i : ℝ))) else 0) ∧
      (∑ i ∈ range w, if P i then 1/(x + (1 + 2*(i : ℝ))) else 0) ≤
        (N*(x + 2*w) - U)/(x*(x + 2*w)) := by
  intro N U
  have hW : 0 < x + 2*(w : ℝ) := by positivity
  have hlo : ∀ i ∈ range w, (if P i then (1 : ℝ) else 0) * (1/x) -
      (if P i then (1 + 2*(i : ℝ)) else 0) / x^2 ≤
        if P i then 1/(x + (1 + 2*(i : ℝ))) else 0 := by
    intro i _
    split_ifs
    · simpa using (recip_between hx (by positivity : (0 : ℝ) ≤ 1 + 2*(i : ℝ)) le_rfl).1
    · simp
  have hhi : ∀ i ∈ range w, (if P i then 1/(x + (1 + 2*(i : ℝ))) else 0) ≤
      (if P i then (1 : ℝ) else 0) * ((x + 2*w)/(x*(x + 2*w))) -
        (if P i then (1 + 2*(i : ℝ)) else 0) / (x*(x + 2*w)) := by
    intro i hi
    have hiw : (i : ℝ) + 1 ≤ w := by exact_mod_cast mem_range.mp hi
    split_ifs
    · have h := (recip_between hx (by positivity : (0 : ℝ) ≤ 1 + 2*(i : ℝ))
        (show 1 + 2*(i : ℝ) ≤ 2*w by linarith)).2
      rw [show (x + 2*w - (1 + 2*(i : ℝ)))/(x*(x+2*w)) =
        1 * ((x + 2*w)/(x*(x + 2*w))) - (1 + 2*(i : ℝ))/(x*(x + 2*w)) by ring] at h
      exact h
    · simp
  constructor
  · calc (N*x - U)/x^2 = N * (1/x) - U/x^2 := by field_simp
      _ = ∑ i ∈ range w, ((if P i then (1 : ℝ) else 0) * (1/x) -
            (if P i then (1 + 2*(i : ℝ)) else 0) / x^2) := by
        rw [sum_sub_distrib, ← sum_mul, ← sum_div]
      _ ≤ _ := sum_le_sum hlo
  · calc _ ≤ ∑ i ∈ range w, ((if P i then (1 : ℝ) else 0) * ((x + 2*w)/(x*(x + 2*w))) -
            (if P i then (1 + 2*(i : ℝ)) else 0) / (x*(x + 2*w))) := sum_le_sum hhi
      _ = N * ((x + 2*w)/(x*(x + 2*w))) - U/(x*(x + 2*w)) := by
        rw [sum_sub_distrib, ← sum_mul, ← sum_div]
      _ = _ := by field_simp

/-- The rounded bounds of one cell, from its prime count `n` and index sum `J`. -/
def cellLower (x n J : ℕ) : ℕ := reciprocalScale * (n*x - (n + 2*J)) / (x*x)

def cellUpper (x w n J : ℕ) : ℕ :=
  (reciprocalScale * (n*(x + 2*w) - (n + 2*J)) + (x*(x + 2*w) - 1)) / (x*(x + 2*w))

theorem packedCell_step {x w lo hi n J : ℕ} (hx : x % 2 = 0) (hx2 : 2 ≤ x)
    (hn : n = ∑ i ∈ range w, if (x + 1 + 2*i).Prime then 1 else 0)
    (hJ : J = ∑ i ∈ range w, if (x + 1 + 2*i).Prime then i else 0)
    (hS : n + 2*J ≤ n*x) (hs : PackedState x lo hi) :
    PackedState (x + 2*w) (lo + cellLower x n J) (hi + cellUpper x w n J) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hQ : (0 : ℝ) ≤ reciprocalScale := by positivity
  obtain ⟨hlo, hhi⟩ := cell_sum_bounds (fun i => (x + 1 + 2*i).Prime) hxR w
  have hNR : (n : ℝ) = ∑ i ∈ range w, if (x + 1 + 2*i).Prime then (1 : ℝ) else 0 := by
    rw [hn]; push_cast; rfl
  have hUR : ((n + 2*J : ℕ) : ℝ) =
      ∑ i ∈ range w, if (x + 1 + 2*i).Prime then (1 + 2*(i : ℝ)) else 0 := by
    rw [hn, hJ]
    push_cast
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  have hsum : ∑ i ∈ range w, (if (x + 1 + 2*i).Prime then ((x + 1 + 2*i : ℕ) : ℝ)⁻¹ else 0) =
      ∑ i ∈ range w, if (x + 1 + 2*i).Prime then 1/((x : ℝ) + (1 + 2*(i : ℝ))) else 0 := by
    apply sum_congr rfl
    intro i _
    split_ifs
    · push_cast; rw [one_div]; ring_nf
    · rfl
  rw [← hNR, ← hUR, ← hsum] at hlo hhi
  have hH := primeH_cell hx hx2 w
  have hxW : 0 < x*(x + 2*w) := Nat.mul_pos (by omega) (by omega)
  have hlowR : ((cellLower x n J : ℕ) : ℝ) ≤
      (reciprocalScale : ℝ) * (((n : ℝ)*x - ((n + 2*J : ℕ) : ℝ))/(x : ℝ)^2) := by
    unfold cellLower
    refine (Nat.cast_div_le).trans ?_
    rw [Nat.cast_mul, Nat.cast_sub hS, Nat.cast_mul, Nat.cast_mul]
    apply le_of_eq
    ring
  have hupR : (reciprocalScale : ℝ) * (((n : ℝ)*(x + 2*w) - ((n + 2*J : ℕ) : ℝ)) /
      ((x : ℝ)*(x + 2*w))) ≤ ((cellUpper x w n J : ℕ) : ℝ) := by
    unfold cellUpper
    refine le_trans (le_of_eq ?_) (round_up _ _ hxW)
    have hS' : n + 2*J ≤ n*(x + 2*w) := hS.trans (Nat.mul_le_mul_left n (by omega))
    rw [Nat.cast_mul, Nat.cast_sub hS', Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
    push_cast
    ring
  unfold PackedState at hs ⊢
  rw [hH, mul_add]
  push_cast at hlo hhi hlowR hupR ⊢
  have hl := mul_le_mul_of_nonneg_left hlo hQ
  have hh := mul_le_mul_of_nonneg_left hhi hQ
  constructor
  · linarith [hs.1, hlowR]
  · linarith [hs.2, hupR]

/-- Bits `s, …, s + w - 1` of `B`, moved down to `0, …, w - 1`. -/
def cellBits (B s w : ℕ) : ℕ := (B >>> s) &&& (2^w - 1)

/-- Run the cells `ws` of a sieved block `B` from bit `s` at the even
position `x`, carrying the state bounds `lo` and `hi`. -/
def packedRun (k j cap B : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ × Bool
  | _, _, lo, hi, [] => (lo, hi, true)
  | s, x, lo, hi, w :: ws =>
    let mom := planeMoments (cellBits B s w) ((w + 31) / 32) 32
    let hi' := hi + cellUpper x w mom.1 mom.2
    let rest := packedRun k j cap B (s + w) (x + 2*w) (lo + cellLower x mom.1 mom.2) hi' ws
    (rest.1, rest.2.1,
      decide (mom.1 + 2*mom.2 ≤ mom.1*x) && decide ((w + 31) / 32 ≤ 65536) &&
        reciprocalCellCheck k j x (x + 2*w) lo hi' cap && rest.2.2)

/-- The outgoing state and the strict-endpoint bound across a run of cells. -/
def PackedBlock (a c lo hi lo' hi' cap : ℕ) : Prop :=
  PackedState a lo hi → PackedState c lo' hi' ∧
    ∀ z : ℝ, (a : ℝ) < z → z ≤ (c : ℝ) + 1 →
      |centeredReciprocal z| ≤ ((cap : ℝ)/100) / Real.log z^3

theorem PackedBlock.append {a b c f g f' g' f'' g'' cap : ℕ}
    (left : PackedBlock a b f g f' g' cap) (right : PackedBlock b c f' g' f'' g'' cap) :
    PackedBlock a c f g f'' g'' cap := by
  intro hs
  obtain ⟨hm, hl⟩ := left hs
  obtain ⟨he, hr⟩ := right hm
  refine ⟨he, fun z hz hz' => ?_⟩
  rcases le_or_gt z ((b : ℝ) + 1) with h | h
  · exact hl z hz h
  · exact hr z (by linarith only [h]) hz'

private theorem sum_range_cut {w N : ℕ} (hN : w ≤ N) (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℕ) :
    (∑ i ∈ range N, if decide (i < w ∧ P i) = true then f i else 0) =
      ∑ i ∈ range w, if P i then f i else 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [sum_range_add]
  have h0 : ∑ t ∈ range d, (if decide (w + t < w ∧ P (w + t)) = true then f (w + t) else 0) = 0 :=
    sum_eq_zero fun t _ => by simp
  rw [h0, add_zero]
  apply sum_congr rfl
  intro i hi
  have : i < w := mem_range.mp hi
  simp [this]

private theorem cell_moments {B a m s w : ℕ}
    (hB : ∀ i, B.testBit i = decide (i < m ∧ (a + 1 + 2*i).Prime)) (hsw : s + w ≤ m)
    (hL : (w + 31) / 32 ≤ 65536) :
    planeMoments (cellBits B s w) ((w + 31) / 32) 32 =
      (∑ i ∈ range w, if (a + 2*s + 1 + 2*i).Prime then 1 else 0,
       ∑ i ∈ range w, if (a + 2*s + 1 + 2*i).Prime then i else 0) := by
  have hbit : ∀ i, (cellBits B s w).testBit i = decide (i < w ∧ (a + 2*s + 1 + 2*i).Prime) := by
    intro i
    unfold cellBits
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hB]
    rw [show a + 1 + 2*(s + i) = a + 2*s + 1 + 2*i by ring]
    by_cases hi : i < w
    · simp [hi, show s + i < m by omega]
    · simp [hi]
  rw [planeMoments_spec hL]
  have hN : w ≤ 32 * ((w + 31) / 32) := by omega
  simp only [hbit]
  rw [sum_range_cut hN, sum_range_cut hN]

/-- The run checker certifies its cells, given the sieved block. -/
theorem packedRun_spec {k j cap B a m : ℕ}
    (hB : ∀ i, B.testBit i = decide (i < m ∧ (a + 1 + 2*i).Prime))
    (ha : a % 2 = 0) (ha2 : 2 ≤ a) (hka : 2^k ≤ a) :
    ∀ (ws : List ℕ) (s lo hi lo' hi' : ℕ), ws ≠ [] → s + ws.sum ≤ m →
      packedRun k j cap B s (a + 2*s) lo hi ws = (lo', hi', true) →
      PackedBlock (a + 2*s) (a + 2*(s + ws.sum)) lo hi lo' hi' cap
  | [], _, _, _, _, _, hne, _, _ => (hne rfl).elim
  | w :: ws, s, lo, hi, lo', hi', _, hsum, hrun => by
    simp only [List.sum_cons] at hsum
    simp only [packedRun, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at hrun
    obtain ⟨hlo', hhi', ⟨⟨⟨hS, hL⟩, hcell⟩, hrest⟩⟩ := hrun
    have hmom := cell_moments hB (show s + w ≤ m by omega) hL
    rw [hmom] at hS hcell hlo' hhi' hrest
    set x := a + 2*s with hx
    have hxe : x % 2 = 0 := by omega
    have hx2 : 2 ≤ x := by omega
    have hkx : 2^k ≤ x := by omega
    have hstep := fun hs : PackedState x lo hi =>
      packedCell_step hxe hx2 rfl rfl hS hs
    have hnext : a + 2*(s + w) = x + 2*w := by omega
    intro hs
    have hs' := hstep hs
    have hcellz : ∀ z : ℝ, (x : ℝ) < z → z ≤ ((x + 2*w : ℕ) : ℝ) + 1 →
        |centeredReciprocal z| ≤ ((cap : ℝ)/100) / Real.log z^3 := by
      intro z hz hz'
      refine reciprocalCellCheck_spec hkx (by omega) (by omega) hs.1 ?_ hcell hz hz'
      have h2 := hs'.2
      push_cast at h2 ⊢
      linarith [h2]
    rcases ws with _ | ⟨w', ws'⟩
    · rw [packedRun.eq_1] at hlo' hhi'
      subst hlo' hhi'
      simp only [List.sum_cons, List.sum_nil, add_zero]
      rw [hnext]
      exact ⟨hs', hcellz⟩
    · have hrec := packedRun_spec hB ha ha2 hka (w' :: ws') (s + w) _ _ lo' hi'
        (List.cons_ne_nil _ _) (by simp only [List.sum_cons] at hsum ⊢; omega)
        (by rw [hnext]; exact Prod.ext hlo' (Prod.ext hhi' hrest))
      rw [hnext] at hrec
      obtain ⟨hend, hz⟩ := hrec hs'
      refine ⟨?_, ?_⟩
      · have e : a + 2*(s + (w :: w' :: ws').sum) = a + 2*(s + w + (w' :: ws').sum) := by
          simp only [List.sum_cons]; ring
        rw [e]
        exact hend
      · intro z hz1 hz2
        rcases le_or_gt z (((x + 2*w : ℕ) : ℝ) + 1) with h | h
        · exact hcellz z hz1 h
        · refine hz z (by push_cast at h ⊢; linarith only [h]) ?_
          have e : a + 2*(s + w + (w' :: ws').sum) = a + 2*(s + (w :: w' :: ws').sum) := by
            simp only [List.sum_cons]; ring
          rw [e]
          exact hz2

/-- One block: sieve it, then run its cells. -/
theorem packedBlock_of_run {k j cap a m r lo hi lo' hi' : ℕ} {ws : List ℕ}
    (ha : a % 2 = 0) (ha2 : 2 ≤ a) (hka : 2^k ≤ a) (hra : r ≤ a)
    (hcov : a + 2*m < (r+1)^2) (hr : r + 1 ≤ 65536) (hne : ws ≠ []) (hsum : ws.sum = m)
    (h : packedRun k j cap (sieveBits a m r) 0 a lo hi ws = (lo', hi', true)) :
    PackedBlock a (a + 2*m) lo hi lo' hi' cap := by
  have hB := testBit_sieveBits ha ha2 hra hcov hr
  have := packedRun_spec hB ha ha2 hka ws 0 lo hi lo' hi' hne (by omega) (by simpa using h)
  simpa [hsum] using this

private theorem reciprocal_div_bounds {p : ℕ} (hp : 0 < p) :
    ((reciprocalScale / p : ℕ) : ℝ) ≤ (reciprocalScale : ℝ) * (p : ℝ)⁻¹ ∧
      (reciprocalScale : ℝ) * (p : ℝ)⁻¹ ≤ ((reciprocalScale / p : ℕ) : ℝ) + 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← div_eq_mul_inv]
  refine ⟨Nat.cast_div_le, (div_le_iff₀ hpR).mpr ?_⟩
  have h := Nat.lt_div_mul_add (a := reciprocalScale) hp
  have h' : reciprocalScale ≤ (reciprocalScale / p + 1) * p := by
    rw [Nat.add_mul, Nat.one_mul]
    exact h.le
  exact_mod_cast h'

private noncomputable def startReciprocal : ℕ :=
  ((Capacity.primeList 2 1025).map (fun p => reciprocalScale / p)).sum

set_option maxRecDepth 10000 in
private theorem startReciprocal_checked : startReciprocal = 2479253167652455 := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- The cached primes through 1024 start the packed chain. -/
theorem packed_start : PackedState 1024 2479253167652455 (2479253167652455 + 1025) := by
  let ps := Capacity.primeList 2 1025
  have hset : ps.toFinset = primesLE 1024 := by
    ext p
    simp only [ps, List.mem_toFinset, Capacity.mem_primeList (by decide : 1025 ≤ 65536),
      primesLE, mem_filter, mem_range]
    exact ⟨fun ⟨_, hp, hpr⟩ => ⟨hp, hpr⟩, fun ⟨hp, hpr⟩ => ⟨hpr.two_le, hp, hpr⟩⟩
  have he : (startReciprocal : ℝ) =
      ∑ p ∈ primesLE 1024, ((reciprocalScale / p : ℕ) : ℝ) := by
    unfold startReciprocal
    rw [← Nat.cast_sum, ← hset, List.sum_toFinset _ (Capacity.nodup_primeList _ _)]
  have hpos : ∀ p ∈ primesLE 1024, 0 < p := fun _ hp => (mem_filter.mp hp).2.pos
  have hlo : (∑ p ∈ primesLE 1024, ((reciprocalScale / p : ℕ) : ℝ)) ≤
      (reciprocalScale : ℝ) * ∑ p ∈ primesLE 1024, (p : ℝ)⁻¹ := by
    rw [mul_sum]
    exact sum_le_sum fun p hp => (reciprocal_div_bounds (hpos p hp)).1
  have hhi : (reciprocalScale : ℝ) * ∑ p ∈ primesLE 1024, (p : ℝ)⁻¹ ≤
      (∑ p ∈ primesLE 1024, ((reciprocalScale / p : ℕ) : ℝ)) + (primesLE 1024).card := by
    rw [mul_sum]
    calc _ ≤ ∑ p ∈ primesLE 1024, (((reciprocalScale / p : ℕ) : ℝ) + 1) :=
          sum_le_sum fun p hp => (reciprocal_div_bounds (hpos p hp)).2
      _ = _ := by simp [sum_add_distrib]
  have hcard : ((primesLE 1024).card : ℝ) ≤ 1025 := by
    have : (primesLE 1024).card ≤ 1025 := by
      simpa only [primesLE, card_range] using card_filter_le (range 1025) Nat.Prime
    exact_mod_cast this
  unfold PackedState
  rw [primeH, Nat.floor_natCast, ← startReciprocal_checked]
  push_cast
  rw [he]
  exact ⟨hlo, by linarith only [hhi, hcard]⟩

end Legendre.P2.Tree.Anchor
