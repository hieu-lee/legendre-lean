-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/H23/SieveCore.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Capacity.SieveData
import Legendre.P2.Selberg.Moment

/-! S9 §4. A capacity-indexed finite Buchstab sieve on shift-averaged intervals.

The window is S translates (a+s, b+s] of one interval of length H = b − a with
4S ≥ H. At level k the same two integer prices bound the normalized sifted
count of the multiples of d for every d with 2^k d ≤ 32H. Splitting off a
prime p uses the previous prices at k and at k − ⌈log₂ p⌉. All rounding of the
lower and upper endpoints is outward.

Upstream bounds a trapezoid-weighted mass at δ ≥ 1/5; here the initial error is
the summed floor error of `shiftRemainder` (`shiftRemainder_le`,
`shiftRemainder_le_count`), which gives the same initial prices. -/

namespace Legendre.P2.Capacity
open Finset Legendre.Rough Legendre.P2.Selberg

/-- Σ_{s<S} #{j ∈ ((a+s)/d, (b+s)/d] : no prime of ps divides j}. -/
noncomputable def shiftCount (a b S d : ℕ) (ps : List ℕ) : ℝ :=
  ∑ s ∈ range S, ((sift ps.toFinset ((a + s) / d) ((b + s) / d)).card : ℝ)

/-- The shifted count of the multiples of d, normalized by its main term S·H/d. -/
noncomputable def score (a b S d : ℕ) (ps : List ℕ) : ℝ :=
  (sieveScale : ℝ) * d / (S * (b - a : ℕ)) * shiftCount a b S d ps

/-- The prices v bound the normalized count for the prime list ps. -/
def SieveBounds (ps : List ℕ) (v : Array SieveEntry) : Prop :=
  ∀ a b S d k : ℕ, a < b → 0 < d → b - a ≤ 4 * S → k < 85 → 2 ^ k * d ≤ 32 * (b - a) →
    ((v[k]!).lo : ℝ) ≤ score a b S d ps ∧ score a b S d ps ≤ ((v[k]!).hi : ℝ)

private theorem round_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · have h := Nat.lt_mul_div_succ a hb
    exact_mod_cast (show a ≤ (a / b + 1) * b by simpa [Nat.mul_comm] using h.le)

private theorem sub_lower (a b : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h : (a : ℝ) - b ≤ x) :
    ((a - b : ℕ) : ℝ) ≤ x := by
  by_cases hba : b ≤ a
  · rwa [Nat.cast_sub hba]
  · simpa only [Nat.sub_eq_zero_of_le (by omega : a ≤ b), Nat.cast_zero] using h0

private theorem sub_upper (a b : ℕ) {x : ℝ} (h : x ≤ (a : ℝ) - b) :
    x ≤ ((a - b : ℕ) : ℝ) := by
  by_cases hba : b ≤ a
  · rwa [Nat.cast_sub hba]
  · have hab : (a : ℝ) ≤ b := by exact_mod_cast (show a ≤ b by omega)
    exact h.trans ((sub_nonpos.mpr hab).trans (Nat.cast_nonneg _))

private theorem score_nonneg (a b S d : ℕ) (ps : List ℕ) : 0 ≤ score a b S d ps :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => Nat.cast_nonneg _)

private theorem shiftCount_nil (a b S d : ℕ) :
    shiftCount a b S d [] = S * (b - a : ℕ) / d + shiftRemainder a b S d := by
  unfold shiftCount shiftRemainder
  simp only [List.toFinset_nil, sift, notMem_empty, IsEmpty.forall_iff, implies_true,
    filter_true_of_mem, Nat.card_Ioc]
  push_cast
  ring

theorem initial_bounds : SieveBounds [] sieveInit := by
  intro a b S d k hab hd hS hk hcap
  have hk' : k < sieveInit.size := by simpa [sieveInit] using hk
  rw [getElem!_pos sieveInit k hk']
  simp only [sieveInit, Array.getElem_ofFn]
  set H : ℕ := b - a with hHdef
  have hH0 : 0 < H := by omega
  have hH : (0 : ℝ) < H := by exact_mod_cast hH0
  have hS0 : 0 < S := by omega
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set R : ℝ := 32 / (2 : ℝ) ^ k
  have hpos2 : (0 : ℝ) < 2 ^ k := by positivity
  have hcapR : (2 : ℝ) ^ k * d ≤ 32 * H := by exact_mod_cast hcap
  have hdh : (d : ℝ) / H ≤ R := by
    rw [div_le_div_iff₀ hH hpos2]; linarith
  have hd4 : (d : ℝ) / (4 * S) ≤ R := by
    have : (H : ℝ) ≤ 4 * S := by exact_mod_cast hS
    exact (div_le_div_of_nonneg_left hd'.le hH this).trans hdh
  -- the normalized remainder
  set rem := shiftRemainder a b S d
  have hr1 : |rem| ≤ S := shiftRemainder_le_count a b S d hab.le
  have hr2 : |rem| ≤ (d : ℝ) / 4 := shiftRemainder_le a b S d hab.le
  have hSne : (S : ℝ) ≠ 0 := hSr.ne'
  have hHne : (H : ℝ) ≠ 0 := hH.ne'
  have hdne : (d : ℝ) ≠ 0 := hd'.ne'
  set Q : ℝ := (sieveScale : ℝ) * d / (S * H) with hQdef
  have hQ : 0 < Q := by positivity
  have hQ1 : Q * S = sieveScale * (d / H) := by rw [hQdef]; field_simp
  have hQ2 : Q * ((d : ℝ) / 4) = sieveScale * (d / H) * (d / (4 * S)) := by
    rw [hQdef]; field_simp
  have m1 : Q * |rem| ≤ sieveScale * R := by
    calc Q * |rem| ≤ Q * S := mul_le_mul_of_nonneg_left hr1 hQ.le
      _ = sieveScale * (d / H) := hQ1
      _ ≤ sieveScale * R := mul_le_mul_of_nonneg_left hdh (by positivity)
  have m2 : Q * |rem| ≤ sieveScale * R * R := by
    calc Q * |rem| ≤ Q * ((d : ℝ) / 4) := mul_le_mul_of_nonneg_left hr2 hQ.le
      _ = sieveScale * (d / H) * (d / (4 * S)) := hQ2
      _ ≤ sieveScale * R * R := mul_le_mul (mul_le_mul_of_nonneg_left hdh (by positivity)) hd4
          (by positivity) (by positivity)
  have upper1 := (round_div (sieveScale * 32) (2 ^ k) (by positivity)).2
  have upper2 := (round_div (sieveScale * 1024) (2 ^ (2 * k)) (by positivity)).2
  push_cast at upper1 upper2
  have hfirst : (sieveScale : ℝ) * R = (sieveScale : ℝ) * 32 / 2 ^ k := by
    simp only [R]; ring
  have hsecond : (sieveScale : ℝ) * R * R = (sieveScale : ℝ) * 1024 / 2 ^ (2 * k) := by
    simp only [R]; rw [two_mul, pow_add]; ring
  rw [hfirst] at m1
  rw [hsecond] at m2
  set e := min (sieveScale * 32 / 2 ^ k) (sieveScale * 1024 / 2 ^ (2 * k)) + 1
  have hE : Q * |rem| ≤ e := by
    simp only [e, Nat.cast_add, Nat.cast_one, Nat.cast_min, ← min_add_add_right]
    exact le_min (m1.trans upper1) (m2.trans upper2)
  have eqscore : score a b S d [] = sieveScale + Q * rem := by
    unfold score
    rw [shiftCount_nil a b S d, mul_add]
    congr 1
    field_simp
    exact div_self hHne
  rw [← abs_of_pos hQ, ← abs_mul] at hE
  have hpair := abs_le.mp hE
  change ((sieveScale - e : ℕ) : ℝ) ≤ score a b S d [] ∧
    score a b S d [] ≤ ((sieveScale + e : ℕ) : ℝ)
  constructor
  · apply sub_lower _ _ (score_nonneg a b S d [])
    rw [eqscore]
    linarith only [hpair.1]
  · rw [eqscore, Nat.cast_add]
    linarith only [hpair.2]

private theorem score_split (a b S d p : ℕ) (ps : List ℕ) (hps : ∀ q ∈ ps, q.Prime)
    (hp : p.Prime) (hnew : p ∉ ps) :
    score a b S d (p :: ps) = score a b S d ps - score a b S (d * p) ps / p := by
  have hP : primes ps.toFinset := fun q hq => hps q (List.mem_toFinset.mp hq)
  have hc : shiftCount a b S d (p :: ps) =
      shiftCount a b S d ps - shiftCount a b S (d * p) ps := by
    unfold shiftCount
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [List.toFinset_cons, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    exact_mod_cast sift_insert hP hp (fun h => hnew (List.mem_toFinset.mp h)) _ _
  unfold score
  rw [hc, Nat.cast_mul]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp

private theorem get_ofFn {m : ℕ} {α : Type} [Inhabited α] (f : Fin m → α) (k : ℕ) (hk : k < m) :
    (Array.ofFn f)[k]! = f ⟨k, hk⟩ := by
  have h : k < (Array.ofFn f).size := by simpa only [Array.size_ofFn] using hk
  exact (getElem!_pos (Array.ofFn f) k h).trans (Array.getElem_ofFn h)

private theorem step_get (v : Array SieveEntry) (p k : ℕ) (hk : k < 85) :
    (sieveStep v p)[k]! = sieveEntryStep v p k :=
  get_ofFn (fun (j : Fin 85) => sieveEntryStep v p j.val) k hk

private theorem prime_le_shift (p : ℕ) (hp : 0 < p) : p ≤ 2 ^ (sieveShift p) := by
  have h := Nat.lt_log2_self (n := p - 1)
  change p ≤ 2 ^ ((p - 1).log2 + 1)
  omega

private theorem next_capacity {H : ℕ} (d k p : ℕ) (hp : 0 < p)
    (hs : sieveShift p ≤ k) (hcap : 2 ^ k * d ≤ H) :
    2 ^ (k - sieveShift p) * (d * p) ≤ H := by
  have hpow := prime_le_shift p hp
  have he : 2 ^ (k - sieveShift p) * 2 ^ sieveShift p = 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  calc 2 ^ (k - sieveShift p) * (d * p) ≤ 2 ^ (k - sieveShift p) * (d * 2 ^ sieveShift p) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
    _ = (2 ^ (k - sieveShift p) * 2 ^ sieveShift p) * d := by ring
    _ ≤ H := by rw [he]; exact hcap

private theorem round_step {X Y : ℝ} (p : ℕ) (hp : 0 < p)
    (z w : SieveEntry) (base : (z.lo : ℝ) ≤ X ∧ X ≤ (z.hi : ℝ))
    (child : (w.lo : ℝ) ≤ Y ∧ Y ≤ (w.hi : ℝ)) (hnpos : 0 ≤ X - Y / p) :
    ((z.lo - (w.hi / p + 1) : ℕ) : ℝ) ≤ X - Y / p ∧ X - Y / p ≤ ((z.hi - w.lo / p : ℕ) : ℝ) := by
  have hp' := (Nat.cast_pos (α := ℝ)).mpr hp
  have small := ((round_div w.lo p hp).1).trans (div_le_div_of_nonneg_right child.1 hp'.le)
  have big := (div_le_div_of_nonneg_right child.2 hp'.le).trans (round_div w.hi p hp).2
  exact ⟨sub_lower _ _ hnpos (sub_le_sub base.1 big), sub_upper _ _ (sub_le_sub base.2 small)⟩

theorem step_bounds {ps : List ℕ} {v : Array SieveEntry} (hv : SieveBounds ps v) (p : ℕ)
    (hps : ∀ q ∈ ps, q.Prime) (hp : p.Prime) (hnew : p ∉ ps) :
    SieveBounds (p :: ps) (sieveStep v p) := by
  intro a b S d k hab hd hS hk hcap
  rw [step_get v p k hk]
  have base := hv a b S d k hab hd hS hk hcap
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hnpos := score_nonneg a b S d (p :: ps)
  rw [score_split a b S d p ps hps hp hnew] at hnpos ⊢
  by_cases hs : sieveShift p ≤ k
  · have bounds := hv a b S (d * p) (k - sieveShift p) hab (Nat.mul_pos hd hp.pos) hS
      (lt_of_le_of_lt (Nat.sub_le ..) hk) (next_capacity d k p hp.pos hs hcap)
    simpa only [sieveEntryStep, ite_eq_left hs] using
      round_step p hp.pos (v[k]!) (v[k - sieveShift p]!) base bounds hnpos
  · have h := score_nonneg a b S (d * p) ps
    simp only [sieveEntryStep, ite_eq_right hs, Nat.cast_zero]
    exact ⟨hnpos, (sub_le_self _ (div_nonneg h hp'.le)).trans base.2⟩

end Legendre.P2.Capacity
