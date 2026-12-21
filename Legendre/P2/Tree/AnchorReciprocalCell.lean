import Legendre.P2.Tree.AnchorReciprocalLog
import Legendre.P2.Tree.AnchorMertensSeed

namespace Legendre.P2.Tree.Anchor
open Finset Real

private theorem logLogLower {k j a : ℕ} (ha : 2^k ≤ a)
    (hj : 2^j * reciprocalLogScale ≤ (reciprocalLogBounds k a (2^k)).1) :
    ((reciprocalLogBounds j (reciprocalLogBounds k a (2^k)).1
      (2^j*reciprocalLogScale)).1 : ℝ) / reciprocalLogScale ≤ log (log (a : ℝ)) := by
  let L := (reciprocalLogBounds k a (2^k)).1
  have hq : 0 < reciprocalLogScale := by decide
  have hd : 0 < 2^j * reciprocalLogScale := Nat.mul_pos (by positivity) hq
  have hL : 0 < L := hd.trans_le hj
  have h := (reciprocalLogBounds_spec (k := j) hd hj).1
  have he : (2:ℝ)^j * ((L : ℝ) / ((2^j * reciprocalLogScale : ℕ) : ℝ)) =
      (L : ℝ) / (reciprocalLogScale : ℝ) := by
    push_cast
    field_simp [show (reciprocalLogScale : ℝ) ≠ 0 by positivity]
  rw [he] at h
  exact h.trans (log_le_log (by positivity) (reciprocalLog_endpoint ha).1)

private theorem logLogUpper {k j b : ℕ} (hb : 2^k ≤ b) (hb1 : 1 < b)
    (hj : 2^j * reciprocalLogScale ≤ (reciprocalLogBounds k b (2^k)).2) :
    log (log (b : ℝ)) ≤ ((reciprocalLogBounds j (reciprocalLogBounds k b (2^k)).2
      (2^j*reciprocalLogScale)).2 : ℝ) / reciprocalLogScale := by
  let U := (reciprocalLogBounds k b (2^k)).2
  have hq : (0 : ℝ) < reciprocalLogScale := by norm_num [reciprocalLogScale]
  have hd : 0 < 2^j * reciprocalLogScale := Nat.mul_pos (by positivity) (by decide)
  have hp := reciprocalLog_endpoint hb
  have h := (reciprocalLogBounds_spec (k := j) hd hj).2
  have he : (2:ℝ)^j * ((U : ℝ) / ((2^j * reciprocalLogScale : ℕ) : ℝ)) =
      (U : ℝ) / (reciprocalLogScale : ℝ) := by
    push_cast
    field_simp [hq.ne']
  rw [he] at h
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb1
  exact (log_le_log (log_pos hbR) hp.2).trans h

private theorem difference_le_nat (a b : ℕ) : (a : ℝ) - b ≤ ((a-b : ℕ) : ℝ) := by
  rcases le_or_gt b a with h | h
  · rw [Nat.cast_sub h]
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h.le
    exact (sub_nonpos.mpr h').trans (Nat.cast_nonneg _)

private theorem scaled_difference_le {a b q Q : ℕ} (hq : 0 < q) (hQ : 0 < Q) :
    (a : ℝ) / q - (b : ℝ) / Q ≤ ((a*Q-b*q : ℕ) : ℝ) / ((Q : ℝ)*q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  calc
    _ = (((a*Q : ℕ) : ℝ) - ((b*q : ℕ) : ℝ)) / ((Q : ℝ)*q) := by
      push_cast
      field_simp [hqR.ne', hQR.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (difference_le_nat _ _) (by positivity)

private theorem receipt_budget {e u cap : ℕ} (hu : 0 < (u : ℝ))
    (h : 100*e*u^3 ≤ cap*reciprocalScale*reciprocalLogScale^4) :
    (e : ℝ) / ((reciprocalScale : ℝ)*reciprocalLogScale) ≤
      ((cap : ℝ) / 100) / ((u : ℝ) / reciprocalLogScale)^3 := by
  have hq : (0 : ℝ) < reciprocalLogScale := by norm_num [reciprocalLogScale]
  have hQ : (0 : ℝ) < reciprocalScale := by norm_num [reciprocalScale]
  have hr : (100 : ℝ)*e*u^3 ≤ (cap : ℝ)*reciprocalScale*reciprocalLogScale^4 := by
    exact_mod_cast h
  have he : (0 : ℝ) < (u : ℝ) / reciprocalLogScale := div_pos hu hq
  rw [div_le_div_iff₀ (by positivity : 0 < (reciprocalScale : ℝ)*reciprocalLogScale)
    (pow_pos he _)]
  rw [div_pow]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 100 * (reciprocalLogScale : ℝ)^3 by positivity)
  convert hr using 1 <;> field_simp [hq.ne']

private theorem primes_strict_subset {z : ℝ} {a c : ℕ} (ha : (a : ℝ) < z)
    (hb : z ≤ (c : ℝ)+1) :
    primesLE a ⊆ Greaves.primesBelow z ∧ Greaves.primesBelow z ⊆ primesLE c := by
  constructor
  · intro p hp
    obtain ⟨hn, hpr⟩ := mem_filter.mp hp
    have hn' : p ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have hpn : (p : ℝ) ≤ a := by exact_mod_cast hn'
    exact Greaves.mem_primesIn.mpr ⟨hpr, Nat.cast_nonneg _, hpn.trans_lt ha⟩
  · intro p hp
    obtain ⟨hpr, _, hl⟩ := Greaves.mem_primesIn.mp hp
    have hlt : p < c+1 := by exact_mod_cast (hl.trans_le hb)
    exact mem_filter.mpr ⟨mem_range.mpr hlt, hpr⟩

/-- One receipt bounds the strict error on the real cell through c + 1. -/
theorem reciprocalCellCheck_spec {k j a c f g cap : ℕ}
    (hka : 2^k ≤ a) (hac : a ≤ c) (ha₀ : 1 < a)
    (hf : (f : ℝ) ≤ (reciprocalScale : ℝ) * primeH (a : ℝ))
    (hg : (reciprocalScale : ℝ) * primeH (c : ℝ) ≤ (g : ℝ) + (c : ℝ) + 1)
    (h : reciprocalCellCheck k j a c f g cap = true)
    {z : ℝ} (ha : (a : ℝ) < z) (hc : z ≤ (c : ℝ)+1) :
    |centeredReciprocal z| ≤ ((cap : ℝ)/100) / log z^3 := by
  simp only [reciprocalCellCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hja, hjb⟩, hlo⟩, hhi⟩ := h
  let b := c+1
  let q := reciprocalLogScale
  let Q := reciprocalScale
  let base := 2^j*q
  let left := reciprocalLogBounds k a (2^k)
  let right := reciprocalLogBounds k b (2^k)
  let lo := (reciprocalLogBounds j left.1 base).1
  let hi := (reciprocalLogBounds j right.2 base).2
  let u := right.2
  have hq : 0 < q := by decide
  have hQ : 0 < Q := by decide
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hkb : 2^k ≤ b := hka.trans (by omega)
  have hb1 : 1 < b := by omega
  have haR : (1 : ℝ) < a := by exact_mod_cast ha₀
  have hzR := haR.trans ha
  have hzL : 0 < log z := log_pos hzR
  have hzb : z ≤ (b : ℝ) := by simpa only [b, Nat.cast_add, Nat.cast_one] using hc
  have hlogza := log_le_log (zero_lt_one.trans haR) ha.le
  have hlogzb := log_le_log (zero_lt_one.trans hzR) hzb
  have hlow : (lo : ℝ) / q ≤ log (log z) :=
    (logLogLower hka hja).trans (log_le_log (log_pos haR) hlogza)
  have hhigh : log (log z) ≤ (hi : ℝ) / q :=
    (log_le_log hzL hlogzb).trans (logLogUpper hkb hb1 hjb)
  have hzU : log z ≤ (u : ℝ) / q := hlogzb.trans (reciprocalLog_endpoint hkb).2
  have hu : 0 < (u : ℝ) := by
    have h := hzL.trans_le hzU
    exact (div_pos_iff_of_pos_right hqR).mp h
  have hscale := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ (cap : ℝ)/100 by positivity)
    (pow_pos hzL 3) (pow_le_pow_left₀ hzL.le hzU 3)
  have eLo := (receipt_budget hu hlo).trans hscale
  have eHi := (receipt_budget hu hhi).trans hscale
  set E := ((cap : ℝ)/100) / log z^3 with hE
  have ehLo := (scaled_difference_le (a := hi+261513600) (b := f) hq hQ).trans eLo
  have ehHi := (scaled_difference_le (a := g+c+1) (b := lo+261471800) hQ hq).trans
    (by simpa only [mul_comm (q : ℝ) (Q : ℝ)] using eHi)
  push_cast at ehLo ehHi
  have hf' : (f : ℝ)/Q ≤ primeH (a : ℝ) := by
    apply (div_le_iff₀ hQR).mpr
    simpa only [mul_comm (primeH (a : ℝ)) (Q : ℝ)] using hf
  have hg' : primeH (c : ℝ) ≤ ((g : ℝ) + c + 1)/Q := by
    apply (le_div_iff₀ hQR).mpr
    simpa only [mul_comm (primeH (c : ℝ)) (Q : ℝ)] using hg
  obtain ⟨hsub, hsup⟩ := primes_strict_subset ha hc
  have hsumLo : primeH (a : ℝ) ≤ ∑ p ∈ Greaves.primesBelow z, (p : ℝ)⁻¹ := by
    rw [primeH, Nat.floor_natCast]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hsumHi : (∑ p ∈ Greaves.primesBelow z, (p : ℝ)⁻¹) ≤ primeH (c : ℝ) := by
    rw [primeH, Nat.floor_natCast]
    exact sum_le_sum_of_subset_of_nonneg hsup (fun _ _ _ => by positivity)
  have hm := mertensCenter_enclosure
  norm_num [q, reciprocalLogScale] at ehLo ehHi hlow hhigh
  ring_nf at ehLo ehHi hlow hhigh hf' hg'
  unfold centeredReciprocal
  rw [abs_le]
  constructor <;> linarith only [ehLo, ehHi, hlow, hhigh, hf', hg', hsumLo, hsumHi, hm.1, hm.2]

end Legendre.P2.Tree.Anchor
