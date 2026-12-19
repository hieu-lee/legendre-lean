import Legendre.P2.Ledger.Counts
import Legendre.P2.Ledger.SlabData
import Legendre.P2.Selberg.ClassMass
import Legendre.P2.Selberg.GramTable
import Legendre.P2.Selberg.GramTable.Checkpoints

/-! # Full Selberg squares below the unmarked cutoff

At R = N+1 ≤ z no marked prime needs a pair correction. We keep the
j = 1 moment, replacing q²/(4S) by b²/H on a cell ending at b.
Class sums omit the squarefree test, which can only increase them.
-/

open Finset
namespace Legendre.P2.Ledger
open Legendre.P2.Selberg Legendre.P2.Greaves Legendre.P2.Capacity
noncomputable section

private def amplitude (k : ℕ) : ℚ :=
  ∏ p ∈ k.primeFactors, (1 + (p : ℚ)^2) / (p - 1)

private def kernel (s t : ℕ) : ℚ :=
  amplitude s * amplitude t *
    ∏ p ∈ (Nat.gcd s t).primeFactors, (1 + (p : ℚ)^2 * (p - 2)) / (1 + (p : ℚ)^2)^2

private def mass (N s : ℕ) : ℚ :=
  ∑ u ∈ range (N / s + 1) with u.Coprime 210, amplitude u

private def pairs (N : ℕ) : ℚ :=
  ∑ s ∈ Nat.divisors 210, ∑ t ∈ Nat.divisors 210, kernel s t * mass N s * mass N t

private theorem cast_amplitude (k : ℕ) : (amplitude k : ℝ) = ampProd 1 k := by
  unfold amplitude ampProd amp
  push_cast
  rfl

private theorem mass_le (N : ℕ) {s : ℕ} (hs : s ∈ Nat.divisors 210) :
    classMass 1 210 ((N+1 : ℝ) / s) ≤ mass N s := by
  have hpos := Nat.pos_of_mem_divisors hs
  unfold classMass mass
  rw [Rat.cast_sum]
  simp only [cast_amplitude]
  refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => ampProd_nonneg _ _)
  obtain ⟨hu, hc⟩ := mem_filter.mp hu
  have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < s)).mp (mem_support.mp hu).1
  have hle : u * s < N + 1 := by exact_mod_cast hlt
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hpos).mpr
    (Nat.le_of_lt_succ hle))), hc⟩

private theorem pairs_le (N : ℕ) :
    pairMass (support (N+1) (N+1)) 1 ≤ pairs N := by
  refine (pairMass_le_classes 1 (P := 210) (by decide) _ _).trans ?_
  unfold pairs kernel
  simp only [Rat.cast_sum, Rat.cast_mul, cast_amplitude, Rat.cast_prod, Rat.cast_div,
    Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat]
  refine sum_le_sum fun s hs => sum_le_sum fun t ht => ?_
  have hk : 0 ≤ classKernel 1 s t := mul_nonneg (mul_nonneg (ampProd_nonneg _ _)
    (ampProd_nonneg _ _)) (prod_nonneg fun p hp => share_nonneg 1 (Nat.prime_of_mem_primeFactors hp))
  have nn (r : ℕ) : 0 ≤ classMass 1 210 ((N+1 : ℝ) / r) :=
    sum_nonneg fun _ _ => ampProd_nonneg _ _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mass_le N hs) hk) (mass_le N ht)
    (nn t) (mul_nonneg hk ((nn s).trans (mass_le N hs)))

structure SquarePrice where
  N : ℕ
  G : ℚ
  M : ℕ
  pos : 0 < N
  gpos : 0 < G
  lower : (G : ℝ) ≤ gram (support (N+1) (N+1))
  upper : pairMass (support (N+1) (N+1)) 1 ≤ M

private def certify {N M x : ℕ} {g : ℚ}
    (h : gramScaled 1000000000000000 N = x)
    (hn : 0 < N ∧ N ≤ 2^18) (hg : 0 < g ∧ g ≤ (x : ℚ) / 1000000000000000)
    (hm : pairs N ≤ M) : SquarePrice := by
  have hlow := (gramScaled_bounds (Q := 1000000000000000) (by decide) hn.2).1
  rw [h] at hlow
  have hgc := (Rat.cast_le (K := ℝ)).mpr hg.2
  push_cast at hgc
  exact ⟨N, g, M, hn.1, hg.1, hgc.trans hlow,
    (pairs_le N).trans (by exact_mod_cast hm)⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def SquareRadius.certificate : SquareRadius → SquarePrice
  | .r64 => certify (g := SquareRadius.r64.data.2.1) (M := SquareRadius.r64.data.2.2)
      GramTable.checkpoint64 (by decide) (by decide +kernel) (by decide +kernel)
  | .r96 => certify (g := SquareRadius.r96.data.2.1) (M := SquareRadius.r96.data.2.2)
      GramTable.checkpoint96 (by decide) (by decide +kernel) (by decide +kernel)
  | .r128 => certify (g := SquareRadius.r128.data.2.1) (M := SquareRadius.r128.data.2.2)
      GramTable.checkpoint128 (by decide) (by decide +kernel) (by decide +kernel)
  | .r192 => certify (g := SquareRadius.r192.data.2.1) (M := SquareRadius.r192.data.2.2)
      GramTable.checkpoint192 (by decide) (by decide +kernel) (by decide +kernel)
  | .r256 => certify (g := SquareRadius.r256.data.2.1) (M := SquareRadius.r256.data.2.2)
      GramTable.checkpoint256 (by decide) (by decide +kernel) (by decide +kernel)
  | .r384 => certify (g := SquareRadius.r384.data.2.1) (M := SquareRadius.r384.data.2.2)
      GramTable.checkpoint384 (by decide) (by decide +kernel) (by decide +kernel)

theorem SquareRadius.certificate_N (r : SquareRadius) : r.certificate.N = r.data.1 := by
  cases r <;> rfl

def SquarePrice.cost (r : SquarePrice) (H b : ℕ) : ℚ :=
  H / r.G + b^2 * (r.M : ℚ) / (H * r.G^2)

theorem SquareRadius.certificate_cost (r : SquareRadius) (H b : ℕ) :
    r.certificate.cost H b = (⟨b, .square r, 0, 0⟩ : Cell).price H #[] := by
  cases r <;> rfl

theorem SquarePrice.bound (r : SquarePrice) {P : Params} (h : P.Admissible)
    (hr : (r.N : ℝ) + 1 ≤ P.z) {q b : ℕ} (hq : q.Prime) (hzq : P.z ≤ q)
    (hqy : (q : ℝ) < P.y) (hb : q ≤ b)
    {H S : ℕ} (hH : 0 < H) (hS : H ≤ 4*S) (A : ℕ) :
    ∑ s ∈ range S, ∑ v ∈ Ioc ((A+s)/q) ((A+H+s)/q), P.charge v q ≤
      P.C q * S * (r.cost H b : ℝ) * (1 / q) := by
  let R : ℝ := r.N + 1
  have hR : 1 < R := by
    have := r.pos
    unfold R
    simp [this]
  have empty : primesIn P.z R = ∅ := by
    ext p
    simp only [mem_primesIn, notMem_empty, iff_false]
    exact fun hp => (hp.2.1.trans_lt hp.2.2).not_ge hr
  have e := outer_square_upper P h hq hzq hqy hR (hr.trans (le_max_left _ _))
    le_rfl sieve_initial (Nat.zero_le _) (fun _ => 0)
    (Nat.lt_add_of_pos_right hH : A < A + H) (S := S) (by simpa using hS)
    (by rw [empty]; simp)
  rw [empty, sum_empty, add_zero, Nat.add_sub_cancel_left] at e
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hg : (0 : ℝ) < r.G := by exact_mod_cast r.gpos
  have hg' : 0 < gram (support R R) := hg.trans_le r.lower
  have hS' : (H : ℝ) ≤ 4*S := by exact_mod_cast hS
  have hb' : (q : ℝ) ≤ b := by exact_mod_cast hb
  refine e.trans ?_
  rw [cost, Rat.cast_add, Rat.cast_div, Rat.cast_div, Rat.cast_mul, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast,
    mul_assoc (P.C q), mul_assoc (P.C q)]
  refine mul_le_mul_of_nonneg_left ?_ (P.C_nonneg q)
  rw [mul_add, add_mul]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ (S : ℝ) * H / (q * (r.G : ℝ)) := by gcongr; exact r.lower
      _ = _ := by field_simp
  · have hup : min ((q : ℝ) / 4 * pairMass (support R R) 1)
        (S * pairMass (support R R) 0) ≤ q / 4 * r.M := by
      refine (min_le_left _ _).trans ?_
      exact mul_le_mul_of_nonneg_left r.upper (by positivity)
    calc
      _ ≤ (q / 4 * (r.M : ℝ)) / (r.G : ℝ)^2 :=
        (div_le_div_of_nonneg_right hup (sq_nonneg _)).trans (by gcongr; exact r.lower)
      _ ≤ _ := by
        field_simp
        have hprod := mul_le_mul_of_nonneg_right
          (mul_le_mul (show (q : ℝ)^2 ≤ (b : ℝ)^2 by gcongr) hS' hH0.le (sq_nonneg _))
          (Nat.cast_nonneg (α := ℝ) r.M)
        nlinarith only [hprod]

end
end Legendre.P2.Ledger
