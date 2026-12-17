import Legendre.TripleBlocks
import Legendre.SignedSieve

/-! # Lower mass in the finite family of dyadic blocks -/
namespace Legendre.Triple.Block
open Finset Rough Repeated WeightedShell WeightedLabels Profile

theorem base_pos {k b : ℕ} (h : sane k b) : 0 < base k := by
  unfold base
  split_ifs
  all_goals first | decide | (unfold sane at h; exact Nat.div_pos (by omega) (by omega))

theorem base_le {k b : ℕ} (h : sane k b) :
    (base k : ℚ) ≤ 1000*density (through (2^k)) := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨hk,_,_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change (80:ℚ) ≤ 1000*density (through 1024)
    linarith only [euler_small.2.2.2]
  · have hh := Level.ratio (by omega : 10 ≤ k)
    have hq : (11:ℚ) ≤ k := by exact_mod_cast hk
    have hh' : (base k:ℚ)*((k:ℚ)-1) ≤ 608 := by
      rw [← Nat.cast_one (R := ℚ),← Nat.cast_sub (by omega : 1 ≤ k)]
      have he : base k = 608/(k-1) := by unfold base; split_ifs <;> omega
      rw [he]
      exact_mod_cast Nat.div_mul_le_self 608 (k-1)
    apply le_of_mul_le_mul_right _ (by linarith : 0 < (k:ℚ)-1)
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh,hh',euler_small.2.2.2]

/-- An error guarantee at every reference width at least `2^d`. -/
private def estimate (k d : ℕ) (η : ℚ) : Prop :=
  ∀ (a b : ℕ) (x : ℚ), aligned a b x → 2^d ≤ x →
    error (through (2^k)) a b x ≤ η*x*density (through (2^k))

private theorem crude {k r d : ℕ} {η V : ℚ}
    (hr : (through (2^k)).card ≤ r) (hV : V ≤ (2:ℚ)^k * density (through (2^k)))
    (hη : 0 ≤ η) (h : (2:ℚ)^r * 2^k ≤ η*2^d*V) : estimate k d η := by
  intro a b x ha hx
  have hp : primes (through (2^k)) := fun _ h => (mem_filter.mp h).2
  have h1 := (error_crude hp ha).trans (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hr)
  have h2 := h.trans (mul_le_mul_of_nonneg_left hV (by positivity))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℚ)^k)
  calc
    _ ≤ 2^r * (2:ℚ)^k := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ η * 2^d * ((2:ℚ)^k * density (through (2^k))) := h2
    _ = η * 2^d * density (through (2^k)) * (2:ℚ)^k := by ring
    _ ≤ _ := by
      have := density_pos hp
      gcongr

private theorem parent {n k t d : ℕ} {η : ℚ} (hn : 2^t ≤ n) (hd : d ≤ t+1)
    (h : estimate k d η) : (1-η)*main n k ≤ (pool n k).card := by
  have hx : (2:ℚ)^d ≤ 2*n := by
    have h1 : 2^d ≤ 2*n := (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans
      (by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hn)
    exact_mod_cast h1
  have h1 := h _ _ _ (aligned_square n) hx
  rw [error,abs_le] at h1
  unfold pool main
  linarith only [h1.1]

private theorem root_large {n b k : ℕ} (hn : 2^b ≤ n)
    (hk : 10 ≤ k) {δ : ℚ} (hd : lower ((b+1:ℚ)/(3/2*((k:ℚ)-1))) ≤ δ) :
    (1-δ)*main n k ≤ (pool n k).card := by
  have hx : (2:ℚ)^(b+1) ≤ 2*n := by
    have hh : 2^(b+1) ≤ 2*n := by rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ hn
    exact_mod_cast hh
  have h1 := (signed hk (b+1) _ _ _ (by omega) (aligned_square n) hx).2
  rw [discrepancy,Nat.cast_add_one] at h1
  have hn0 := lt_of_lt_of_le (by positivity : 0 < 2^b) hn
  have h2 := mul_le_mul_of_nonneg_right hd (main_pos hn0 k).le
  unfold main pool at *
  linarith only [h1,h2]

private theorem density_floor {k : ℕ} (hk : 10 ≤ k) :
    (80:ℚ) ≤ 2^k*density (through (2^k)) := by
  have hh : (80:ℚ) ≤ 2^10*density (through (2^10)) := by
    change (80:ℚ) ≤ 1024*density (through 1024)
    linarith only [euler_small.2.2.2]
  have h1 := density_growth (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  push_cast at h1
  exact hh.trans h1

theorem root {n b k : ℕ} (hn : 2^b ≤ n) (h : sane k b) :
    lowerOK n k (gain k/1000) := by
  have hk : 1 ≤ k := by unfold sane at h; omega
  have hsize : 16*(2^k)^3 ≤ n := by
    have ht : 4+k*3 ≤ b := by unfold sane at h; omega
    refine le_trans ?_ ((Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans hn)
    rw [pow_add,pow_mul]
    exact le_rfl
  rcases h with ⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩|⟨hk',_,hb⟩
  · have hV : (3:ℚ) ≤ 2^4*density (through (2^4)) := by decide +kernel
    have e := crude (d := 17) (r := 6) (η := 4/1000) (by decide +kernel) hV
      (by norm_num) (by norm_num)
    exact to_clean hk hsize hV (parent hn (by omega) e) (by decide +kernel) (by decide +kernel)
  · have hV : (48:ℚ)/10 ≤ 2^5*density (through (2^5)) := by decide +kernel
    have e := crude (d := 21) (r := 11) (η := 7/1000) (by decide +kernel) hV
      (by norm_num) (by norm_num)
    exact to_clean hk hsize hV (parent hn (by omega) e) (by decide +kernel) (by decide +kernel)
  · have hV : (83:ℚ)/10 ≤ 2^6*density (through (2^6)) := by decide +kernel
    have e := crude (d := 27) (r := 18) (η := 16/1000) (by decide +kernel) hV
      (by norm_num) (by norm_num)
    exact to_clean hk hsize hV (parent hn (by omega) e) (by decide +kernel) (by decide +kernel)
  · have hV : (14:ℚ) ≤ 2^7*density (through (2^7)) := by decide +kernel
    have e := crude (d := 41) (r := 31) (η := 9/1000) (by decide +kernel) hV
      (by norm_num) (by norm_num)
    exact to_clean hk hsize hV (parent hn (by omega) e) (by decide +kernel) (by decide +kernel)
  · have hq : (70:ℚ) ≤ b := by exact_mod_cast hb
    have hs : (142:ℚ)/27 ≤ (b+1:ℚ)/(3/2*((10:ℚ)-1)) :=
      (le_div_iff₀ (by norm_num)).mpr (by linarith)
    have hu := (lower_anti (by norm_num) hs).trans
      (by decide +kernel : lower (142/27) ≤ 6/100)
    exact to_clean hk hsize (density_floor le_rfl)
      (root_large hn le_rfl hu) (by decide +kernel) (by decide +kernel)
  · have hq : (11:ℚ) ≤ k := by exact_mod_cast hk'
    have hq' : 9*((k:ℚ)-1) ≤ b := by
      rw [← Nat.cast_one (R := ℚ),← Nat.cast_sub (by omega : 1 ≤ k)]
      exact_mod_cast hb
    have hs : (6:ℚ) ≤ (b+1:ℚ)/(3/2*((k:ℚ)-1)) :=
      (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hu := (lower_anti (by norm_num) hs).trans
      (by decide +kernel : lower 6 ≤ 3/100)
    rw [show gain k = 960 by unfold gain; split_ifs <;> omega]
    exact to_clean hk hsize (density_floor (by omega))
      (root_large hn (by omega) hu) (by decide +kernel) (by decide +kernel)

end Legendre.Triple.Block
