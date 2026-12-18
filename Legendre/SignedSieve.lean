import Legendre.SignedSeed
import Legendre.LogRatio

/-!
# An explicit signed sieve indexed by the local Euler product

A deletion sends M to M(1-1/p). The charge for dividing the interval
by p fits in M binary digits, using the cumulative Euler ratio. Thus
each prime transition uses the same signed profile, with no error
term for subdividing the logarithmic range into shells.
-/
namespace Legendre.Profile
open Finset Rough

private theorem scale_child {t j : ℕ} {M r : ℚ} (hm : 0 < M) (hr : 0 < r)
    (hr1 : r ≤ 1) (hj : j ≤ M) (hs : 1 < t/M) :
    j < t ∧ t/M - 1 ≤ ((t-j:ℕ):ℚ)/(r*M) := by
  have ht : M < t := by simpa using (lt_div_iff₀ hm).mp hs
  have hjt : j < t := by exact_mod_cast hj.trans_lt ht
  refine ⟨hjt,?_⟩
  rw [le_div_iff₀ (mul_pos hr hm),Nat.cast_sub hjt.le]
  have h : (t/M-1)*M = (t:ℚ)-M := by field_simp
  have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hm.le hr1)
    (sub_nonneg.mpr hs.le)
  linarith

private theorem one_step {S : Finset ℕ} (hS : primes S) {p : ℕ} (hpp : p.Prime)
    (hf : p ∉ S) (hp : 125 ≤ (p:ℚ)) {M : ℚ} (hm : 0 < M) {j : ℕ}
    (hpj : p ≤ 2^j) (hj : j ≤ M) (ih : accurate (rat p*M) S) :
    accurate M (insert p S) := by
  intro t a b x ht ha hx
  obtain ⟨hr,hr1,hr2⟩ := rat_bounds hp
  have hr0 : 0 < rat p := by linarith
  have hp0 : 0 < (p:ℚ) := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  let s := (t:ℚ)/M
  have hs : 0 < s := div_pos (by exact_mod_cast ht) hm
  let v := x/p*density S
  have hv : 0 < v := mul_pos (div_pos hx0 hp0) (density_pos hS)
  have he : x*density S = p*v := by unfold v; field_simp
  have he' : x*density (insert p S) = ((p:ℚ)-1)*v := by
    rw [density_insert hf]
    unfold v
    field_simp
  have hd : discrepancy (insert p S) a b x =
      discrepancy S a b x - discrepancy S (a/p) (b/p) (x/p) := by
    have hc : ((sift (insert p S) a b).card:ℚ) + (sift S (a/p) (b/p)).card =
        (sift S a b).card := by exact_mod_cast sift_insert hS hpp hf a b
    unfold discrepancy
    rw [← hc,density_insert hf]
    ring
  have hroot := ih t a b x ht ha hx
  have hscale : (t:ℚ)/(rat p*M) = s/rat p := by unfold s; ring
  rw [he,hscale] at hroot
  have hchild (hl : 1 < s) :
      discrepancy S (a/p) (b/p) (x/p) ≤ upper (s-1)*v ∧
      -discrepancy S (a/p) (b/p) (x/p) ≤ lower (s-1)*v := by
    obtain ⟨hjt,hj'⟩ := scale_child hm hr0 hr1 hj hl
    have hx' : (2:ℚ)^(t-j) ≤ x/p := by
      rw [le_div_iff₀ hp0]
      refine (mul_le_mul_of_nonneg_left (by exact_mod_cast hpj : (p:ℚ) ≤ 2^j)
        (by positivity : 0 ≤ (2:ℚ)^(t-j))).trans ?_
      rw [← pow_add,show t-j+j=t by omega]
      exact hx
    obtain ⟨h1,h2⟩ := ih (t-j) _ _ _ (by omega) (aligned_div ha hpp.pos) hx'
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (upper_anti (sub_pos.mpr hl) hj') hv.le),
      h2.trans (mul_le_mul_of_nonneg_right (lower_anti (sub_pos.mpr hl) hj') hv.le)⟩
  constructor
  · let d := if 1 < s then lower (s-1) else 1
    have hd0 : d ≤ 1 := by unfold d; split_ifs; exact min_le_left _ _; exact le_rfl
    have hd1 (h : 1 < s) : d ≤ lower (s-1) := by simp [d,h]
    have h1 : -discrepancy S (a/p) (b/p) (x/p) ≤ d*v := by
      unfold d
      split_ifs with h
      · exact (hchild h).2
      · unfold discrepancy v
        linarith only [Nat.cast_nonneg (α := ℚ) (sift S (a/p) (b/p)).card]
    have h2 := mul_le_mul_of_nonneg_right (upper_step hp hs hd0 hd1) hv.le
    rw [hd,he']
    change _ ≤ upper s * _
    linarith only [hroot.1,h1,h2]
  · by_cases hlo : lower s < 1
    · have h1 := (hchild (by linarith only [live hs hlo])).1
      have h2 := mul_le_mul_of_nonneg_right (lower_step hp hs hlo) hv.le
      rw [hd,he']
      change _ ≤ lower s * _
      linarith only [hroot.2,h1,h2]
    · have hv' : 0 ≤ x*density (insert p S) := by rw [he']; exact mul_nonneg (by linarith) hv.le
      refine le_trans ?_ (le_mul_of_one_le_left hv' (not_lt.mp hlo))
      unfold discrepancy
      linarith only [Nat.cast_nonneg (α := ℚ) (sift (insert p S) a b).card]

/-- A common lower bound for the scaled Euler product at every active level. -/
theorem scale_floor {k : ℕ} (hk : 7 ≤ k) :
    656/1000 ≤ ((k:ℚ)-1)*density (through (2^k)) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := euler_small
  unfold enclosure at a b c d e f g
  by_cases hh : 13 ≤ k
  · refine le_trans ?_ (Level.ratio hh)
    norm_num
    norm_num at g
    linarith only [g.1]
  rcases (show k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num at a b c d e f ⊢ <;> linarith only [a.1,b.1,c.1,d.1,e.1,f.1]

private def scale (k z : ℕ) :=
  (7/5:ℚ)*((k:ℚ)-1)*density (through (2^k)) / density (through z)

private theorem local_scale {i k z : ℕ} (hk : 7 ≤ k) (hi : 7 ≤ i) (hik : i ≤ k)
    (hz : 2^i ≤ z) : ((i+1:ℕ):ℚ) ≤ scale k z := by
  have hp : primes (through z) := fun _ h => (mem_filter.mp h).2
  rw [scale,le_div_iff₀ (density_pos hp),Nat.cast_add_one]
  refine (mul_le_mul_of_nonneg_left (density_subset hp (through_mono hz))
    (by positivity : 0 ≤ (i:ℚ)+1)).trans ?_
  by_cases h : 11 ≤ i
  · have hi' : (11:ℚ) ≤ i := by exact_mod_cast h
    have hc : (i:ℚ)+1 ≤ 7/5*(i-12/5) := by linarith
    have hd := density_pos (S := through (2^i)) (fun _ h => (mem_filter.mp h).2)
    linarith only [mul_le_mul_of_nonneg_right hc hd.le,Level.ratio hik]
  obtain ⟨a,b,c,d,_,_,_⟩ := euler_small
  unfold enclosure at a b c d
  have h' : (i+1:ℚ)*density (through (2^i)) ≤ 912/1000 := by
    rcases (show i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with rfl|rfl|rfl|rfl <;>
      norm_num at a b c d ⊢ <;> linarith only [a.2,b.2,c.2,d.2]
  linarith only [h',scale_floor hk]

private theorem initial_segments {k : ℕ} (hk : 7 ≤ k)
    {z : ℕ} (hz : 128 ≤ z) (hu : z ≤ 2^k) : accurate (scale k z) (through z) := by
  induction z,hz using Nat.le_induction with
  | base => exact seed (local_scale hk (by decide : 7 ≤ 7) (by omega) le_rfl)
  | succ z hz ih =>
    have ih := ih (by omega)
    have hstep : through (z+1) =
        if Nat.Prime (z+1) then insert (z+1) (through z) else through z := by
      have he : Ioc 0 (z+1) = insert (z+1) (Ioc 0 z) := by
        ext p
        simp only [mem_Ioc,mem_insert]
        omega
      unfold through
      rw [he,filter_insert]
    by_cases h : Nat.Prime (z+1)
    · rw [ite_eq_left h] at hstep
      let i := Nat.log 2 (z+1)
      have hji : 7 ≤ i := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^7 ≤ z+1)
      have hi : 2^i ≤ z+1 := Nat.pow_log_le_self _ (by omega)
      have hik := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hi.trans hu)
      have hp : (125:ℚ) ≤ ((z+1:ℕ):ℚ) := by exact_mod_cast (show 125 ≤ z+1 by omega)
      have hlocal := local_scale hk hji hik hi
      have hM : 0 < scale k (z+1) := lt_of_lt_of_le (by positivity) hlocal
      have hf : z+1 ∉ through z := by simp [through]
      have hsc : rat (z+1) * scale k (z+1) = scale k z := by
        have hp' : (0:ℚ) < z := by exact_mod_cast (show 0 < z by omega)
        have hd := density_pos (S := through z) (fun _ h => (mem_filter.mp h).2)
        rw [rat,scale,scale,hstep,density_insert hf]
        push_cast
        field_simp
        rw [add_sub_cancel_right]
        field_simp
      rw [hstep]
      apply one_step (fun _ h => (mem_filter.mp h).2) h hf hp hM
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (z+1)).le hlocal
      rw [Nat.cast_add_one,hsc]
      exact ih
    · rw [ite_eq_right h] at hstep
      rw [scale,hstep]
      exact ih

/-- Two-sided signed error bound at all dyadic reference widths. -/
theorem signed {k : ℕ} (hk : 7 ≤ k) :
    accurate (7/5*((k:ℚ)-1)) (through (2^k)) := by
  have h := initial_segments hk (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 7 ≤ k by omega)) le_rfl
  have hd := density_pos (S := through (2^k)) (fun _ h => (mem_filter.mp h).2)
  rwa [scale, mul_div_cancel_right₀ _ hd.ne'] at h

end Legendre.Profile
