import Legendre.Rough

/-!
# Small Euler constants with certified rounding

One fixed point update at a prime multiplies by (p−1)/p and rounds
down. Its absolute loss is at most one unit. The factorial wheel is
exact up to 32², including the endpoint.
-/
namespace Legendre.Profile
open Finset Rough

private def test (n : ℕ) : Bool :=
  if n ≤ 32 then decide (Nat.Prime n)
  else decide (Nat.gcd n (Nat.factorial 32) = 1)

private theorem test_iff {n : ℕ} (hn : n ≤ 1024) : test n = true ↔ Nat.Prime n := by
  unfold test
  split_ifs with h
  · exact decide_eq_true_iff
  rw [decide_eq_true_iff]
  change n.Coprime _ ↔ _
  rw [Nat.coprime_factorial_iff (by omega : n ≠ 1)]
  refine ⟨?_,fun hp => hp.minFac_eq.symm ▸ (not_le.mp h)⟩
  intro hi
  by_contra hc
  have hh := Nat.minFac_sq_le_self (by omega : 0 < n) hc
  nlinarith

private def approx : ℕ → ℕ
  | 0 => 10^8
  | n+1 => if test (n+1) then approx n * n / (n+1) else approx n

private theorem correct {n : ℕ} (hn : n ≤ 1024) :
    (approx n:ℚ) ≤ 10^8 * density (through n) ∧
    10^8 * density (through n) ≤ (approx n:ℚ) + n := by
  induction n with
  | zero =>
    have he : through 0 = ∅ := by simp [through]
    norm_num [he,density,approx]
  | succ n ih =>
    obtain ⟨h0,h1⟩ := ih (by omega)
    have he : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
      ext p
      simp only [mem_Ioc,mem_insert]
      omega
    have hs : through (n+1) = if Nat.Prime (n+1) then insert (n+1) (through n)
        else through n := by unfold through; rw [he,filter_insert]
    rw [approx,hs]
    simp only [test_iff hn]
    split_ifs with hp
    · have hne : n+1 ∉ through n := by simp [through]
      rw [density_insert hne]
      have h2 : ((approx n * n / (n+1) : ℕ):ℚ)*((n:ℚ)+1) ≤ (approx n:ℚ)*n := by
        exact_mod_cast Nat.div_mul_le_self (approx n * n) (n+1)
      have h3 : (approx n:ℚ)*n ≤ ((approx n * n / (n+1) : ℕ):ℚ)*((n:ℚ)+1) + (n+1) := by
        exact_mod_cast (Nat.lt_div_mul_add (a := approx n * n) (Nat.succ_pos n)).le
      push_cast
      constructor
      · apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℚ)+1)
        have h : (1 - 1/((n:ℚ)+1))*((n:ℚ)+1) = n := by field_simp; ring
        have h' := congrArg (· * (10^8*density (through n))) h
        linarith only [h',h2,mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg n)]
      · apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℚ)+1)
        have h : (1 - 1/((n:ℚ)+1))*((n:ℚ)+1) = n := by field_simp; ring
        have h' := congrArg (· * (10^8*density (through n))) h
        linarith only [h',h3,mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n),
          Nat.cast_nonneg (α := ℚ) n]
    · push_cast
      exact ⟨h0,by linarith⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checkpoints :
    approx 128 + 128 ≤ 11400000 ∧ approx 256 + 256 ≤ 10100000 ∧
    approx 512 + 512 ≤ 9100000 ∧ 8000000 ≤ approx 1024 := by
  decide +kernel

theorem euler_small :
    density (through 128) ≤ 114/1000 ∧ density (through 256) ≤ 101/1000 ∧
    density (through 512) ≤ 91/1000 ∧ 8/100 ≤ density (through 1024) := by
  obtain ⟨ha,hb,hc,hd⟩ := checkpoints
  have a : (approx 128:ℚ) + 128 ≤ 11400000 := by exact_mod_cast ha
  have b : (approx 256:ℚ) + 256 ≤ 10100000 := by exact_mod_cast hb
  have c : (approx 512:ℚ) + 512 ≤ 9100000 := by exact_mod_cast hc
  have d : 8000000 ≤ (approx 1024:ℚ) := by exact_mod_cast hd
  refine ⟨?_,?_,?_,?_⟩
  · have hh := (correct (by decide : 128 ≤ 1024)).2
    push_cast at hh
    linarith only [a,hh]
  · have hh := (correct (by decide : 256 ≤ 1024)).2
    push_cast at hh
    linarith only [b,hh]
  · have hh := (correct (by decide : 512 ≤ 1024)).2
    push_cast at hh
    linarith only [c,hh]
  · linarith only [d,(correct (by decide : 1024 ≤ 1024)).1]

end Legendre.Profile
