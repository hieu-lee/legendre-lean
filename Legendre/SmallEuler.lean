import Legendre.Rough

/-!
# Small Euler constants with certified rounding

One fixed point update at a prime multiplies by (p−1)/p and rounds
down. Its absolute loss is at most one unit. The factorial wheel is
exact through 65536, since 65536 is below 257². The Rankin product
uses the full range and rounds each positive increment up.
-/
namespace Legendre.Profile
open Finset Rough

private def test (n : ℕ) : Bool :=
  if n ≤ 257 then decide (Nat.Prime n)
  else decide (Nat.gcd n (Nat.factorial 257) = 1)

private theorem test_iff {n : ℕ} (hn : n ≤ 65536) : test n = true ↔ Nat.Prime n := by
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

private theorem through_succ (n : ℕ) :
    through (n+1) = if Nat.Prime (n+1) then insert (n+1) (through n) else through n := by
  have he : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
    ext p
    simp only [mem_Ioc,mem_insert]
    omega
  unfold through
  rw [he,filter_insert]

private def approx : ℕ → ℕ
  | 0 => 10^8
  | n+1 => if test (n+1) then approx n * n / (n+1) else approx n

private theorem correct {n : ℕ} (hn : n ≤ 65536) :
    (approx n:ℚ) ≤ 10^8 * density (through n) ∧
    10^8 * density (through n) ≤ (approx n:ℚ) + n := by
  induction n with
  | zero =>
    have he : through 0 = ∅ := by simp [through]
    norm_num [he,density,approx]
  | succ n ih =>
    obtain ⟨h0,h1⟩ := ih (by omega)
    rw [approx,through_succ]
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2500000 in
private theorem checkpoints :
    (11300000 ≤ approx 128 ∧ approx 128 + 128 ≤ 11400000) ∧
    (10000000 ≤ approx 256 ∧ approx 256 + 256 ≤ 10100000) ∧
    (8900000 ≤ approx 512 ∧ approx 512 + 512 ≤ 9100000) ∧
    (8000000 ≤ approx 1024 ∧ approx 1024 + 1024 ≤ 8100000) ∧
    (7300000 ≤ approx 2048 ∧ approx 2048 + 2048 ≤ 7400000) ∧
    (6700000 ≤ approx 4096 ∧ approx 4096 + 4096 ≤ 6800000) ∧
    (6200000 ≤ approx 8192 ∧ approx 8192 + 8192 ≤ 6300000) := by
  decide +kernel

def enclosure (n l u : ℕ) : Prop :=
  (l:ℚ)/1000 ≤ density (through n) ∧ density (through n) ≤ (u:ℚ)/1000

private theorem enclose {n l u : ℕ} (hn : n ≤ 65536)
    (h : 100000*l ≤ approx n ∧ approx n+n ≤ 100000*u) : enclosure n l u := by
  have h1 : 100000*(l:ℚ) ≤ approx n := by exact_mod_cast h.1
  have h2 : (approx n:ℚ) + n ≤ 100000*(u:ℚ) := by exact_mod_cast h.2
  obtain ⟨hl,hu⟩ := correct hn
  constructor <;> linarith only [h1,h2,hl,hu]

theorem euler_small :
    enclosure 128 113 114 ∧ enclosure 256 100 101 ∧ enclosure 512 89 91 ∧
    enclosure 1024 80 81 ∧ enclosure 2048 73 74 ∧ enclosure 4096 67 68 ∧
    enclosure 8192 62 63 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := checkpoints
  exact ⟨enclose (by decide) a,enclose (by decide) b,enclose (by decide) c,
    enclose (by decide) d,enclose (by decide) e,enclose (by decide) f,enclose (by decide) g⟩

/-- Moving to the quotient by p spends at most ⌊log₂ p⌋+1 bits. -/
def rankinFactor (p : ℕ) : ℚ := 1 + (117/115:ℚ)^(9*(Nat.log 2 p+1))/p

-- Scale the product by 100000 and round the increment up at each prime.
private def cost : ℕ → ℕ
  | 0 => 100000
  | n+1 =>
    if test (n+1) then
      let j := 9*(Nat.log 2 (n+1)+1)
      cost n + cost n * 117^j / (115^j * (n+1)) + 1
    else cost n

private theorem majorize {n : ℕ} (hn : n ≤ 65536) :
    100000 * (∏ p ∈ through n, rankinFactor p) ≤ cost n := by
  induction n with
  | zero => simp [show through 0 = ∅ by simp [through],cost]
  | succ n ih =>
    have lo := ih (by omega)
    simp only [through_succ,cost,test_iff hn]
    split_ifs with hp
    · have hne : n+1 ∉ through n := by simp [through]
      rw [prod_insert hne,mul_left_comm]
      have hpos : 0 ≤ rankinFactor (n+1) := add_nonneg zero_le_one
        (div_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      refine le_trans (mul_le_mul_of_nonneg_left lo hpos) ?_
      let j := 9*(Nat.log 2 (n+1)+1)
      let v := cost n * 117^j / (115^j*(n+1))
      have hc : (cost n:ℚ)*117^j ≤ ((v:ℚ)+1)*(115^j*(n+1:ℚ)) := by
        exact_mod_cast (show cost n * 117^j ≤ (v+1)*(115^j*(n+1)) by
          rw [Nat.succ_mul]
          exact (Nat.lt_div_mul_add (by positivity)).le)
      change (1+(117/115:ℚ)^j/((n+1:ℕ):ℚ))*cost n ≤ ((cost n+v+1:ℕ):ℚ)
      push_cast
      rw [div_pow]
      field_simp
      linarith only [hc]
    · exact lo

set_option maxRecDepth 524288 in
set_option maxHeartbeats 20000000 in
private theorem cost_bound : cost 65536 ≤ 322000000 := by decide +kernel

theorem rankin_full : ∏ p ∈ through 65536, rankinFactor p ≤ 3220 := by
  linarith only [majorize (le_refl 65536),
    show (cost 65536:ℚ) ≤ 322000000 by exact_mod_cast cost_bound]

end Legendre.Profile
