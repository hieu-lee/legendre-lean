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

-- Up to 258 this tests coprimality with (n-1)!, which detects primes.
private def test (n : ℕ) : Bool :=
  2 ≤ n && Nat.gcd n (Nat.factorial (min (n-1) 257)) == 1

private theorem test_iff {n : ℕ} (hn : n ≤ 65536) : test n = true ↔ Nat.Prime n := by
  unfold test
  rw [Bool.and_eq_true,decide_eq_true_iff,beq_iff_eq]
  refine ⟨fun ⟨h2,hc⟩ => ?_,fun hp => ⟨hp.two_le,?_⟩⟩
  · change n.Coprime _ at hc
    rw [Nat.coprime_factorial_iff (by omega : n ≠ 1)] at hc
    by_cases h : n ≤ 258
    · have hle := Nat.minFac_le (by omega : 0 < n)
      exact Nat.prime_def_minFac.mpr ⟨h2,by omega⟩
    rw [min_eq_right (by omega)] at hc
    by_contra hp
    have hh := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    nlinarith
  · have h2 := hp.two_le
    change n.Coprime _
    rw [Nat.coprime_factorial_iff (by omega : n ≠ 1),hp.minFac_eq]
    omega

/-- Iterate a recurrence `g (n+1) = f n (g n)` for `k` steps from index `n`. -/
private def run (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | k+1, n, a => run f k (n+1) (f n a)

private theorem run_eq {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ} (hg : ∀ n, g (n+1) = f n (g n))
    (k n : ℕ) : run f k n (g n) = g (n+k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [run,← hg,ih,Nat.add_right_comm,Nat.add_assoc]

/-- A strict kernel walk of `run`: comparing with `B` forces the accumulator
at every step, so each reduction stays shallow and its cache stays small. -/
private def walk (f : ℕ → ℕ → ℕ) (B t : ℕ) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ a => a == t)
    (fun _ ih n a => Nat.ble a B && ih (n+1) (f n a)) k

private theorem walk_sound {f : ℕ → ℕ → ℕ} {B t k n a : ℕ} (h : walk f B t k n a = true) :
    run f k n a = t := by
  induction k generalizing n a with
  | zero => exact beq_iff_eq.mp h
  | succ k ih =>
    change (Nat.ble a B && walk f B t k (n+1) (f n a)) = true at h
    rw [Bool.and_eq_true] at h
    exact ih h.2

private theorem chunk {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ} (hg : ∀ n, g (n+1) = f n (g n))
    {B n a t : ℕ} (k : ℕ) (ha : g n = a) (h : walk f B t k n a = true) : g (n+k) = t := by
  rw [← walk_sound h,← ha,run_eq hg]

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

private def approxStep (n a : ℕ) : ℕ := if test (n+1) then a * n / (n+1) else a

private theorem approx_succ (n : ℕ) : approx (n+1) = approxStep n (approx n) := rfl

-- Each chunk is a separate kernel walk, so the chunks check in parallel.
private theorem approx_128 : approx 128 = 11386620 :=
  chunk approx_succ (n := 0) (B := 100000000) 128 rfl (by decide +kernel)
private theorem approx_256 : approx 256 = 10035306 :=
  chunk approx_succ (B := 100000000) 128 approx_128 (by decide +kernel)
private theorem approx_512 : approx 512 = 8925549 :=
  chunk approx_succ (B := 100000000) 256 approx_256 (by decide +kernel)
private theorem approx_1024 : approx 1024 = 8064608 :=
  chunk approx_succ (B := 100000000) 512 approx_512 (by decide +kernel)
private theorem approx_2048 : approx 2048 = 7345186 :=
  chunk approx_succ (B := 100000000) 1024 approx_1024 (by decide +kernel)
private theorem approx_4096 : approx 4096 = 6735433 :=
  chunk approx_succ (B := 100000000) 2048 approx_2048 (by decide +kernel)
private theorem approx_8192 : approx 8192 = 6224548 :=
  chunk approx_succ (B := 100000000) 4096 approx_4096 (by decide +kernel)

private theorem checkpoints :
    (11300000 ≤ approx 128 ∧ approx 128 + 128 ≤ 11400000) ∧
    (10000000 ≤ approx 256 ∧ approx 256 + 256 ≤ 10100000) ∧
    (8900000 ≤ approx 512 ∧ approx 512 + 512 ≤ 9100000) ∧
    (8000000 ≤ approx 1024 ∧ approx 1024 + 1024 ≤ 8100000) ∧
    (7300000 ≤ approx 2048 ∧ approx 2048 + 2048 ≤ 7400000) ∧
    (6700000 ≤ approx 4096 ∧ approx 4096 + 4096 ≤ 6800000) ∧
    (6200000 ≤ approx 8192 ∧ approx 8192 + 8192 ≤ 6300000) := by
  rw [approx_128,approx_256,approx_512,approx_1024,approx_2048,approx_4096,approx_8192]
  decide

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

private def costStep (n c : ℕ) : ℕ :=
  if test (n+1) then
    let j := 9*(Nat.log2 (n+1)+1)
    c + c * 117^j / (115^j * (n+1)) + 1
  else c

private theorem cost_succ (n : ℕ) : cost (n+1) = costStep n (cost n) := by
  rw [cost,costStep,Nat.log2_eq_log_two]

private theorem cost_4096 : cost 4096 = 21263791 :=
  chunk cost_succ (n := 0) (B := 21263791) 4096 rfl (by decide +kernel)
private theorem cost_8192 : cost 8192 = 38448388 :=
  chunk cost_succ (B := 38448388) 4096 cost_4096 (by decide +kernel)
private theorem cost_12288 : cost 12288 = 56464731 :=
  chunk cost_succ (B := 56464731) 4096 cost_8192 (by decide +kernel)
private theorem cost_16384 : cost 16384 = 73667152 :=
  chunk cost_succ (B := 73667152) 4096 cost_12288 (by decide +kernel)
private theorem cost_20480 : cost 20480 = 92713343 :=
  chunk cost_succ (B := 92713343) 4096 cost_16384 (by decide +kernel)
private theorem cost_24576 : cost 24576 = 111937805 :=
  chunk cost_succ (B := 111937805) 4096 cost_20480 (by decide +kernel)
private theorem cost_28672 : cost 28672 = 130533528 :=
  chunk cost_succ (B := 130533528) 4096 cost_24576 (by decide +kernel)
private theorem cost_32768 : cost 32768 = 148593470 :=
  chunk cost_succ (B := 148593470) 4096 cost_28672 (by decide +kernel)
private theorem cost_36864 : cost 36864 = 170318702 :=
  chunk cost_succ (B := 170318702) 4096 cost_32768 (by decide +kernel)
private theorem cost_40960 : cost 40960 = 191475612 :=
  chunk cost_succ (B := 191475612) 4096 cost_36864 (by decide +kernel)
private theorem cost_45056 : cost 45056 = 213476951 :=
  chunk cost_succ (B := 213476951) 4096 cost_40960 (by decide +kernel)
private theorem cost_49152 : cost 49152 = 234709556 :=
  chunk cost_succ (B := 234709556) 4096 cost_45056 (by decide +kernel)
private theorem cost_53248 : cost 53248 = 256599210 :=
  chunk cost_succ (B := 256599210) 4096 cost_49152 (by decide +kernel)
private theorem cost_57344 : cost 57344 = 278717544 :=
  chunk cost_succ (B := 278717544) 4096 cost_53248 (by decide +kernel)
private theorem cost_61440 : cost 61440 = 300027539 :=
  chunk cost_succ (B := 300027539) 4096 cost_57344 (by decide +kernel)
private theorem cost_65536 : cost 65536 = 321306712 :=
  chunk cost_succ (B := 321306712) 4096 cost_61440 (by decide +kernel)

private theorem cost_bound : cost 65536 ≤ 322000000 := by
  rw [cost_65536]
  decide

theorem rankin_full : ∏ p ∈ through 65536, rankinFactor p ≤ 3220 := by
  linarith only [majorize (le_refl 65536),
    show (cost 65536:ℚ) ≤ 322000000 by exact_mod_cast cost_bound]

end Legendre.Profile
