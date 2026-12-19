import Legendre.P2.Greaves.Ledger
import Legendre.P2.Selberg.Shifts

/-!
# Bad squares

The ledger identity `sum_hstar` subtracts the penalty w(P⁻(m)) of every z-rough
m with a square factor p² from a prime p ∈ [z, y). The weight w is nondecreasing
on the marks (`w_mono`), and P⁻(m) ≤ p, so the penalty of m is at most
Σ_{p ∈ [z, y), p² ∣ m} w(p) (`penalty_le`). The primes p < T cost at most
w(p)·((B − A)/p² + 1) each, by counting the multiples of p² in (A, B]. Inside a
square window the primes p ≥ T cost at most W·B/T² in all: if
n² ≤ A < B < (n+1)², every quotient k = m/p² comes from at most one prime p,
since two of them would put two multiples of k at distance (2p+1)k > 2n apart
(`penalty_sum_le_split`).
-/

open Finset
namespace Legendre.P2.Greaves
namespace Params
variable (P : Params)

/-- The weight w is nondecreasing on the integers above z. -/
theorem w_mono (h : P.Admissible) {p q : ℕ} (hz : P.z ≤ p) (hpq : p ≤ q) : P.w p ≤ P.w q := by
  have hD := Real.log_pos h.one_lt_D
  have hzpos : 0 < P.z :=
    (Real.rpow_pos_of_pos (lt_trans zero_lt_one h.one_lt_D) P.V).trans_le h.lower
  have hp0 : (0 : ℝ) < p := hzpos.trans_le hz
  have ht : P.t p ≤ P.t q := by
    unfold t
    exact div_le_div_of_nonneg_right (Real.log_le_log hp0 (by exact_mod_cast hpq)) hD.le
  have ht0 : 0 ≤ P.t p := by
    unfold t
    have : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hp0.ne')
    exact div_nonneg (Real.log_nonneg this) hD.le
  have hc : 0 ≤ 9 * (P.U - 1/3) := mul_nonneg (by norm_num) (sub_nonneg.mpr h.third_lt_U.le)
  unfold w
  refine min_le_min (by linarith) (min_le_min ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht 2) hc

/-- The penalty of m is at most the weight of the primes p ∈ [z, y) with p² ∣ m. -/
theorem penalty_le (h : P.Admissible) (m : ℕ) :
    P.penalty m ≤ ∑ p ∈ primesIn P.z P.y, if p ^ 2 ∣ m then P.w p else 0 := by
  have hnn : ∀ p ∈ primesIn P.z P.y, 0 ≤ if p ^ 2 ∣ m then P.w p else 0 := fun p hp => by
    split_ifs
    · exact P.w_nonneg h (mem_primesIn.mp hp).2.1
    · exact le_rfl
  unfold penalty
  split_ifs with hm
  · obtain ⟨hr, p, hp, hsq⟩ := hm
    obtain ⟨hpf, hzp, hpy⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hm0 : m ≠ 0 := (Nat.mem_primeFactors.mp hpf).2.2
    have hmin : m.minFac ≤ p := Nat.minFac_le_of_dvd hpr.two_le (Nat.dvd_of_mem_primeFactors hpf)
    have hm1 : m ≠ 1 := fun e =>
      hpr.one_lt.ne' (Nat.dvd_one.mp (e ▸ Nat.dvd_of_mem_primeFactors hpf))
    have hzmin : P.z ≤ m.minFac :=
      hr _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm1, Nat.minFac_dvd m, hm0⟩)
    have hmem : p ∈ primesIn P.z P.y := mem_primesIn.mpr ⟨hpr, hzp, hpy⟩
    calc P.w m.minFac ≤ P.w p := P.w_mono h hzmin hmin
      _ = if p ^ 2 ∣ m then P.w p else 0 := by rw [ite_eq_left_iff.mpr fun h' => absurd hsq h']
      _ ≤ _ := single_le_sum hnn hmem
  · exact sum_nonneg hnn

/-- If n² < p²k then 2n < (2p+1)k. -/
private theorem gap {n p k : ℕ} (hk : 1 ≤ k) (h : n ^ 2 < p ^ 2 * k) : 2 * n < (2 * p + 1) * k := by
  by_contra hc
  simp only [not_lt] at hc
  have h1 : p * k < n := by nlinarith
  have h2 : p ^ 2 * k ≤ (p * k) ^ 2 := by nlinarith
  have h3 : (p * k) ^ 2 < n ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
  omega

/-- In a window strictly inside (n², (n+1)²) two multiples p²k and p'²k of the
same quotient k come from the same prime. -/
private theorem same_prime {n A B p p' k : ℕ} (hA : n ^ 2 ≤ A) (hB : B < (n + 1) ^ 2)
    (hk : 1 ≤ k) (hm : p ^ 2 * k ∈ Ioc A B) (hm' : p' ^ 2 * k ∈ Ioc A B) (hpp : p ≤ p') :
    p = p' := by
  by_contra hne
  have hlt : p + 1 ≤ p' := by omega
  obtain ⟨h1, -⟩ := mem_Ioc.mp hm
  obtain ⟨-, h2⟩ := mem_Ioc.mp hm'
  have hg := gap hk (lt_of_le_of_lt hA h1)
  have hsq : p ^ 2 + 2 * p + 1 ≤ p' ^ 2 := by nlinarith
  have : p ^ 2 * k + (2 * p + 1) * k ≤ p' ^ 2 * k := by nlinarith
  have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  omega

/-- **Bad squares in a square window.** If n² ≤ A < B < (n+1)², the penalties on
(A, B] are at most Σ_{z ≤ p < T} w(p)·((B − A)/p² + 1) over the primes p < y,
plus W·B/T² for the primes p ≥ T. -/
theorem penalty_sum_le_split (h : P.Admissible) {n A B : ℕ} (hA : n ^ 2 ≤ A)
    (hB : B < (n + 1) ^ 2) (hAB : A ≤ B) {T : ℕ} (hT : 0 < T) :
    ∑ m ∈ Ioc A B, P.penalty m ≤
      ∑ p ∈ (primesIn P.z P.y).filter (· < T), P.w p * (((B - A : ℕ) : ℝ) / (p : ℝ) ^ 2 + 1) +
        P.W * ((B / T ^ 2 : ℕ) : ℝ) := by
  set Q := primesIn P.z P.y
  have hw : ∀ p ∈ Q, 0 ≤ P.w p := fun p hp => P.w_nonneg h (mem_primesIn.mp hp).2.1
  refine (sum_le_sum fun m _ => P.penalty_le h m).trans ?_
  rw [sum_comm, ← sum_filter_add_sum_filter_not Q (· < T)]
  refine add_le_add ?_ ?_
  · -- small primes: count the multiples of p²
    refine sum_le_sum fun p hp => ?_
    have hpQ := (mem_filter.mp hp).1
    have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have := (mem_primesIn.mp hpQ).1.pos; positivity
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm,
      Legendre.P2.Selberg.card_multiples A B _ hAB]
    refine mul_le_mul_of_nonneg_left ?_ (hw p hpQ)
    have hp1 : 0 < p ^ 2 := pow_pos (mem_primesIn.mp hpQ).1.pos 2
    have h1 : (B / p ^ 2) * p ^ 2 ≤ B := Nat.div_mul_le_self B (p ^ 2)
    have h2 : A < A / p ^ 2 * p ^ 2 + p ^ 2 := Nat.lt_div_mul_add hp1
    have h3 : (B / p ^ 2 - A / p ^ 2) * p ^ 2 ≤ B - A + p ^ 2 := by rw [Nat.sub_mul]; omega
    have key : ((B / p ^ 2 - A / p ^ 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 ≤ ((B - A : ℕ) : ℝ) + (p : ℝ) ^ 2 := by
      exact_mod_cast h3
    rw [div_add_one hp0.ne', le_div_iff₀ hp0]
    exact key
  · -- large primes: one prime per quotient k ≤ B/T²
    calc ∑ p ∈ Q with ¬ p < T, ∑ m ∈ Ioc A B, (if p ^ 2 ∣ m then P.w p else 0)
        ≤ ∑ p ∈ Q with ¬ p < T, ∑ m ∈ Ioc A B, (if p ^ 2 ∣ m then P.W else 0) :=
          sum_le_sum fun p _ => sum_le_sum fun m _ => by
            split_ifs
            · exact P.w_le_W p
            · exact le_rfl
      _ = P.W * (((Q.filter (¬ · < T)).sigma fun p => (Ioc A B).filter (p ^ 2 ∣ ·)).card : ℝ) := by
          rw [card_sigma, Nat.cast_sum, mul_sum]
          refine sum_congr rfl fun p _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ P.W * ((B / T ^ 2 : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (P.W_pos h).le
          have hinj : Set.InjOn (fun x : (_ : ℕ) × ℕ => x.2 / x.1 ^ 2)
              ((Q.filter (¬ · < T)).sigma fun p => (Ioc A B).filter (p ^ 2 ∣ ·) : Set _) := by
            rintro ⟨p, m⟩ hx ⟨p', m'⟩ hx' he
            simp only [mem_coe, mem_sigma, mem_filter] at hx hx' he
            obtain ⟨-, hm, ⟨k, rfl⟩⟩ := hx
            obtain ⟨-, hm', ⟨k', rfl⟩⟩ := hx'
            have hp0 : 0 < p ^ 2 := pow_pos (Nat.pos_of_ne_zero fun h0 => by
              simp [h0] at hm) 2
            have hp0' : 0 < p' ^ 2 := pow_pos (Nat.pos_of_ne_zero fun h0 => by
              simp [h0] at hm') 2
            rw [Nat.mul_div_cancel_left k hp0, Nat.mul_div_cancel_left k' hp0'] at he
            subst he
            have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by
              simp [h0] at hm
            have hpp : p = p' := by
              rcases le_total p p' with hle | hle
              · exact same_prime hA hB hk hm hm' hle
              · exact (same_prime hA hB hk hm' hm hle).symm
            subst hpp
            rfl
          calc (((Q.filter (¬ · < T)).sigma fun p => (Ioc A B).filter (p ^ 2 ∣ ·)).card : ℝ)
              = ((((Q.filter (¬ · < T)).sigma fun p => (Ioc A B).filter (p ^ 2 ∣ ·)).image
                  fun x : (_ : ℕ) × ℕ => x.2 / x.1 ^ 2).card : ℝ) := by
                rw [card_image_of_injOn hinj]
            _ ≤ ((Icc 1 (B / T ^ 2)).card : ℝ) := by
                refine Nat.cast_le.mpr (card_le_card fun k hk => ?_)
                obtain ⟨⟨p, m⟩, hx, rfl⟩ := mem_image.mp hk
                simp only [mem_sigma, mem_filter, mem_Ioc] at hx
                obtain ⟨⟨-, hpT⟩, ⟨hAm, hmB⟩, hdvd⟩ := hx
                have hTp : T ≤ p := not_lt.mp hpT
                have hp0 : 0 < p ^ 2 := pow_pos (lt_of_lt_of_le hT hTp) 2
                refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp0).mpr ?_, ?_⟩
                · rw [one_mul]; exact Nat.le_of_dvd (lt_of_le_of_lt (Nat.zero_le _) hAm) hdvd
                · calc m / p ^ 2 ≤ B / p ^ 2 := Nat.div_le_div_right hmB
                    _ ≤ B / T ^ 2 := Nat.div_le_div_left (Nat.pow_le_pow_left hTp 2) (pow_pos hT 2)
            _ = ((B / T ^ 2 : ℕ) : ℝ) := by rw [Nat.card_Icc]; simp

end Params
end Legendre.P2.Greaves
