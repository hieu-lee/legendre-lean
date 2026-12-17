import Legendre.TripleAbel
import Legendre.TripleBudget

/-! # A squarefree three-almost-prime in every square window -/
namespace Legendre.Triple
open Finset Rough Repeated WeightedShell WeightedLabels Profile Block

private theorem density_floor {k : ℕ} (hk : 16 ≤ k) :
    (1000:ℚ) ≤ 2^k*density (through (2^k)) := by
  have h := Level.ratio (by decide : 10 ≤ 16)
  have h0 := euler_small.2.2.2
  have hh : (1000:ℚ) ≤ 2^16*density (through (2^16)) := by
    norm_num at h ⊢
    linarith only [h,h0]
  have h1 := density_growth (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  push_cast at h1
  exact hh.trans h1

private theorem clean_estimate {n t l : ℕ} (hl : 25 ≤ l) (ht : 10*l ≤ t+10)
    (hn : 2^t ≤ n) : lowerOK n (l+1) (978/1000) := by
  have hsize : 16*(2^(l+1))^3 ≤ n := by
    refine le_trans ?_ ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 4+(l+1)*3 ≤ t)).trans hn)
    rw [pow_add (2:ℕ) 4, pow_mul]
    exact le_rfl
  have hx : (2:ℚ)^(t+1) ≤ 2*n := by
    have hh : 2^(t+1) ≤ 2*n := by rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ hn
    exact_mod_cast hh
  have h1 := (signed (by omega : 10 ≤ l+1) (t+1) _ _ _ (by omega)
    (aligned_square n) hx).2
  rw [discrepancy,Nat.cast_add_one,Nat.cast_add_one,add_sub_cancel_right] at h1
  have hl' : (25:ℚ) ≤ l := by exact_mod_cast hl
  have ht' : 10*(l:ℚ) ≤ t+10 := by exact_mod_cast ht
  have hs : (32:ℚ)/5 ≤ (t+1)/(3/2*(l:ℚ)) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  have h2 := (lower_anti (by norm_num : (0:ℚ) < 32/5) hs).trans
    (by decide +kernel : lower (32/5) ≤ 21/1000)
  have hn0 := lt_of_lt_of_le (by positivity : 0 < 2^t) hn
  have h3 := mul_le_mul_of_nonneg_right h2 (main_pos hn0 (l+1)).le
  have h4 : (1-21/1000)*main n (l+1) ≤ (pool n (l+1)).card := by
    unfold main pool at *
    linarith only [h1,h3]
  exact to_clean (by omega) hsize (density_floor (by omega)) h4 (by norm_num) (by norm_num)

private theorem extract {n t l : ℕ} (hl : 25 ≤ l) (ht : 10*l ≤ t+10) (hu : t ≤ 10*l)
    (hn : 2^t ≤ n) (hn' : n < 2^(t+1)) :
    ∃ m ∈ clean n (2^(l+1)), m.primeFactorsList.length ≤ 3 := by
  have hn0 := lt_of_lt_of_le (by positivity : 0 < 2^t) hn
  have hr : (n+1)^2 ≤ 2^(2*(t+1)) := by
    rw [mul_comm 2,pow_mul]
    exact Nat.pow_le_pow_left hn' 2
  exact select (r := 3) hn0 hr (clean_estimate hl ht hn) (charge (by omega : 9 ≤ l) hu hn)
    (by omega) (by push_cast; convert profit hl ht hu using 1; norm_num)

private theorem block_extract {n k b e : ℕ} (h : valid k b e)
    (hn : 2^b ≤ n) (hu : n < 2^(e+1)) :
    ∃ m ∈ clean n (2^k), m.primeFactorsList.length ≤ 3 := by
  obtain ⟨hs,_,_,hr,hp⟩ := h
  have hn0 := lt_of_lt_of_le (by positivity : 0 < 2^b) hn
  have hr' : (n+1)^2 ≤ 2^(2*(e+1)) := by
    rw [mul_comm 2,pow_mul]
    exact Nat.pow_le_pow_left hu 2
  refine select (r := 3) hn0 hr' (root hn hs) (bill hs hn) hr ?_
  have hq : (total k b:ℚ) < 5*(gain k:ℚ)*((4*b-2*(e+1):ℕ):ℚ) := by
    exact_mod_cast hp
  rw [Nat.cast_sub hr] at hq
  push_cast at hq ⊢
  linarith only [hq]

/-- Every open square window contains a squarefree number with at most
three prime factors, all strictly larger than the tenth root of its index. -/
theorem squarefree_P3 (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ Squarefree m ∧ n < m.minFac^10 ∧
      m.primeFactorsList.length ≤ 3 := by
  by_cases h : n ≤ 65536
  · obtain ⟨p,hp,lo,hi⟩ := Legendre.holdsAt_up_to_65536 n hn h
    refine ⟨p,lo,hi,?_,?_,?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList hp.ne_zero,
        Nat.primeFactorsList_prime hp]
      simp
    · rw [hp.minFac_eq]
      exact ((Nat.le_self_pow (by decide : 2 ≠ 0) n).trans_lt lo).trans_le
        (Nat.le_pow (by decide))
    · rw [Nat.primeFactorsList_prime hp]
      simp
  let t := Nat.log 2 n
  have ht : 16 ≤ t := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^16 ≤ n)
  have hlo : 2^t ≤ n := Nat.pow_log_le_self _ (by omega)
  have hhi : n < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have witness : ∃ k : ℕ, t < 10*k ∧ ∃ m ∈ clean n (2^k), m.primeFactorsList.length ≤ 3 := by
    by_cases ht' : t < 240
    · obtain ⟨k,b,e,hv,hb,he⟩ := calibrated ht ht'
      have hu : n < 2^(e+1) := hhi.trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ he))
      exact ⟨k,he.trans_lt hv.2.2.1,
        block_extract hv ((Nat.pow_le_pow_right (by decide) hb).trans hlo) hu⟩
    let l := (t+10)/10
    have hl : 25 ≤ l := by unfold l; omega
    have ht0 : 10*l ≤ t+10 := by unfold l; omega
    have ht1 : t ≤ 10*l := by unfold l; omega
    exact ⟨l+1,by omega,extract hl ht0 ht1 hlo hhi⟩
  obtain ⟨k,hk,m,hm,hf⟩ := witness
  obtain ⟨hs,hsq⟩ := mem_filter.mp hm
  obtain ⟨hi,havoid⟩ := mem_filter.mp hs
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hi
  have hp := Nat.minFac_prime (by nlinarith : m ≠ 1)
  have hl : 2^k < m.minFac := by
    by_contra! hle
    exact havoid m.minFac (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hle⟩,hp⟩) (Nat.minFac_dvd m)
  have hsize : n < (2^k)^10 := by
    rw [← pow_mul, mul_comm k]
    exact hhi.trans_le (Nat.pow_le_pow_right (by decide) hk)
  exact ⟨m,lo,by nlinarith,hsq,hsize.trans_le (Nat.pow_le_pow_left hl.le _),hf⟩

end Legendre.Triple
