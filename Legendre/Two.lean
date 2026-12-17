import Legendre.P2Weights

/-!
# Many squarefree two-almost-primes in every large square window

The dyadic bilinear discrepancy estimate allows the cofactor sieve to
work beyond the length of one quotient interval. The resulting signed
profile pays for every label with at least three prime factors. This
leaves primes and products of two distinct primes, both with least prime
factor greater than the fourth root of the square-window index.
-/

open Finset
namespace Legendre.Two
open Rough WeightedLabels

/-- At most two prime factors counted with multiplicity, no repeats,
and all factors strictly above the fourth root of n. -/
def IsRoughP2 (n m : ℕ) : Prop :=
  Squarefree m ∧ m.primeFactorsList.length ≤ 2 ∧ n < m.minFac ^ 4

instance instDecidableRoughP2 (n m : ℕ) : Decidable (IsRoughP2 n m) := by
  unfold IsRoughP2
  infer_instance

/-- All qualifying integers strictly between the two squares. -/
def good (n : ℕ) := (Ioo (n^2) ((n+1)^2)).filter (IsRoughP2 n)

private theorem extract {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hu : n < 2^(10001*k))
    {A : Finset ℕ}
    (ha : ∀ m ∈ A, n^2 < m ∧ m < (n+1)^2 ∧ Squarefree m ∧
      ∀ p ∈ through (2^(2501*k)), ¬p ∣ m)
    {M : ℚ} (h₁ : (971/1000:ℚ)*M ≤ A.card)
    (h₂ : ((∑ m ∈ A, loss (2501*k) (9640*k) m : ℕ):ℚ) ≤ (9640:ℚ)*k*(7/8)*M) :
    M ≤ 40 * ((good n).card:ℚ) := by
  let B := A.filter (fun m => ¬m.primeFactorsList.length ≤ 2)
  have hc : 8918*k*B.card ≤ ∑ m ∈ A, loss (2501*k) (9640*k) m := by
    refine excess (R:=20002*k) (by omega) ?_
    intro m h
    obtain ⟨_,hh,hs,hav⟩ := ha m h
    refine ⟨hs,hav,hh.le.trans ?_⟩
    rw [show 20002*k=10001*k*2 by omega,pow_mul]
    exact Nat.pow_le_pow_left hu 2
  have hc' : (8918:ℚ)*k*B.card ≤ ((∑ m ∈ A, loss (2501*k) (9640*k) m : ℕ):ℚ) :=
    by exact_mod_cast hc
  have hb : (8918:ℚ)*B.card ≤ 8435*M := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hk : 0 < (k:ℚ))
    linarith only [hc',h₂]
  have hsub : A.filter (fun m => m.primeFactorsList.length ≤ 2) ⊆ good n := by
    intro m h
    obtain ⟨hA,hfew⟩ := mem_filter.mp h
    obtain ⟨hl,hh,hs,hav⟩ := ha m hA
    refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl,hh⟩,hs,hfew,?_⟩
    have hmin : 2^(2501*k) < m.minFac := by
      have hm : 1 < m := (Nat.one_le_pow _ _ hn).trans_lt hl
      have hp := Nat.minFac_prime hm.ne'
      by_contra! h
      exact hav _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,h⟩,hp⟩) (Nat.minFac_dvd m)
    refine hu.trans_le (le_trans ?_ (Nat.pow_le_pow_left hmin.le 4))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : ((A.filter (fun m => m.primeFactorsList.length ≤ 2)).card:ℚ) + B.card = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=A) (fun m => m.primeFactorsList.length ≤ 2)
  have hgood : ((A.filter (fun m => m.primeFactorsList.length ≤ 2)).card:ℚ) ≤ (good n).card :=
    by exact_mod_cast card_le_card hsub
  linarith only [h₁,hb,he,hgood]

/-- Every sufficiently large square window contains at least
n/(7 floor(log₂ n)) distinct squarefree integers with at most two
prime factors, all of which satisfy p⁴ > n. -/
theorem many_squarefree_P2 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ≤ 7 * Nat.log 2 n * (good n).card := by
  obtain ⟨K,h⟩ := weighted_labels
  refine ⟨2^(10000*(K+1000000000)),?_⟩
  intro n hn
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  let k := Nat.log 2 n / 10000
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hk : K+1000000000 ≤ k := by unfold k; omega
  have ht₁ : 10000*k ≤ Nat.log 2 n := by unfold k; omega
  have ht₂ : Nat.log 2 n+1 ≤ 10001*k := by unfold k; omega
  have hl : 2^(10000*k) ≤ n := Nat.pow_le_of_le_log hn0.ne' ht₁
  have hu : n < 2^(10001*k) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le (Nat.pow_le_pow_right (by decide) ht₂)
  let S := through (2^(2501*k))
  let A := (sift S (n^2) (n^2+2*n)).filter Squarefree
  let M := (2:ℚ)*n*density S
  obtain ⟨h₁,h₂⟩ := h k n (by omega) hl hu
  have hc : M ≤ 40*((good n).card:ℚ) := by
    refine extract (by omega) hn0 hu (A:=A) ?_ h₁ h₂
    intro m h
    obtain ⟨hh,hs⟩ := mem_filter.mp h
    obtain ⟨hl,hav⟩ := mem_filter.mp hh
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hl
    exact ⟨hl,by rw [show (n+1)^2=n^2+2*n+1 by ring]; omega,hs,hav⟩
  apply Mertens.count_of_cost (d:=20) (z:=2501) (k:=k) (by omega) ht₁ (by decide)
  dsimp only [M,S] at hc
  norm_num only [Nat.cast_ofNat]
  linarith only [hc]

/-- A direct strict-interval consequence of the quantitative result. -/
theorem eventual_squarefree_P2 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ IsRoughP2 n m := by
  obtain ⟨N,h⟩ := many_squarefree_P2
  refine ⟨N+1,?_⟩
  intro n hn
  have hc : 0 < (good n).card := by
    by_contra! he
    have hh := h n (by omega)
    rw [show (good n).card = 0 by omega,mul_zero] at hh
    omega
  obtain ⟨m,hm⟩ := card_pos.mp hc
  obtain ⟨hI,hg⟩ := mem_filter.mp hm
  exact ⟨m,(mem_Ioo.mp hI).1,(mem_Ioo.mp hI).2,hg⟩

end Legendre.Two
