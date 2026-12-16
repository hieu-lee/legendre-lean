import Legendre.PrecisionSieve
import Legendre.Repeated
import Legendre.Research

/-!
# Many squarefree seven-almost-primes in every sufficiently large square window

An elementary binomial lower bound on prime mass, compared with an upper
bound for our sifted set on a longer interval, supplies the required lower
bound on its density. The very same density controls every translated short
interval. We then subtract all second-layer incidences simultaneously.
-/

open Finset
namespace Legendre.PrecisionSieve
open Legendre.Rough Legendre.Repeated

private theorem scale {k : ℕ} (hk : 20 ≤ k) : 2880 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private theorem mask {k p : ℕ} (h : p ∈ through (2^k)) : p.Prime ∧ p ≤ 2^k :=
  ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩

private def count (k a x : ℕ) := (sift (through (2^k)) a (a+x)).card
private def ratio (k : ℕ) := density (through (2^k))

private theorem band_le {k y : ℕ} (h : 2^k ≤ y) :
    (bandPrimes y).card ≤ count k 0 ((2*y)^2) := by
  refine card_le_card ?_
  intro p hp
  obtain ⟨hh,hp⟩ := mem_filter.mp hp
  obtain ⟨lo,hi⟩ := mem_Ioo.mp hh
  have he : 2^k < p := (h.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans_lt lo
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,by rw [zero_add]; exact hi.le⟩, ?_⟩
  intro q hq hd
  obtain ⟨hq',hu⟩ := mask hq
  have hqp := (Nat.prime_dvd_prime_iff_eq hq' hp).mp hd
  omega

private theorem density_from_band {k y : ℕ} (hk : 20 ≤ k) (hy : y = 2 ^ (2*k))
    (hupper : (count k 0 ((2*y)^2) : ℚ) ≤ 2 * ((2*y)^2 : ℕ) * ratio k) :
    1 ≤ 48 * (k : ℚ) * ratio k := by
  have hky : 2 ^ k ≤ y := by
    rw [hy]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hsize := (scale hk).trans hky
  have hband := band_lower_bound (x := y) (r := 2*k) (by omega) hy.le
  let c := count k 0 ((2*y)^2)
  have hlow : y ^ 2 ≤ 6 * k * c := by
    have h₀ : 2 * (2*k + 1) * (1+y) ≤ y ^ 2 := by
      have h := Nat.mul_le_mul_right y (show 4*(2*k+1) ≤ y by omega)
      have h' := Nat.mul_le_mul_right (2*(2*k+1)) (show 1 ≤ y by omega)
      linarith only [h,h']
    have h₁ : 2 * (2*k+1) * (bandPrimes y).card ≤ 6 * k * c :=
      Nat.mul_le_mul (by omega) (band_le hky)
    linarith only [hband,h₀,h₁]
  have hlow' : (y : ℚ)^2 ≤ 6 * k * (c : ℚ) := by exact_mod_cast hlow
  have hupper' : (c : ℚ) ≤ 2 * (2*(y:ℚ))^2 * ratio k := by
    simpa only [c, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hupper
  have hp : (0 : ℚ) < y := by exact_mod_cast (show 0 < y by omega)
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith only [hlow', mul_le_mul_of_nonneg_left hupper' (Nat.cast_nonneg (α := ℚ) k)]

private theorem cleanup {n k : ℕ} (hk : 20 ≤ k) (hsize : (2^k)^3 ≤ n)
    (hden : 1 ≤ 48 * (k:ℚ) * ratio k)
    (hlo : (2*n : ℕ) * ratio k ≤ 15 * (count k (n^2) (2*n) : ℚ)) :
    n ≤ 720 * k * (clean n (2^k)).card := by
  let z := 2 ^ k
  let r := (hits n z n).card
  let c := (clean n z).card
  have hs : count k (n^2) (2*n) ≤ c + r :=
    (card_le_card (lost_covered n z)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hl : 2 * n ≤ 720 * k * count k (n^2) (2*n) := by
    have hl' : 2 * (n:ℚ) ≤ 720 * k * (count k (n^2) (2*n) : ℚ) := by
      push_cast at hlo
      linarith only [mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg (α := ℚ) n),
        mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℚ) k)]
    exact_mod_cast hl'
  have hr : z * r ≤ 4 * n := by
    have h := joint_bound n z (by unfold z; positivity)
    change z * r ≤ 3 * n + z^3 at h
    change z^3 ≤ n at hsize
    omega
  have hp := (Nat.mul_le_mul_right r (scale hk)).trans hr
  have hq := hl.trans (Nat.mul_le_mul_left (720*k) hs)
  change n ≤ 720 * k * c
  linarith only [hp,hq]

/-- Every label retained by the final mask is squarefree and has at most
seven prime factors counted with multiplicity. -/
private theorem properties {n k m : ℕ} (hn : 1 ≤ n) (hk : 20 ≤ k)
    (hu : n < (2^k)^4) (hm : m ∈ clean n (2^k)) :
    n^2 < m ∧ m < (n+1)^2 ∧ Squarefree m ∧ n < m.minFac^4 ∧
      m.primeFactorsList.length ≤ 7 := by
  obtain ⟨hl,hs⟩ := mem_filter.mp hm
  obtain ⟨hi,hp⟩ := mem_filter.mp hl
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hi
  have hpos : 1 < m := by nlinarith
  have hprime : ∀ p : ℕ, p.Prime → p ∣ m → 2^k < p := by
    intro p hq hd
    exact Nat.lt_of_not_ge (fun h => hp p (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hq.pos,h⟩,hq⟩) hd)
  have hmin := hprime _ (Nat.minFac_prime hpos.ne') (Nat.minFac_dvd m)
  have hhi : m < (n+1)^2 := by nlinarith
  refine ⟨lo,hhi,hs,hu.trans_le (Nat.pow_le_pow_left hmin.le _),?_⟩
  have hm0 : m ≠ 0 := by omega
  have hlower := List.pow_card_le_prod m.primeFactorsList (2^k) (fun p h =>
    (hprime p (Nat.prime_of_mem_primeFactorsList h) (Nat.dvd_of_mem_primeFactorsList h)).le)
  rw [Nat.prod_primeFactorsList hm0] at hlower
  have hlt : (2^k)^m.primeFactorsList.length < (2^k)^8 := by
    have ht := (hlower.trans_lt hhi).trans_le (Nat.pow_le_pow_left hu 2)
    rwa [← pow_mul (2^k) 4 2] at ht
  have hbase : 1 < (2:ℕ)^k := by have := scale hk; omega
  exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ hbase).mp hlt)

/-- The target set uses no hidden sieve parameters. -/
def seven (n : ℕ) :=
  (Ioo (n^2) ((n+1)^2)).filter fun m =>
    Squarefree m ∧ n < m.minFac ^ 4 ∧ m.primeFactorsList.length ≤ 7

/-- At least n / (180 (floor(log₂ n) + 4)) squarefree seven-almost-primes
in *every* sufficiently large square window. All their prime factors exceed
the fourth root of n. -/
theorem many_squarefree_seven : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    n ≤ 180 * (Nat.log 2 n + 4) * (seven n).card := by
  obtain ⟨H,h⟩ := sift_bounds
  refine ⟨2 ^ (80 * (H + 4)), ?_⟩
  intro n hn
  have hn' : 1 ≤ n := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans hn
  have hscale := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  let k := Nat.log 2 n / 4 + 1
  have hk : 20 ≤ k := by unfold k; omega
  have hbudget : 2 ^ (H + k * 79 / 20) ≤ n := by
    apply Nat.pow_le_of_le_log (by omega)
    unfold k
    omega
  have hcube : (2^k)^3 ≤ n := by
    rw [← Nat.pow_mul]
    apply Nat.pow_le_of_le_log (by omega)
    unfold k
    omega
  have hquart : n < (2^k)^4 := by
    rw [← Nat.pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
  let y := 2 ^ (2*k)
  have hy : 2 ^ (H + k * 79 / 20) ≤ (2*y)^2 := by
    refine hbudget.trans (hquart.le.trans ?_)
    have he : (2^k)^4 = y^2 := by
      unfold y
      rw [← Nat.pow_mul, ← Nat.pow_mul, show k * 4 = 2 * k * 2 by ring]
    rw [he]
    exact Nat.pow_le_pow_left (by omega) _
  have hmass := (h k hk 0 ((2*y)^2) hy (through (2^k)) (fun _ hp => mask hp)).2
  have hden := density_from_band hk (y := y) rfl hmass
  have hlo := (h k hk (n^2) (2*n) (by omega) (through (2^k)) (fun _ hp => mask hp)).1
  have hc := cleanup hk hcube hden hlo
  have hs : clean n (2^k) ⊆ seven n := by
    intro m hm
    obtain ⟨lo,hi,hprops⟩ := properties hn' hk hquart hm
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,hi⟩,hprops⟩
  exact hc.trans (Nat.mul_le_mul (by unfold k; omega) (card_le_card hs))

/-- The eventual existence assertion without auxiliary arithmetic hypotheses. -/
theorem eventual_squarefree_seven : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ Squarefree m ∧ n < m.minFac^4 ∧
      m.primeFactorsList.length ≤ 7 := by
  obtain ⟨N,h⟩ := many_squarefree_seven
  refine ⟨N+1, ?_⟩
  intro n hn
  have hp : (seven n).Nonempty := by
    apply card_pos.mp
    exact Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by omega : 0 < n) (h n (by omega)))
  obtain ⟨m,hm⟩ := hp
  obtain ⟨hi,hp⟩ := mem_filter.mp hm
  obtain ⟨lo,hi⟩ := mem_Ioo.mp hi
  exact ⟨m,lo,hi,hp⟩

end Legendre.PrecisionSieve

