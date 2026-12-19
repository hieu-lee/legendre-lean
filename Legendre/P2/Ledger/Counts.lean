import Legendre.P2.Capacity.Sieve
import Legendre.P2.Greaves.Ledger
import Legendre.P2.Selberg.Gram

/-!
# Capacity bounds for the counts of the Greaves ledger

The ledger identity `Legendre.P2.Greaves.sum_hstar`, summed over S translates
(a+s, b+s] of an interval of length H = b − a ≤ 4S, has three kinds of
sifted counts. The capacity sieve (`Legendre.P2.Capacity.sieve_lower`,
`sieve_upper`) bounds each of them by its main term times a checkpoint price:

* the root count, free of the primes below Z, from below (`root_lower`);
* the count on the quotients by a marked prime p, from below
  (`marked_lower`);
* the charges of an outer prime q, from above, through `sum_charge`
  (`outer_upper`), or through one Selberg square on the squarefree d < R with
  primes below c ≤ m(q), whose remainder is bounded by its pair masses and whose
  underpaid marked primes are priced by the capacity sieve (`outer_square_upper`).
-/

open Finset
namespace Legendre.P2.Ledger
open Legendre.P2.Greaves Legendre.P2.Capacity

/-- The summed main term S·H/d with the price of level k at scale 10¹². -/
noncomputable def priced (S H d : ℕ) (x : ℕ) : ℝ := (S * H / d : ℝ) * (x / 1000000000000)

private theorem below_top {u : ℝ} {top : ℕ} (hu : u ≤ top) :
    ∀ p ∈ primesBelow u, p.Prime ∧ p < top := fun p hp => by
  obtain ⟨hpr, -, hlt⟩ := mem_primesIn.mp hp
  exact ⟨hpr, by exact_mod_cast hlt.trans_le hu⟩

private theorem above_top {u : ℝ} {top : ℕ} (hu : (top : ℝ) ≤ u) :
    ∀ p, p.Prime → p < top → p ∈ primesBelow u := fun p hp hlt =>
  mem_primesIn.mpr ⟨hp, Nat.cast_nonneg _, lt_of_lt_of_le (by exact_mod_cast hlt) hu⟩

/-- **Root count.** For a checkpoint at top ≥ Z and 2^k ≤ 32H. -/
theorem root_lower {top : ℕ} {v : Array SieveEntry} (hv : SieveValid top v) {Z : ℝ}
    (hZ : Z ≤ top) {a b S k : ℕ} (hab : a < b) (hS : b - a ≤ 4 * S) (hk : k < 85)
    (hcap : 2 ^ k ≤ 32 * (b - a)) :
    priced S (b - a) 1 (v[k]!).lo ≤
      ∑ s ∈ range S, ((Legendre.Rough.sift (primesBelow Z) (a + s) (b + s)).card : ℝ) := by
  have h := sieve_lower hv (primesBelow Z) (below_top hZ) hab one_pos hS hk (by simpa using hcap)
  simpa only [Nat.div_one, priced] using h

/-- **Marked count.** For a prime p, a checkpoint at top ≥ Z and 2^k·p ≤ 32H. -/
theorem marked_lower {top : ℕ} {v : Array SieveEntry} (hv : SieveValid top v) {Z : ℝ}
    (hZ : Z ≤ top) {a b S k p : ℕ} (hp : 0 < p) (hab : a < b) (hS : b - a ≤ 4 * S)
    (hk : k < 85) (hcap : 2 ^ k * p ≤ 32 * (b - a)) :
    priced S (b - a) p (v[k]!).lo ≤
      ∑ s ∈ range S, ((Legendre.Rough.sift (primesBelow Z) ((a + s) / p) ((b + s) / p)).card : ℝ) :=
  sieve_lower hv (primesBelow Z) (below_top hZ) hab hp hS hk hcap

/-- **Outer charges.** For an outer prime q ≥ z of an admissible ledger, with a
checkpoint at top ≤ m(q) for the unmarked count (level k, 2^k·q ≤ 32H) and a
checkpoint at top' ≤ q for the counts with a marked prime p (level kp p,
2^{kp p}·q·p ≤ 32H), the charges of q summed over the translates are at most
C_q·(S·H/q)·hi_k + Σ_{z ≤ p < m(q)} w(p)·(S·H/(q·p))·hi'_{kp p}. -/
theorem outer_upper (P : Params) (h : P.Admissible) {q : ℕ} (hq : q.Prime)
    {top top' : ℕ} {v v' : Array SieveEntry} (hv : SieveValid top v) (hv' : SieveValid top' v')
    (htop : (top : ℝ) ≤ P.cut q) (htop' : top' ≤ q) {a b S k : ℕ} (kp : ℕ → ℕ)
    (hab : a < b) (hS : b - a ≤ 4 * S) (hk : k < 85) (hcap : 2 ^ k * q ≤ 32 * (b - a))
    (hkp : ∀ p ∈ primesIn P.z (P.cut q), kp p < 85 ∧ 2 ^ kp p * (q * p) ≤ 32 * (b - a)) :
    ∑ s ∈ range S, ∑ r ∈ Ioc ((a + s) / q) ((b + s) / q), P.charge r q ≤
      P.C q * priced S (b - a) q (v[k]!).hi +
        ∑ p ∈ primesIn P.z (P.cut q), P.w p * priced S (b - a) (q * p) (v'[kp p]!).hi := by
  simp only [sum_charge P (_ + _) (_ + _) q, sum_add_distrib, ← mul_sum]
  rw [sum_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (sieve_upper hv _ (above_top htop) hab hq.pos hS hk hcap) (P.C_nonneg q)) ?_
  refine sum_le_sum fun p hp => ?_
  rw [← mul_sum]
  obtain ⟨hpr, hzp, -⟩ := mem_primesIn.mp hp
  obtain ⟨hk', hcap'⟩ := hkp p hp
  exact mul_le_mul_of_nonneg_left
    (sieve_upper hv' _ (above_top (by exact_mod_cast htop')) hab (Nat.mul_pos hq.pos hpr.pos) hS
      hk' hcap')
    (P.w_nonneg h hzp)

/-- **Outer charges by a Selberg square.** For an outer prime q ∈ [z, y), the
support D of the squarefree d < R (R > 1) with primes below c ≤ m(q), and
K ≥ C_q, the charges of q summed over the translates are at most
K·(S·H/(q·G) + min(q/4·M₁, S·M₀)/G²) plus, for each marked prime p ∈ [z, c), the
unpaid weight max(0, w(p) − K(1 + λ_p)²) times the capacity price of the pair
count, from a checkpoint at top' ≤ q (level kp p, 2^{kp p}·q·p ≤ 32H). Here
G = G(D), M_j = `pairMass` D j and λ the Selberg weights of D. -/
theorem outer_square_upper (P : Params) (h : P.Admissible) {q : ℕ} (hq : q.Prime)
    (hzq : P.z ≤ q) (hqy : (q : ℝ) < P.y) {R c : ℝ} (hR : 1 < R) (hc : c ≤ P.cut q)
    {K : ℝ} (hK : P.C q ≤ K) {top' : ℕ} {v' : Array SieveEntry} (hv' : SieveValid top' v')
    (htop' : top' ≤ q) {a b S : ℕ} (kp : ℕ → ℕ) (hab : a < b) (hS : b - a ≤ 4 * S)
    (hkp : ∀ p ∈ primesIn P.z c, kp p < 85 ∧ 2 ^ kp p * (q * p) ≤ 32 * (b - a)) :
    ∑ s ∈ range S, ∑ r ∈ Ioc ((a + s) / q) ((b + s) / q), P.charge r q ≤
      K * (S * (b - a : ℕ) / (q * Legendre.P2.Selberg.gram (Legendre.P2.Selberg.support R c)) +
        min ((q : ℝ) / 4 * Legendre.P2.Selberg.pairMass (Legendre.P2.Selberg.support R c) 1)
          (S * Legendre.P2.Selberg.pairMass (Legendre.P2.Selberg.support R c) 0) /
          Legendre.P2.Selberg.gram (Legendre.P2.Selberg.support R c) ^ 2) +
      ∑ p ∈ primesIn P.z c, max 0 (P.w p -
          K * (1 + Legendre.P2.Selberg.weight (Legendre.P2.Selberg.support R c) p) ^ 2) *
        priced S (b - a) (q * p) (v'[kp p]!).hi := by
  open Legendre.P2.Selberg in
  set D := support R c
  have h1 : 1 ∈ D := support_one_mem hR
  refine (Legendre.P2.Greaves.outer_charge P h hq hzq hqy D h1 support_closed support_squarefree
    support_primes hc hK a b S
    (outer_square_moment D h1 support_closed support_squarefree hq.pos hab.le S)).trans ?_
  refine add_le_add le_rfl (sum_le_sum fun p hp => ?_)
  obtain ⟨hpr, -, -⟩ := mem_primesIn.mp hp
  obtain ⟨hk', hcap'⟩ := hkp p hp
  exact mul_le_mul_of_nonneg_left
    (sieve_upper hv' _ (above_top (by exact_mod_cast htop')) hab (Nat.mul_pos hq.pos hpr.pos) hS
      hk' hcap')
    (le_max_left _ _)

end Legendre.P2.Ledger
