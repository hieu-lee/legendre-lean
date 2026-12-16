import Legendre.Density
import Mathlib.Combinatorics.Additive.Corner.Roth

/-!
# Recurring arithmetic progressions of prime-rich square windows

A common step can be fixed *before* specifying the height and the required
number of primes per window. For any requested scale s ≥ 1, this step may be
chosen to be a multiple of s, bounded by an absolute constant times s.

The progression is in the window **indices**, not in the prime witnesses.
The constant from Roth's theorem is effective but enormous.
-/

namespace Legendre.Density
open Finset

/-- An explicit absolute bound on the step multiplier, independent of the scale. -/
noncomputable def progressionBound : ℕ := cornersTheoremBound ((1 / 384 : ℝ) / 3) + 1

private lemma bound_pos : 0 < progressionBound := Nat.succ_pos _

private lemma dense_roth {B : ℕ} (hB : cornersTheoremBound ((1/384 : ℝ) / 3) ≤ B)
    {A : Finset ℕ} (hA : A ⊆ range B)
    (hd : B ≤ 384 * A.card) :
    ∃ a d : ℕ, d ∈ Ioc 0 B ∧ a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A := by
  have he : (1 / 384 : ℝ) * B ≤ A.card := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by norm_num), mul_comm]
    exact_mod_cast hd
  have h := roth_3ap_theorem_nat (1 / 384) (by norm_num) hB A hA he
  by_contra hv
  apply h
  intro a ha b hb c hc heq
  change a ∈ A at ha
  change b ∈ A at hb
  change c ∈ A at hc
  have hb' := mem_range.mp (hA hb)
  by_contra hne
  apply hv
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨a, b-a, mem_Ioc.mpr (by omega), ha,
      by rwa [show a + (b - a) = b by omega],
      by rwa [show a + 2 * (b - a) = c by omega]⟩
  · exact ⟨c, b-c, mem_Ioc.mpr (by omega), hc,
      by rwa [show c + (b - c) = b by omega],
      by rwa [show c + 2 * (b - c) = a by omega]⟩

/-- Group indices by their residue modulo s and a block of consecutive quotients. -/
private lemma dense_block {s x B : ℕ} (hB : 0 < B) (hs : 0 < s) (hx : s * B ≤ x)
    {S : Finset ℕ} (hS : S ⊆ range (2*x)) (hd : x ≤ 128 * S.card) :
    ∃ u : ℕ, ∃ A : Finset ℕ, A ⊆ range B ∧
      B ≤ 384 * A.card ∧ ∀ a ∈ A, u + s * a ∈ S := by
  let t := range s ×ˢ range (2*x / (s*B) + 1)
  let f (n : ℕ) := (n % s, n / s / B)
  let r (n : ℕ) := n / s % B
  have hmap : Set.MapsTo f (↑S) (↑t) := by
    intro n hn
    have hu := mem_range.mp (hS hn)
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt n hs), mem_range.mpr ?_⟩
    change n / s / B < 2*x / (s*B) + 1
    rw [Nat.div_div_eq_div_mul]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hu.le)
  have ht : t.card * B ≤ 3*x := by
    dsimp only [t]
    rw [card_product, card_range, card_range]
    calc
      _ = 2*x / (s*B) * (s*B) + s*B := by ring
      _ ≤ 3*x := by
        have := Nat.div_mul_le_self (2*x) (s*B)
        change s * B ≤ x at hx
        omega
  have hb : ∃ q ∈ t, B ≤ 384 * (S.filter fun n => f n = q).card := by
    by_contra hc
    have hlt : ∀ q ∈ t, 384 * (S.filter fun n => f n = q).card < B :=
      fun q hq => lt_of_not_ge fun hf => hc ⟨q,hq,hf⟩
    have tne : t.Nonempty := ⟨(0,0), mem_product.mpr ⟨mem_range.mpr hs,
      mem_range.mpr (Nat.succ_pos _)⟩⟩
    have hh := sum_lt_sum_of_nonempty tne hlt
    rw [← mul_sum, ← card_eq_sum_card_fiberwise hmap, sum_const, Nat.nsmul_eq_mul] at hh
    omega
  obtain ⟨q, _, hq⟩ := hb
  let F := S.filter fun n => f n = q
  let u := q.1 + s * (B * q.2)
  have hrepr : ∀ n ∈ F, u + s * r n = n := by
    intro n hn
    have he := (mem_filter.mp hn).2
    dsimp only [u, r]
    rw [← he]
    change n % s + s * (B * (n/s/B)) + s * (n/s % B) = n
    rw [add_assoc, ← mul_add, Nat.div_add_mod, Nat.mod_add_div]
  have hi : Set.InjOn r (↑F) := by
    intro m hm n hn he
    exact (hrepr m hm).symm.trans ((congrArg (fun a => u + s*a) he).trans (hrepr n hn))
  refine ⟨u,F.image r,?_,?_,?_⟩
  · intro a ha
    obtain ⟨n,_,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.mod_lt _ hB)
  · rw [card_image_of_injOn hi]
    exact hq
  · intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    rw [hrepr n hn]
    exact (mem_filter.mp hn).1

private lemma dense_progression {s x B : ℕ} (hB : 0 < B)
    (hlarge : cornersTheoremBound ((1/384 : ℝ) / 3) ≤ B) (hs : 0 < s) (hx : s * B ≤ x)
    {S : Finset ℕ} (hS : S ⊆ range (2*x)) (hd : x ≤ 128 * S.card) :
    ∃ n d : ℕ, d ∈ Ioc 0 B ∧ n ∈ S ∧ n + s*d ∈ S ∧ n + 2*(s*d) ∈ S := by
  obtain ⟨u,A,hA,hcard,hmem⟩ := dense_block hB hs hx hS hd
  obtain ⟨a,d,hd,ha,hb,hc⟩ := dense_roth hlarge hA hcard
  exact ⟨u + s*a, d,hd,hmem a ha,
    by simpa only [mul_add, ← add_assoc] using hmem _ hb,
    by convert hmem _ hc using 1; ring⟩

/-- Starting indices of three prime-rich square windows at spacing d. -/
def richStarts (x d : ℕ) : Finset ℕ :=
  (richWindows x).filter (fun n => n+d ∈ richWindows x ∧ n+2*d ∈ richWindows x)

/-- Every sufficiently large band admits a step among s,2s,...,B*s for
which at least x/(128*B) starts of progressions of rich windows occur. -/
private lemma abundant_step {s x B : ℕ} (hB : 0 < B)
    (hlarge : cornersTheoremBound ((1/384 : ℝ) / 3) ≤ B)
    (hs : 0 < s) (hx : s * B ≤ x) :
    ∃ d ∈ Ioc 0 B, x ≤ 128 * B * (richStarts x (s*d)).card := by
  let T := Ioc 0 B
  let U := T.biUnion (fun d => richStarts x (s*d))
  have hu : x ≤ 128 * U.card := by
    by_contra hsmall
    have hcard : x ≤ 128 * ((richWindows x) \ U).card := by
      have hh : (richWindows x).card ≤ ((richWindows x) \ U).card + U.card :=
        card_le_card_sdiff_add_card
      have := many_prime_rich_windows x
      omega
    have hsub : (richWindows x) \ U ⊆ range (2*x) := by
      intro n hn
      exact mem_range.mpr (mem_Ico.mp (mem_filter.mp (mem_sdiff.mp hn).1).1).2
    obtain ⟨n,d,hd,ha,hb,hc⟩ := dense_progression hB hlarge hs hx hsub hcard
    apply (mem_sdiff.mp ha).2
    exact mem_biUnion.mpr ⟨d,hd, mem_filter.mpr
      ⟨(mem_sdiff.mp ha).1, (mem_sdiff.mp hb).1, (mem_sdiff.mp hc).1⟩⟩
  have hunion : U.card ≤ ∑ d ∈ T, (richStarts x (s*d)).card := card_biUnion_le
  have ht : T.Nonempty := ⟨B,mem_Ioc.mpr ⟨hB, le_rfl⟩⟩
  by_contra hc
  have hlt : ∀ d ∈ T, 128 * B * (richStarts x (s*d)).card < x :=
    fun d hd => lt_of_not_ge fun h => hc ⟨d,hd,h⟩
  have hh := sum_lt_sum_of_nonempty ht hlt
  rw [← mul_sum, sum_const, Nat.nsmul_eq_mul, show T.card = B by simp [T]] at hh
  have h := Nat.mul_le_mul_left B (hu.trans (Nat.mul_le_mul_left _ hunion))
  rw [← Nat.mul_assoc, Nat.mul_comm B 128] at h
  exact hh.not_ge h

/-- At every scale s and in every band starting at x ≥ sB, there is some
spacing among s, 2s, ..., Bs realizing at least x/(128B) triples of rich windows.
The bound B does not depend on either s or x. -/
theorem rich_progressions_per_band {s x : ℕ} (hs : 0 < s) (hx : s * progressionBound ≤ x) :
    ∃ d ∈ Ioc 0 progressionBound, x ≤ 128 * progressionBound * (richStarts x (s*d)).card :=
  abundant_step bound_pos (Nat.le_succ _) hs hx

/-- A single multiplier occurs at arbitrarily large dyadic scales.
The multiplier is chosen before the lower bound on the exponent. -/
private lemma fixed_multiplier {P : ℕ → ℕ → Prop} (B : ℕ)
    (h : ∀ N : ℕ, ∃ d ∈ Ioc 0 B, ∃ r : ℕ, N ≤ r ∧ P d r) :
    ∃ d ∈ Ioc 0 B, ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ P d r := by
  induction B with
  | zero =>
    obtain ⟨d,hd,_⟩ := h 0
    simp at hd
  | succ B ih =>
    by_cases hlast : ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ P (B+1) r
    · exact ⟨B+1,mem_Ioc.mpr (by omega), hlast⟩
    push Not at hlast
    obtain ⟨N,hN⟩ := hlast
    have hsmall : ∀ K : ℕ, ∃ d ∈ Ioc 0 B, ∃ r : ℕ, K ≤ r ∧ P d r := by
      intro K
      obtain ⟨d,hd,r,hr,hp⟩ := h (max K N)
      have hne : d ≠ B+1 := by
        intro he
        subst d
        exact hN r (by omega) hp
      obtain ⟨hd0,hd1⟩ := mem_Ioc.mp hd
      exact ⟨d,mem_Ioc.mpr (by omega),r,by omega,hp⟩
    obtain ⟨d,hd,hr⟩ := ih hsmall
    exact ⟨d,mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2.trans (Nat.le_succ _)⟩,hr⟩

/-- A fixed spacing occurs with positive proportion in arbitrarily high bands.
For any s ≥ 1 it can be chosen to be a multiple of s, at most B*s, where
B is the same explicit constant for all s. -/
theorem recurring_rich_progressions (s : ℕ) (hs : 0 < s) :
    ∃ d ∈ Ioc 0 progressionBound, ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧
      2 ^ r ≤ 128 * progressionBound * (richStarts (2 ^ r) (s*d)).card := by
  apply fixed_multiplier
  intro N
  let r := max N (s * progressionBound)
  have hr : s * progressionBound ≤ 2 ^ r :=
    (le_max_right _ _).trans (Nat.lt_two_pow_self.le)
  obtain ⟨d,hd,h⟩ := rich_progressions_per_band hs hr
  exact ⟨d,hd,r,le_max_left _ _,h⟩

private lemma rich_many {r k n : ℕ} (hr : 8*k+4 ≤ r) (hn : n ∈ richWindows (2^r)) :
    k < (windowPrimes n).card := by
  have hs : ∀ j : ℕ, 4 ≤ j → j ^ 2 ≤ 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ (2 : ℕ) j]
      nlinarith
  have hb : 4*(r+2)*k < 2 ^ r := by
    refine lt_of_lt_of_le ?_ (hs r (by omega))
    nlinarith
  have hc := (mem_filter.mp hn).2
  rw [Nat.log_pow (by decide : 1 < 2)] at hc
  exact Nat.lt_of_mul_lt_mul_left (hb.trans_le hc)

/-- There is a fixed positive step such that three square windows at that
spacing simultaneously contain arbitrarily many primes, arbitrarily far out. -/
theorem fixed_step_many_primes :
    ∃ d : ℕ, 0 < d ∧ ∀ N k : ℕ, ∃ n : ℕ, N < n ∧
      k < (windowPrimes n).card ∧ k < (windowPrimes (n+d)).card ∧
      k < (windowPrimes (n+2*d)).card := by
  obtain ⟨d,hd,h⟩ := recurring_rich_progressions 1 (by decide)
  refine ⟨d,(mem_Ioc.mp hd).1,?_⟩
  intro N k
  obtain ⟨r, hr, hc⟩ := h (max N (8*k+4))
  rw [one_mul] at hc
  have hn : 0 < (richStarts (2^r) d).card :=
    Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hc)
  obtain ⟨n,hmem⟩ := card_pos.mp hn
  obtain ⟨ha,hb,hc⟩ := mem_filter.mp hmem
  have hnr := (mem_Ico.mp (mem_filter.mp ha).1).1
  have hrk : 8*k+4 ≤ r := (le_max_right _ _).trans hr
  exact ⟨n, ((le_max_left _ _).trans hr).trans_lt (Nat.lt_two_pow_self.trans_le hnr),
    rich_many hrk ha, rich_many hrk hb, rich_many hrk hc⟩

end Legendre.Density
