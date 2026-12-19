-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/H23/Sieve.lean and
-- Checker.lean at commit 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Capacity.SieveCore
import Legendre.P2.Capacity.Prefix

/-! S9 §4. Checkpoints of the capacity-indexed sieve. A certified vector at a
strict prime endpoint extends by a half-open block of actual primes
(`sieve_advance`), and every checked prefix is valid (`prefix_sound`). The
prices then bound the summed count over S translates of the multiples of d
whose cofactor avoids a prime set below the endpoint, from below
(`sieve_lower`) and from above (`sieve_upper`). -/

namespace Legendre.P2.Capacity
open Finset Legendre.Rough

/-- The prices v are valid for the primes below top. -/
def SieveValid (top : ℕ) (v : Array SieveEntry) : Prop :=
  ∃ ps : List ℕ, (∀ p, p ∈ ps ↔ p < top ∧ p.Prime) ∧ SieveBounds ps v

theorem sieve_initial : SieveValid 0 sieveInit :=
  ⟨[], by simp, initial_bounds⟩

private theorem fold_bounds (xs ps : List ℕ) (v : Array SieveEntry)
    (hv : SieveBounds ps v) (hps : ∀ p ∈ ps, p.Prime) (hxs : xs.Nodup)
    (hnew : ∀ p ∈ xs, p.Prime ∧ p ∉ ps) :
    SieveBounds (xs.reverse ++ ps) (xs.foldl sieveStep v) := by
  induction xs generalizing ps v with
  | nil => simpa using hv
  | cons p xs ih =>
    have hp := hnew p List.mem_cons_self
    simp only [List.reverse_cons, List.foldl_cons, List.append_assoc, List.singleton_append]
    apply ih (p :: ps) (sieveStep v p) (step_bounds hv p hps hp.1 hp.2)
    · intro q h
      rcases List.mem_cons.mp h with rfl | h
      · exact hp.1
      · exact hps _ h
    · exact (List.nodup_cons.mp hxs).2
    · intro q hq
      have h := hnew q (List.mem_cons_of_mem p hq)
      refine ⟨h.1, fun hx => ?_⟩
      rcases List.mem_cons.mp hx with he | hx
      · exact (List.nodup_cons.mp hxs).1 (he ▸ hq)
      · exact h.2 hx

theorem sieve_advance {a b : ℕ} {v w : Array SieveEntry} (hv : SieveValid a v)
    (hab : a ≤ b) (hb : b ≤ 65536) (h : (primeList a b).foldl sieveStep v = w) :
    SieveValid b w := by
  obtain ⟨ps, hps, hv⟩ := hv
  subst w
  have hB := fold_bounds _ ps v hv (fun p hp => ((hps p).mp hp).2)
    (nodup_primeList a b) fun p hp => by
      obtain ⟨hl, _, hpr⟩ := (mem_primeList hb).mp hp
      exact ⟨hpr, fun h => hl.not_gt ((hps p).mp h).1⟩
  refine ⟨(primeList a b).reverse ++ ps, fun p => ?_, hB⟩
  rw [List.mem_append, List.mem_reverse, mem_primeList hb, hps]
  constructor
  · rintro (⟨_, hu, hp⟩ | ⟨hl, hp⟩)
    · exact ⟨hu, hp⟩
    · exact ⟨hl.trans_le hab, hp⟩
  · rintro ⟨hu, hp⟩
    rcases lt_or_ge p a with hl | hl
    · exact Or.inr ⟨hl, hp⟩
    · exact Or.inl ⟨hl, hu, hp⟩

theorem prefix_sound {t : ℕ} {v : Array SieveEntry} (h : PrefixChecked t v) :
    SieveValid t v := by
  induction h with
  | initial => exact sieve_initial
  | advance _ hab hb step ih => exact sieve_advance ih hab hb step

private theorem count_eq (a b S d : ℕ) (ps : List ℕ) :
    (S * (b - a : ℕ) / d : ℝ) * (score a b S d ps / sieveScale) = shiftCount a b S d ps := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp [shiftCount]
  rcases Nat.eq_zero_or_pos (b - a) with h0 | hH
  · simp only [h0, Nat.cast_zero, mul_zero, zero_div, zero_mul]
    unfold shiftCount
    refine (sum_eq_zero fun s _ => ?_).symm
    have : (b + s) / d ≤ (a + s) / d := Nat.div_le_div_right (by omega)
    rw [Nat.cast_eq_zero, card_eq_zero]
    exact eq_empty_of_forall_notMem fun m hm => by
      have := mem_Ioc.mp (mem_filter.mp hm).1
      omega
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [shiftCount, sift]
  unfold score
  have : (0 : ℝ) < S * (b - a : ℕ) := by positivity
  field_simp

/-- **Capacity sieve, lower bound.** Sifting the cofactors by any primes below
the endpoint leaves at least (S·H/d)·lo_k/10¹² of the multiples of d. -/
theorem sieve_lower {top : ℕ} {v : Array SieveEntry} (hv : SieveValid top v) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p < top) {a b S d k : ℕ} (hab : a < b) (hd : 0 < d)
    (hS : b - a ≤ 4 * S) (hk : k < 85) (hcap : 2 ^ k * d ≤ 32 * (b - a)) :
    (S * (b - a : ℕ) / d : ℝ) * ((v[k]!).lo / 1000000000000) ≤
      ∑ s ∈ range S, ((sift P ((a + s) / d) ((b + s) / d)).card : ℝ) := by
  obtain ⟨ps, hps, hv⟩ := hv
  have hb := (hv a b S d k hab hd hS hk hcap).1
  have hsub : ∀ u w, sift ps.toFinset u w ⊆ sift P u w := fun u w m hm => by
    obtain ⟨hm, hnd⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hm, fun p hp => hnd p (List.mem_toFinset.mpr
      ((hps p).mpr ⟨(hP p hp).2, (hP p hp).1⟩))⟩
  calc (S * (b - a : ℕ) / d : ℝ) * ((v[k]!).lo / 1000000000000)
      ≤ (S * (b - a : ℕ) / d : ℝ) * (score a b S d ps / sieveScale) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by norm_num)) (by positivity)
    _ = shiftCount a b S d ps := count_eq a b S d ps
    _ ≤ _ := sum_le_sum fun s _ => by exact_mod_cast card_le_card (hsub _ _)

/-- **Capacity sieve, upper bound.** Sifting the cofactors by a prime set that
contains every prime below the endpoint leaves at most (S·H/d)·hi_k/10¹². -/
theorem sieve_upper {top : ℕ} {v : Array SieveEntry} (hv : SieveValid top v) (P : Finset ℕ)
    (hP : ∀ p, p.Prime → p < top → p ∈ P) {a b S d k : ℕ} (hab : a < b) (hd : 0 < d)
    (hS : b - a ≤ 4 * S) (hk : k < 85) (hcap : 2 ^ k * d ≤ 32 * (b - a)) :
    ∑ s ∈ range S, ((sift P ((a + s) / d) ((b + s) / d)).card : ℝ) ≤
      (S * (b - a : ℕ) / d : ℝ) * ((v[k]!).hi / 1000000000000) := by
  obtain ⟨ps, hps, hv⟩ := hv
  have hb := (hv a b S d k hab hd hS hk hcap).2
  have hsub : ∀ u w, sift P u w ⊆ sift ps.toFinset u w := fun u w m hm => by
    obtain ⟨hm, hnd⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hm, fun p hp => hnd p ?_⟩
    obtain ⟨hlt, hpr⟩ := (hps p).mp (List.mem_toFinset.mp hp)
    exact hP p hpr hlt
  calc ∑ s ∈ range S, ((sift P ((a + s) / d) ((b + s) / d)).card : ℝ)
      ≤ shiftCount a b S d ps := sum_le_sum fun s _ => by exact_mod_cast card_le_card (hsub _ _)
    _ = (S * (b - a : ℕ) / d : ℝ) * (score a b S d ps / sieveScale) := (count_eq a b S d ps).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by norm_num))
        (by positivity)

end Legendre.P2.Capacity
