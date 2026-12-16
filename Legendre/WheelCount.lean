import Legendre.LocalCutoff

/-!
# Counting simultaneous mean exclusions

A fixed mean survives at most half the nonzero residues at each odd-prime
coordinate. This file keeps the integer labels fixed when assembling the
coordinates by CRT. The result is a count in an arbitrary translated block,
not just a construction of one residue.
-/

namespace Legendre.LocalCutoff
open Finset Nat
open scoped Classical

/-- All reduced candidates in a prescribed base progression and one complete
wheel period which exclude the target means. -/
noncomputable def selected (P K : Finset ℕ) (N M a : ℕ) : Finset ℕ :=
  (Ioc N (N + M * ∏ p ∈ P, p)).filter fun m =>
    m ≡ a [MOD M] ∧ (∀ p ∈ P, ¬p ∣ m) ∧ (∀ k ∈ K, ∃ p ∈ P, ¬ Fits p k m)

/-- Number of choices of nonzero labels in the prime coordinates. -/
def choices (P : Finset ℕ) : ℕ := ∏ p ∈ P, (p-1)

private theorem local_sum (K : Finset ℕ) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * (∑ b ∈ Ico 1 p, (K.filter (fun k => Fits p k b)).card) ≤
      (p-1) * K.card := by
  let A := Ico 1 p
  have he : (∑ b ∈ A, (K.filter (fun k => Fits p k b)).card) =
      ∑ k ∈ K, (A.filter (Fits p k)).card := by
    calc
      _ = ∑ b ∈ A, ∑ k ∈ K, if Fits p k b then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        simp only [Finset.sum_boole, Nat.cast_id]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Finset.sum_boole, Nat.cast_id]
  rw [he, Finset.mul_sum]
  calc
    _ ≤ ∑ _k ∈ K, (p-1) := by
      apply Finset.sum_le_sum
      intro k _
      have h := local_half p k hp.pos
      have hh := hp.eq_two_or_odd.resolve_left hp2
      unfold A
      omega
    _ = _ := by simp [Nat.mul_comm]

private theorem join_labels (P K : Finset ℕ) (N M a : ℕ) {p : ℕ}
    (hpin : p ∉ P) (hcop : p.Coprime M) :
    (∑ b ∈ Ico 1 p, (selected P (K.filter (fun k => Fits p k b))
      N (p*M) (Nat.chineseRemainder hcop b a).val).card) ≤
      (selected (insert p P) K N M a).card := by
  let F (b : ℕ) := selected P (K.filter (fun k => Fits p k b))
    N (p*M) (Nat.chineseRemainder hcop b a).val
  have hres : ∀ b : ℕ, ∀ m ∈ F b, m ≡ b [MOD p] := by
    intro b m hm
    have hc := (Finset.mem_filter.mp hm).2.1
    exact (hc.of_dvd (dvd_mul_right p M)).trans (Nat.chineseRemainder hcop b a).prop.1
  have hd : (↑(Ico 1 p) : Set ℕ).PairwiseDisjoint F := by
    intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    intro m hm hn
    apply hbc
    exact ((hres _ _ hm).symm.trans (hres _ _ hn)).eq_of_lt_of_lt
      (Finset.mem_Ico.mp hb).2 (Finset.mem_Ico.mp hc).2
  change (∑ b ∈ Ico 1 p, (F b).card) ≤ _
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro m hm
  obtain ⟨b,hb,hmb⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨hpos,hlt⟩ := Finset.mem_Ico.mp hb
  obtain ⟨hi, hma, havoid, hclear⟩ := Finset.mem_filter.mp hmb
  have hb' := hres b m hmb
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.prod_insert hpin, ← Nat.mul_assoc, mul_comm M p]
    exact hi
  · exact (hma.of_dvd (dvd_mul_left M p)).trans (Nat.chineseRemainder hcop b a).prop.2
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · intro hd'
      have hzero := (hb'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd')).eq_of_lt_of_lt hlt
        (by omega)
      omega
    · exact havoid q hq
  · intro k hk
    by_cases h : Fits p k b
    · obtain ⟨q,hq,hbad⟩ := hclear k (mem_filter.mpr ⟨hk,h⟩)
      exact ⟨q,mem_insert_of_mem hq,hbad⟩
    · refine ⟨p,mem_insert_self _ _,?_⟩
      rintro ⟨d,hd'⟩
      exact h ⟨d,hd'.trans (hb'.add_right _)⟩

/-- At most a fraction `K.card / 2^P.card` of the nonzero wheel labels is
lost. This is the integer form, with no division or rounding. -/
theorem wheel_count (P K : Finset ℕ) (N M a : ℕ) (hM : 0 < M)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p.Coprime M) :
    2^P.card * choices P ≤ 2^P.card * (selected P K N M a).card + K.card * choices P := by
  induction P using Finset.induction_on generalizing K M a with
  | empty =>
    simp only [choices, Finset.prod_empty, Finset.card_empty, pow_zero, one_mul, mul_one]
    by_cases h : K.card < 2 ^ (∅ : Finset ℕ).card
    · obtain ⟨m,lo,hi,hall⟩ := wheel_block _ _ N M a hM hp h
      have hmem : m ∈ selected ∅ K N M a :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lo,hi⟩,hall⟩
      have := Finset.card_pos.mpr ⟨m,hmem⟩
      omega
    · simp only [Finset.card_empty, pow_zero] at h
      omega
  | @insert p P hpin ih =>
    obtain ⟨hpr,hodd,hcop⟩ := hp p (mem_insert_self _ _)
    have hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q.Coprime (p*M) := by
      intro q hq
      obtain ⟨hq',hne,hqM⟩ := hp q (mem_insert_of_mem hq)
      have hqp : q.Coprime p := (Nat.coprime_primes hq' hpr).mpr
        (by rintro rfl; contradiction)
      exact ⟨hq',hne,hqp.mul_right hqM⟩
    let Ks (b : ℕ) := K.filter (fun k => Fits p k b)
    let F (b : ℕ) := selected P (Ks b) N (p*M) (Nat.chineseRemainder hcop b a).val
    have hc : (p-1)*(2^P.card * choices P) ≤
        2^P.card * (∑ b ∈ Ico 1 p, (F b).card) +
        (∑ b ∈ Ico 1 p, (Ks b).card) * choices P := by
      have hh : (∑ _b ∈ Ico 1 p, 2^P.card * choices P) ≤
          ∑ b ∈ Ico 1 p, (2^P.card * (F b).card + (Ks b).card * choices P) := by
        apply Finset.sum_le_sum
        intro b _
        exact ih (Ks b) (p*M) _ (Nat.mul_pos hpr.pos hM) hP
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.card_Ico, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul] at hh
      exact hh
    have hj : (∑ b ∈ Ico 1 p, (F b).card) ≤ (selected (insert p P) K N M a).card :=
      join_labels P K N M a hpin hcop
    have hk : 2 * (∑ b ∈ Ico 1 p, (Ks b).card) ≤ (p-1) * K.card :=
      local_sum K p hpr hodd
    have hch : choices (insert p P) = (p-1) * choices P := Finset.prod_insert hpin
    rw [Finset.card_insert_of_notMem hpin, pow_succ, hch]
    calc
      _ = 2 * ((p-1) * (2^P.card * choices P)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 hc
      _ = (2^P.card * 2) * (∑ b ∈ Ico 1 p, (F b).card) +
          (2 * (∑ b ∈ Ico 1 p, (Ks b).card)) * choices P := by ring
      _ ≤ (2^P.card * 2) * (selected (insert p P) K N M a).card +
          ((p-1)*K.card) * choices P :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hj) (Nat.mul_le_mul_right _ hk)
      _ = _ := by ring


/-- A majority remains as soon as the number of means is at most half the
number of binary signatures. -/
theorem wheel_majority (P K : Finset ℕ) (N M a : ℕ) (hM : 0 < M)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p.Coprime M) (hK : 2*K.card ≤ 2^P.card) :
    choices P ≤ 2 * (selected P K N M a).card := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : (0 : ℕ) < 2) P.card)
  have hc := wheel_count P K N M a hM hp
  have hb := Nat.mul_le_mul_right (choices P) hK
  nlinarith

/-- Uniform cutoff when the first permissible factor mean is at least `n+t`.
This replaces the actual candidate by the worst-case endpoint `n²+2n`. -/
def uniformCutoff (n t : ℕ) : ℕ :=
  n + t - (Nat.sqrt (2*n*(t-1) + t^2 - 1) + 1)

theorem cutoff_le_uniform {n t m : ℕ} (ht : 0 < t) (hi : m < (n+1)^2) :
    cutoff (n+t) m ≤ uniformCutoff n t ∧ uniformCutoff n t ≤ n := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ht
  have hsub : t - 1 = r := by omega
  have hi' : m ≤ n^2 + 2*n := by nlinarith
  have hbound : 2*n*(t-1) + t^2 - 1 ≤ (n+t)^2 - m - 1 := by
    rw [hsub, hr]
    have h : 2*n*r + (1+r)^2 + m ≤ (n+(1+r))^2 := by nlinarith
    exact Nat.sub_le_sub_right (Nat.le_sub_of_add_le h) 1
  have hlow : t-1 ≤ Nat.sqrt (2*n*(t-1) + t^2 - 1) := by
    apply Nat.le_sqrt'.mpr
    rw [hsub, hr]
    have hh : r^2+1 ≤ 2*n*r + (1+r)^2 := by nlinarith
    exact Nat.le_sub_of_add_le hh
  have hmono := Nat.le_sqrt'.mpr ((Nat.sqrt_le' _).trans hbound)
  unfold cutoff uniformCutoff
  omega

/-- The selected odd integers at the left of the window. -/
noncomputable def squareSelection (n : ℕ) (P : Finset ℕ) (t : ℕ) : Finset ℕ :=
  selected P (Ioo n (n+t)) (n^2) 2 1

/-- For every window fitting the wheel, at least half the reduced labels
admit the shorter test. The test only needs primes outside the wheel.
This is a count of candidates, not a count of primes. -/
theorem many_short_tests (n : ℕ) (P : Finset ℕ) (t : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hW : (∏ p ∈ P, p) ≤ n)
    (ht : 0 < t) (ht' : 2*(t-1) ≤ 2^P.card) :
    choices P ≤ 2 * (squareSelection n P t).card ∧
    ∀ m ∈ squareSelection n P t,
      n^2 < m ∧ m < (n+1)^2 ∧ m % 2 = 1 ∧ (∀ p ∈ P, ¬p ∣ m) ∧
      Clear n (n+t) m P ∧
      (m.Prime ↔ ∀ p : ℕ, p.Prime → p ≠ 2 → p ∉ P →
        p ≤ uniformCutoff n t → ¬p ∣ m) := by
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p.Coprime 2 := by
    intro p h
    obtain ⟨hp', hne⟩ := hp p h
    exact ⟨hp', hne, (Nat.coprime_primes hp' Nat.prime_two).mpr hne⟩
  have hn : 1 ≤ n := (Finset.prod_pos (fun p h => (hp p h).1.pos)).trans_le hW
  constructor
  · exact wheel_majority _ _ _ _ _ (by decide) hP (by rw [Nat.card_Ioo]; omega)
  intro m hm
  obtain ⟨hi, hodd, hcop, hclear⟩ := Finset.mem_filter.mp hm
  obtain ⟨lo, hw⟩ := Finset.mem_Ioc.mp hi
  have hu : m < (n+1)^2 := by nlinarith
  have ho : m % 2 = 1 := hodd
  have hgap : Clear n (n+t) m P := hclear
  obtain ⟨hcut, hcn⟩ := cutoff_le_uniform ht hu
  refine ⟨lo, hu, ho, hcop, hgap, ?_⟩
  constructor
  · intro hm' p hp' _ _ hle hd
    have := (Nat.prime_dvd_prime_iff_eq hp' hm').mp hd
    have := (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans_lt lo
    omega
  · intro h
    apply (prime_iff_cleared hn lo hu (by omega : n < n + t) hgap).mpr
    refine Or.inr ⟨ho, ?_⟩
    intro p hp' hle hd
    have hne : p ≠ 2 := by
      intro he
      subst p
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    exact h p hp' hne (fun hpin => hcop p hpin hd) (hle.trans hcut) hd

end Legendre.LocalCutoff
