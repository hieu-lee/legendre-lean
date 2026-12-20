import Legendre.P2.Moment.Prefix
import Legendre.P2.Capacity.PrimeTable

/-! Factor witnesses and short arithmetic receipts for the prefix scan. -/

namespace Legendre.P2.Moment

open Finset

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359]

private theorem smallPrimes_eq : smallPrimes = Capacity.primeList 2 364 := by decide +kernel

private def divisorMask : ℕ := 19444108918165205956788772855703468823978402417862118279122534869236817473590430943346408354221093697917836204747920788847160013542507280269722017767736288000

private theorem divisorMask_eq : divisorMask = Primes.divisorMask 363 := by decide +kernel

private def smallPrimeBits : ℕ := 0x8228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem smallPrimeBits_eq (p : Fin 364) :
    smallPrimeBits.testBit p.val = decide (p.val ∈ smallPrimes) := by
  have h : ∀ p : Fin 364, smallPrimeBits.testBit p.val = decide (p.val ∈ smallPrimes) := by
    decide +kernel
  exact h p

private def witnessPrime (p : ℕ) : Bool :=
  if p ≤ 363 then smallPrimeBits.testBit p else p.gcd divisorMask == 1

private theorem witnessPrime_sound {p : ℕ} (hp : p ≤ 363^2) (h : witnessPrime p = true) :
    p.Prime := by
  by_cases hsmall : p ≤ 363
  · have hb := smallPrimeBits_eq ⟨p, Nat.lt_succ_of_le hsmall⟩
    simp only [witnessPrime, ite_eq_left hsmall] at h
    change smallPrimeBits.testBit p = decide (p ∈ smallPrimes) at hb
    rw [hb, decide_eq_true_eq, smallPrimes_eq] at h
    exact ((Capacity.mem_primeList (by decide : 364 ≤ 65536)).mp h).2.2
  · apply (Primes.blockPrime_correct (by decide : 1 ≤ 363) hp).mp
    simpa only [witnessPrime, Primes.blockPrime, ite_eq_right hsmall, ← divisorMask_eq] using h

/-- A repeated divisor or the complete list of distinct prime factors. -/
inductive PrefixWitness where
  | square (d : ℕ)
  | factors (ps : List ℕ)

private def roundedNumerator (ps : List ℕ) : ℕ :=
  2^24 * (ps.map fun p => 1 + p^2).prod

private def roundedDenominator (ps : List ℕ) : ℕ :=
  (ps.map fun p => p - 1).prod

private def PrefixWitness.weight : PrefixWitness → ℕ
  | .square _ => 0
  | .factors ps =>
    (-(-(roundedNumerator ps : ℤ) / (roundedDenominator ps : ℤ))).toNat

private def PrefixWitness.check (k : ℕ) : PrefixWitness → Bool
  | .square d => decide (1 < d) && (k % (d*d) == 0)
  | .factors ps => decide ps.Nodup && (ps.prod == k) &&
    ps.all fun p => decide (p ≤ 363^2) && witnessPrime p

private theorem PrefixWitness.weight_eq {k : ℕ} (hk : 0 < k) {w : PrefixWitness}
    (h : w.check k = true) : w.weight = scaledWeight k := by
  cases w with
  | square d =>
    simp only [PrefixWitness.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hns : ¬ Squarefree k := fun hs =>
      (Nat.ne_of_gt h.1) (Nat.isUnit_iff.mp (hs d (Nat.dvd_of_mod_eq_zero h.2)))
    simp only [PrefixWitness.weight, scaledWeight, ite_eq_right hns]
  | factors ps =>
    simp only [PrefixWitness.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hn, he⟩, ha⟩ := h
    have hprime (p : ℕ) (hp : p ∈ ps) : p.Prime := by
      have hpair := List.all_eq_true.mp ha p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
      exact witnessPrime_sound hpair.1 hpair.2
    have hperm := Nat.primeFactorsList_unique he hprime
    have hsq : Squarefree k :=
      (Nat.squarefree_iff_nodup_primeFactorsList hk.ne').mpr (hperm.nodup_iff.mp hn)
    have hpf : k.primeFactors = ps.toFinset := by
      rw [← Nat.toFinset_factors]
      ext p
      simpa only [List.mem_toFinset] using (hperm.mem_iff : p ∈ ps ↔ p ∈ k.primeFactorsList).symm
    have hφ : k.totient = roundedDenominator ps := by
      have ht := Nat.totient_mul_prod_primeFactors k
      rw [Nat.prod_primeFactors_of_squarefree hsq, mul_comm] at ht
      rw [Nat.eq_of_mul_eq_mul_left hk ht, hpf, roundedDenominator, List.prod_toFinset _ hn]
    have hnum : (roundedNumerator ps : ℚ) =
        (2^24 : ℚ) * ∏ p ∈ k.primeFactors, (1 + (p : ℚ)^2) := by
      rw [roundedNumerator, hpf, ← List.prod_toFinset (fun p : ℕ => 1 + p^2) hn]
      push_cast
      norm_num
    rw [PrefixWitness.weight, scaledWeight, ite_eq_left hsq, hφ, ← hnum, ← Int.ceil_toNat,
      Rat.ceil_natCast_div_natCast]

/-- The unnormalized class masses, with each label rounded on the common integer scale. -/
def prefixMassVector (n : ℕ) : List.Vector ℕ 16 :=
  List.Vector.ofFn (prefixMass n)

/-- Decode the sixteen mass coordinates from consecutive 64-bit fields. -/
def unpackPrefixMass (word : ℕ) : List.Vector ℕ 16 :=
  List.Vector.ofFn (fun i => (word >>> (64*i.val)) % (2^64))

private def unpackFactors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, word =>
    let p := word % (2^18)
    if p = 0 then [] else p :: unpackFactors n (word >>> 18)

private def unpackWitness (word : ℕ) : PrefixWitness :=
  let d := word % (2^18)
  if d = 0 then .factors (unpackFactors 6 (word >>> 18)) else .square d

private def unpackRows : ℕ → ℕ → List PrefixWitness
  | 0, _ => []
  | n+1, word => unpackWitness (word % (2^126)) :: unpackRows n (word >>> 126)

private theorem unpackRows_length (n word : ℕ) : (unpackRows n word).length = n := by
  induction n generalizing word with
  | zero => rfl
  | succ n ih => simp [unpackRows, ih]

private def addPrefixMass (st : List.Vector ℕ 16) (k w : ℕ) : List.Vector ℕ 16 :=
  let i := classIndex k
  st.set i (st.get i+w)

private theorem addPrefixMass_eq (n : ℕ) :
    addPrefixMass (prefixMassVector n) (n+1) (scaledWeight (n+1)) = prefixMassVector (n+1) := by
  apply List.Vector.ext
  intro j
  by_cases h : j = classIndex (n+1)
  · subst j
    simp [addPrefixMass, prefixMassVector, prefixMass_succ]
  · simp [addPrefixMass, prefixMassVector, List.Vector.get_set_eq_if, prefixMass_succ, h, Ne.symm h]

private def checkRows (exit : List.Vector ℕ 16) : ℕ → List.Vector ℕ 16 → List PrefixWitness → Bool
  | _, st, [] => decide (st = exit)
  | a, st, w :: ws =>
    let k := a+1
    w.check k && checkRows exit k (addPrefixMass st k w.weight) ws

private theorem checkRows_sound (last : List.Vector ℕ 16) (rows : List PrefixWitness)
    {a : ℕ} {st : List.Vector ℕ 16} (h : checkRows last a st rows = true)
    (he : st = prefixMassVector a) :
    last = prefixMassVector (a+rows.length) := by
  induction rows generalizing a st with
  | nil =>
    simp only [checkRows, decide_eq_true_eq] at h
    simpa only [List.length_nil, add_zero] using h.symm.trans he
  | cons w ws ih =>
    simp only [checkRows, Bool.and_eq_true] at h
    have hn : addPrefixMass st (a+1) w.weight = prefixMassVector (a+1) := by
      rw [PrefixWitness.weight_eq (by omega) h.1, he, addPrefixMass_eq]
    have hend : a + 1 + ws.length = a + (ws.length + 1) := by omega
    simpa only [List.length_cons, hend] using ih h.2 hn

private def checkPackets (finish : ℕ) (last : List.Vector ℕ 16) :
    ℕ → List.Vector ℕ 16 → List ℕ → Bool
  | a, st, [] => decide (a = finish ∧ st = last)
  | a, st, word :: words =>
    let next := unpackPrefixMass (word >>> 504)
    checkRows next a st (unpackRows 4 word) && checkPackets finish last (a+4) next words

private theorem checkPackets_sound (finish : ℕ) (last : List.Vector ℕ 16) (words : List ℕ)
    {a : ℕ} {st : List.Vector ℕ 16} (h : checkPackets finish last a st words = true)
    (he : st = prefixMassVector a) :
    last = prefixMassVector finish := by
  induction words generalizing a st with
  | nil =>
    simp only [checkPackets, decide_eq_true_eq] at h
    simpa only [h.1] using h.2.symm.trans he
  | cons word words ih =>
    simp only [checkPackets, Bool.and_eq_true] at h
    have hs := checkRows_sound _ _ h.1 he
    rw [unpackRows_length] at hs
    exact ih h.2 hs

/-- A monotonicity interval, with a witnessed mass at its upper endpoint. -/
structure PrefixBand where
  upper : ℕ
  mass : ℕ
  packets : List ℕ

private def capNumerator : ℕ := 11 * 52812500 * (2^24)^2

/-- Check the running class masses and price the form only at band endpoints. -/
def checkPrefixBands (K : Fin 16 → Fin 16 → ℕ)
    (finish : ℕ) (last : List.Vector ℕ 16) : ℕ → List.Vector ℕ 16 → List PrefixBand → Bool
  | a, st, [] => decide (a = finish ∧ st = last)
  | a, st, band :: bands =>
    let next := unpackPrefixMass band.mass
    checkPackets band.upper next a st band.packets &&
      decide (prefixForm K next.get * 50 ≤ capNumerator * (max 64 a)^4) &&
      checkPrefixBands K finish last band.upper next bands

/-- A checked interval gives a bound of 11/50 after normalization. -/
def PrefixBlockSpec (K : Fin 16 → Fin 16 → ℕ)
    (a b : ℕ) (first last : List.Vector ℕ 16) : Prop :=
  first = prefixMassVector a →
    last = prefixMassVector b ∧
      ∀ k, 64 ≤ k → a < k → k ≤ b →
        (prefixReference K k).value * 50 ≤ capNumerator * k^4

/-- Concatenate intervals at a shared mass checkpoint. -/
theorem PrefixBlockSpec.trans {K : Fin 16 → Fin 16 → ℕ}
    {a b c : ℕ} {first middle last : List.Vector ℕ 16}
    (hl : PrefixBlockSpec K a b first middle) (hr : PrefixBlockSpec K b c middle last) :
    PrefixBlockSpec K a c first last := by
  intro he
  obtain ⟨hm, hbefore⟩ := hl he
  obtain ⟨hf, hafter⟩ := hr hm
  refine ⟨hf, fun k hk hka hkc => ?_⟩
  rcases le_or_gt k b with hkb | hkb
  · exact hbefore k hk hka hkb
  · exact hafter k hk hkb hkc

private theorem prefixValue_mono (K : Fin 16 → Fin 16 → ℕ) (symm : ∀ i j, K i j = K j i) :
    Monotone fun n => (prefixReference K n).value := by
  apply monotone_nat_of_le_succ
  intro n
  rw [prefixReference_succ K symm]
  exact Nat.le_add_right _ _

/-- Interpret the checked endpoint inequalities by monotonicity between endpoints. -/
theorem checkPrefixBands_sound (K : Fin 16 → Fin 16 → ℕ) (symm : ∀ i j, K i j = K j i)
    (finish : ℕ) (last : List.Vector ℕ 16) (bands : List PrefixBand)
    {a : ℕ} {initial : List.Vector ℕ 16}
    (h : checkPrefixBands K finish last a initial bands = true) :
    PrefixBlockSpec K a finish initial last := by
  induction bands generalizing a initial with
  | nil =>
    simp only [checkPrefixBands, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun he => ⟨he, fun _ _ ha hb => False.elim ((not_le_of_gt ha) hb)⟩
  | cons band bands ih =>
    simp only [checkPrefixBands, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hmass, hcap⟩, hrest⟩ := h
    intro he
    have hb := checkPackets_sound _ _ _ hmass he
    obtain ⟨hf, hnext⟩ := ih hrest hb
    refine ⟨hf, fun k hk hka hkb => ?_⟩
    rcases le_or_gt k band.upper with h₁ | h₁
    · have hget : (prefixMassVector band.upper).get = prefixMass band.upper := by
        funext i
        exact List.Vector.get_ofFn _ _
      rw [hb, hget] at hcap
      calc
        _ ≤ (prefixReference K band.upper).value * 50 :=
          Nat.mul_le_mul_right _ (prefixValue_mono K symm h₁)
        _ ≤ capNumerator * (max 64 a)^4 := hcap
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le hk hka.le) _)
    · exact hnext k hk h₁ hkb

end Legendre.P2.Moment
