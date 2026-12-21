import Legendre.P2.Capacity.PrimeTable

/-!
# Packed odd-prime sieve

For an even `a`, bit `i` of `sieveBits a m r` stands for the odd integer
`a + 1 + 2 * i`. Each odd prime `p ≤ r` clears the bits of its multiples with
one shifted stride, so the kernel sieves a whole block with a few big-number
operations per prime. `testBit_sieveBits` identifies the surviving bits with
the primes of the block.
-/

namespace Legendre.P2.Tree.Anchor

/-- Bits at the positions `p * t` for `t < c`. -/
def stride (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | c+1 => 2^(p*c) + stride p c

/-- Selected powers `2^(w t)` for `t < c` with `s t`. -/
def selStride (w : ℕ) (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | c+1 => (if s c then 2^(w*c) else 0) + selStride w s c

theorem selStride_lt {w : ℕ} (hw : 0 < w) (s : ℕ → Bool) : ∀ c, selStride w s c < 2^(w*c)
  | 0 => by simp [selStride]
  | c+1 => by
    have h := selStride_lt hw s c
    have hle : 2^(w*c) * 2 ≤ 2^(w*(c+1)) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    simp only [selStride]
    split <;> omega

theorem testBit_selStride {w : ℕ} (hw : 0 < w) (s : ℕ → Bool) :
    ∀ c k, (selStride w s c).testBit k = decide (∃ t < c, s t = true ∧ k = w * t)
  | 0, k => by simp [selStride]
  | c+1, k => by
    have hlt := selStride_lt hw s c
    have ih := testBit_selStride hw s c
    simp only [selStride]
    by_cases hs : s c = true
    · simp only [hs, ite_true]
      rcases lt_trichotomy k (w*c) with h | rfl | h
      · rw [Nat.testBit_two_pow_add_gt h, ih k]
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨t, ht, hst, rfl⟩
          exact ⟨t, by omega, hst, rfl⟩
        · rintro ⟨t, ht, hst, rfl⟩
          refine ⟨t, ?_, hst, rfl⟩
          by_contra hc
          exact absurd h (not_lt.mpr (Nat.mul_le_mul_left w (by omega)))
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp only [Bool.not_false, true_eq_decide_iff]
        exact ⟨c, by omega, hs, rfl⟩
      · have hsum : 2^(w*c) + selStride w s c < 2^k := by
          have : 2^(w*c) * 2 ≤ 2^k := by
            rw [← pow_succ]
            exact Nat.pow_le_pow_right (by decide) h
          omega
        rw [Nat.testBit_lt_two_pow hsum]
        symm
        apply decide_eq_false
        rintro ⟨t, ht, -, rfl⟩
        exact absurd h (not_lt.mpr (Nat.mul_le_mul_left w (by omega)))
    · simp only [hs, Bool.false_eq_true, ite_false, zero_add, ih k]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨t, ht, hst, rfl⟩
        exact ⟨t, by omega, hst, rfl⟩
      · rintro ⟨t, ht, hst, rfl⟩
        refine ⟨t, ?_, hst, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
        · exact h
        · subst h
          exact absurd hst hs

theorem stride_eq_selStride (p : ℕ) : ∀ c, stride p c = selStride p (fun _ => true) c
  | 0 => rfl
  | c+1 => by simp only [stride, selStride, stride_eq_selStride p c, ite_true]

theorem testBit_stride {p : ℕ} (hp : 0 < p) (c k : ℕ) :
    (stride p c).testBit k = decide (∃ t < c, k = p * t) := by
  rw [stride_eq_selStride, testBit_selStride hp]
  simp

/-- The closed form the kernel evaluates with one division. -/
theorem stride_eq_div {p : ℕ} (hp : 0 < p) (c : ℕ) :
    stride p c = (2^(p*c) - 1) / (2^p - 1) := by
  have hpos : 0 < 2^p - 1 := by
    have : 2 ≤ 2^p := by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^p := Nat.pow_le_pow_right (by decide) hp
    omega
  have key : ∀ c, (2^p - 1) * stride p c + 1 = 2^(p*c) := by
    intro c
    induction c with
    | zero => simp [stride]
    | succ c ih =>
      obtain ⟨d, hd⟩ : ∃ d, 2^p = d + 1 := ⟨2^p - 1, by have := Nat.one_le_two_pow (n := p); omega⟩
      rw [hd, Nat.add_sub_cancel] at ih ⊢
      simp only [stride]
      rw [show p * (c+1) = p*c + p by ring, pow_add, hd]
      nlinarith [ih]
  symm
  apply Nat.div_eq_of_eq_mul_left hpos
  have := key c
  rw [Nat.mul_comm (2^p - 1) (stride p c)] at this
  omega

/-- The first odd position `i` with `p ∣ a + 1 + 2 * i`, for even `a` and odd `p`. -/
def firstHit (a p : ℕ) : ℕ := (p - (a + 1 + p) / 2 % p) % p

theorem firstHit_lt {a p : ℕ} (hp : 0 < p) : firstHit a p < p := Nat.mod_lt _ hp

theorem dvd_firstHit {a p : ℕ} (ha : a % 2 = 0) (hp : p % 2 = 1) (hp0 : 0 < p) :
    p ∣ a + 1 + 2 * firstHit a p := by
  set h := (a + 1 + p) / 2 with hh
  have h2 : 2 * h = a + 1 + p := by omega
  obtain ⟨q, s, hs, hqs⟩ : ∃ q s, s < p ∧ h = p * q + s :=
    ⟨h / p, h % p, Nat.mod_lt _ hp0, (Nat.div_add_mod h p).symm⟩
  have hsm : h % p = s := by rw [hqs, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  unfold firstHit
  rw [← hh, hsm]
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · rw [Nat.sub_zero, Nat.mod_self]
    refine ⟨2*q - 1, ?_⟩
    have hq : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp at hqs; omega
      · exact hq
    rw [Nat.mul_sub, mul_one]
    have : p ≤ p * (2*q) := Nat.le_mul_of_pos_right p (by omega)
    rw [hqs] at h2
    zify [this] at h2 ⊢
    linarith
  · rw [Nat.mod_eq_of_lt (by omega : p - s < p)]
    refine ⟨2*q + 1, ?_⟩
    rw [hqs] at h2
    zify [hs.le] at h2 ⊢
    linarith

/-- Odd positions hit by `p`: a stride long enough to reach past `m`. -/
def hitBits (a m p : ℕ) : ℕ := ((2^(p*(m/p+1)) - 1) / (2^p - 1)) <<< firstHit a p

/-- The union of the strides of a list of primes. -/
def compositeBits (a m : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => hitBits a m p ||| compositeBits a m ps

/-- Bit `i < m` survives exactly when `a + 1 + 2 * i` has no odd prime factor `≤ r`. -/
noncomputable def sieveBits (a m r : ℕ) : ℕ :=
  (2^m - 1) ^^^ (compositeBits a m (Capacity.primeList 3 (r+1)) &&& (2^m - 1))

private theorem testBit_hitBits {a m p i : ℕ} (ha : a % 2 = 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hi : i < m) : (hitBits a m p).testBit i = decide (p ∣ a + 1 + 2 * i) := by
  have hp0 := hp.pos
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  unfold hitBits
  rw [← stride_eq_div hp0, Nat.testBit_shiftLeft, testBit_stride hp0, ← Bool.decide_and]
  have hf := firstHit_lt (a := a) hp0
  have hdf := dvd_firstHit ha hodd hp0
  set f := firstHit a p
  apply decide_eq_decide.mpr
  have hcop : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  constructor
  · rintro ⟨hfi, t, -, ht⟩
    have : a + 1 + 2 * i = (a + 1 + 2 * f) + p * (2 * t) := by
      have : i = f + p * t := by omega
      subst this
      ring
    rw [this]
    exact dvd_add hdf (dvd_mul_right _ _)
  · intro hd
    rcases le_or_gt f i with hfi | hfi
    · have h2 : p ∣ 2 * (i - f) := by
        have := Nat.dvd_sub hd hdf
        rwa [show a + 1 + 2 * i - (a + 1 + 2 * f) = 2 * (i - f) by omega] at this
      obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_left h2
      refine ⟨hfi, t, ?_, ht⟩
      have : p * t < p * (m / p + 1) := by
        calc p * t = i - f := ht.symm
          _ ≤ i := Nat.sub_le _ _
          _ < m := hi
          _ < p * (m / p + 1) := by
            have := Nat.lt_mul_div_succ m hp0
            linarith
      exact Nat.lt_of_mul_lt_mul_left this
    · exfalso
      have h2 : p ∣ 2 * (f - i) := by
        have := Nat.dvd_sub hdf hd
        rwa [show a + 1 + 2 * f - (a + 1 + 2 * i) = 2 * (f - i) by omega] at this
      have h3 := hcop.dvd_of_dvd_mul_left h2
      have := Nat.le_of_dvd (by omega) h3
      omega

private theorem testBit_compositeBits {a m i : ℕ} (ha : a % 2 = 0) (hi : i < m) :
    ∀ ps : List ℕ, (∀ p ∈ ps, p.Prime ∧ p ≠ 2) →
      (compositeBits a m ps).testBit i = decide (∃ p ∈ ps, p ∣ a + 1 + 2 * i)
  | [], _ => by simp [compositeBits]
  | p :: ps, hps => by
    have hp := hps p (by simp)
    have ih := testBit_compositeBits ha hi ps (fun q hq => hps q (by simp [hq]))
    simp only [compositeBits, Nat.testBit_or, testBit_hitBits ha hp.1 hp.2 hi, ih,
      List.mem_cons, exists_eq_or_imp, Bool.decide_or]

/-- The surviving bits of a block are exactly its odd primes. -/
theorem testBit_sieveBits {a m r : ℕ} (ha : a % 2 = 0) (ha2 : 2 ≤ a) (hra : r ≤ a)
    (hcov : a + 2 * m < (r+1)^2) (hr : r + 1 ≤ 65536) (i : ℕ) :
    (sieveBits a m r).testBit i = decide (i < m ∧ (a + 1 + 2 * i).Prime) := by
  unfold sieveBits
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < m
  · have hps : ∀ p ∈ Capacity.primeList 3 (r+1), p.Prime ∧ p ≠ 2 := by
      intro p hp
      obtain ⟨h3, -, hpr⟩ := (Capacity.mem_primeList hr).mp hp
      exact ⟨hpr, by omega⟩
    rw [testBit_compositeBits ha hi _ hps]
    have key : (∃ p ∈ Capacity.primeList 3 (r+1), p ∣ a + 1 + 2 * i) ↔
        ¬ (a + 1 + 2 * i).Prime := by
      constructor
      · rintro ⟨p, hp, hd⟩ hpn
        obtain ⟨h3, hpr1, -⟩ := (Capacity.mem_primeList hr).mp hp
        rcases hpn.eq_one_or_self_of_dvd p hd with h | h <;> omega
      · intro hpn
        have hn2 : 2 ≤ a + 1 + 2 * i := by omega
        refine ⟨(a + 1 + 2 * i).minFac, ?_, Nat.minFac_dvd _⟩
        apply (Capacity.mem_primeList hr).mpr
        have hmp := Nat.minFac_prime (by omega : a + 1 + 2 * i ≠ 1)
        have hsq := Nat.minFac_sq_le_self (by omega) hpn
        refine ⟨?_, ?_, hmp⟩
        · by_contra h3
          have h2 : (a + 1 + 2 * i).minFac = 2 := by
            have := hmp.two_le
            omega
          have := h2 ▸ Nat.minFac_dvd (a + 1 + 2 * i)
          omega
        · by_contra hle
          have : (r+1)^2 ≤ (a + 1 + 2 * i).minFac^2 := Nat.pow_le_pow_left (by omega) 2
          omega
    simp only [hi, key, decide_true, Bool.and_true, true_and, decide_not, Bool.true_xor,
      Bool.not_not]
  · simp [hi]

end Legendre.P2.Tree.Anchor
