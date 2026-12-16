import Legendre.Research
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Shared prime offsets across nearby square windows

Rows are indices n; columns are offsets t. An entry is one precisely when n²+t
is a prime of the strict square window at n. The k-fold simultaneous test must
keep the *same* offset on all k rows. Counting its diagonal by columns gives
an exact binomial moment, with no independence assumption. Localization to
a short arithmetic block before averaging controls both span and congruence.

This is an elementary finite analogue of shared-index projection, not an
invocation of an external tensor or zero-distribution theorem.
-/

namespace Legendre.Shared
open Finset

/-- All offsets that work on every row of S, with the natural cutoff for
indices in the band [x,2x). -/
def offsets (x : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Ioc 0 (4*x)).filter fun t => ∀ n ∈ S, n^2+t ∈ windowPrimes n

private def rows (S : Finset ℕ) (t : ℕ) : Finset ℕ :=
  S.filter fun n => n^2+t ∈ windowPrimes n

private lemma offset_count {x n : ℕ} (hn : n ∈ Ico x (2*x)) :
    (∑ t ∈ Ioc 0 (4*x), if n^2+t ∈ windowPrimes n then (1:ℕ) else 0) =
      (windowPrimes n).card := by
  rw [sum_boole, Nat.cast_id]
  refine card_bij' (fun t _ => n^2+t) (fun p _ => p-n^2) ?_ ?_ ?_ ?_
  · intro t ht
    exact (mem_filter.mp ht).2
  · intro p hp
    obtain ⟨hl,hu⟩ := mem_Ioo.mp (mem_filter.mp hp).1
    have := (mem_Ico.mp hn).2
    have he : (n+1)^2 = n^2 + 2*n + 1 := by ring
    have ht : 0 < p - n^2 ∧ p - n^2 ≤ 4*x := by omega
    exact mem_filter.mpr ⟨mem_Ioc.mpr ht, by rwa [Nat.add_sub_of_le hl.le]⟩
  · intro t _
    exact Nat.add_sub_cancel_left _ _
  · intro p hp
    exact Nat.add_sub_of_le (mem_Ioo.mp (mem_filter.mp hp).1).1.le

private lemma count_by_columns {x : ℕ} {S : Finset ℕ} (hs : S ⊆ Ico x (2*x)) :
    (∑ n ∈ S, (windowPrimes n).card) = ∑ t ∈ Ioc 0 (4*x), (rows S t).card := by
  calc
    _ = ∑ n ∈ S, ∑ t ∈ Ioc 0 (4*x),
        if n^2+t ∈ windowPrimes n then (1:ℕ) else 0 :=
      sum_congr rfl fun n hn => (offset_count (hs hn)).symm
    _ = _ := by
      rw [sum_comm]
      simp only [sum_boole, Nat.cast_id, rows]

private lemma column_choices (S : Finset ℕ) (k t : ℕ) :
    (S.powersetCard k).filter (fun T => ∀ n ∈ T, n^2+t ∈ windowPrimes n) =
      (rows S t).powersetCard k := by
  ext T
  simp only [mem_filter, mem_powersetCard, rows]
  constructor
  · rintro ⟨⟨hs,he⟩,hp⟩
    exact ⟨fun n hn => mem_filter.mpr ⟨hs hn, hp n hn⟩,he⟩
  · rintro ⟨hs,he⟩
    exact ⟨⟨fun _ hn => (mem_filter.mp (hs hn)).1,he⟩,
      fun _ hn => (mem_filter.mp (hs hn)).2⟩

private lemma diagonal (x k : ℕ) (S : Finset ℕ) :
    (∑ T ∈ S.powersetCard k, (offsets x T).card) =
      ∑ t ∈ Ioc 0 (4*x), (rows S t).card.choose k := by
  calc
    _ = ∑ T ∈ S.powersetCard k, ∑ t ∈ Ioc 0 (4*x),
        if ∀ n ∈ T, n^2+t ∈ windowPrimes n then (1:ℕ) else 0 := by
      simp only [offsets, sum_boole, Nat.cast_id]
    _ = _ := by
      rw [sum_comm]
      simp only [sum_boole, Nat.cast_id, column_choices, card_powersetCard]

private lemma first_to_kth (a k : ℕ) (hk : 0 < k) : a ≤ k-1 + a.choose k := by
  cases k with
  | zero => omega
  | succ k =>
    induction a with
    | zero => omega
    | succ a ih =>
      by_cases h : k ≤ a
      · have := Nat.choose_pos h
        rw [Nat.choose_succ_succ]
        simp only [Nat.succ_eq_add_one] at ih ⊢
        omega
      · omega

/-- A k-fold diagonal estimate: a block with sufficient total prime
incidence has many offsets shared by some k distinct rows. -/
private lemma extract {x k L : ℕ} (hk : 0 < k) {S : Finset ℕ}
    (hs : S ⊆ Ico x (2*x)) (hl : S.card ≤ L)
    (h : 4*x*k < ∑ n ∈ S, (windowPrimes n).card) :
    ∃ T ∈ S.powersetCard k, 4*x < L.choose k * (offsets x T).card := by
  have hdiag : 4*x < ∑ T ∈ S.powersetCard k, (offsets x T).card := by
    rw [diagonal]
    rw [count_by_columns hs] at h
    have hbound := sum_le_sum (s := Ioc 0 (4*x))
      (fun t _ => first_to_kth (rows S t).card k hk)
    rw [sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, Nat.nsmul_eq_mul] at hbound
    rw [show 4*x*k = 4*x*(k-1) + 4*x by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]] at h
    omega
  obtain ⟨T,ht,hmax⟩ := exists_max_image (S.powersetCard k)
    (fun T => (offsets x T).card)
    (nonempty_of_sum_ne_zero (Nat.ne_of_gt ((Nat.zero_le _).trans_lt hdiag)))
  have hcap := sum_le_card_nsmul _ _ _ hmax
  rw [card_powersetCard, Nat.nsmul_eq_mul] at hcap
  exact ⟨T,ht,hdiag.trans_le (hcap.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose k hl)))⟩

private lemma band_mass {x R : ℕ} (hr : R = Nat.log 2 x + 2) (hx : 16*R ≤ x) :
    3 * x^2 < 4*R*(bandPrimes x).card := by
  have hx2 : 2 ≤ x := by omega
  have h := band_lower_bound hx2 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le
  change x^2 < (Nat.log 2 x + 2) * (1+x+(bandPrimes x).card) at h
  rw [← hr] at h
  have h1 := Nat.mul_le_mul_right (1+x) hx
  nlinarith only [h, h1, hx2]

/-- Divide the band by residues and consecutive blocks of L quotient values. -/
private lemma select_block {x k s R L : ℕ} (hs : 0 < s) (hk : 0 < k)
    (hr : R = Nat.log 2 x + 2) (hl : L = 8*k*R) (hx : 2*s*L ≤ x) :
    ∃ S : Finset ℕ, S ⊆ Ico x (2*x) ∧ S.card ≤ L ∧
      (∀ n ∈ S, ∀ m ∈ S, n ≡ m [MOD s] ∧ n < m + s*L) ∧
      4*x*k < ∑ n ∈ S, (windowPrimes n).card := by
  have hL : 0 < L := by rw [hl,hr]; positivity
  have hR : 0 < R := by omega
  have hbase : 16 * R ≤ x := by
    have hsk : 1 ≤ s*k := Nat.mul_pos hs hk
    calc
      _ ≤ s*k*(16*R) := Nat.le_mul_of_pos_left _ hsk
      _ = 2*s*L := by rw [hl]; ring
      _ ≤ _ := hx
  let bands := range s ×ˢ range (x/(s*L)+1)
  let f (n : ℕ) := ((n-x)%s, (n-x)/s/L)
  let r (n : ℕ) := (n-x)/s%L
  let block (q : ℕ × ℕ) := (Ico x (2*x)).filter fun n => f n = q
  have hmap : ∀ n ∈ Ico x (2*x), f n ∈ bands := by
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hs), mem_range.mpr ?_⟩
    change (n-x)/s/L < x/(s*L)+1
    rw [Nat.div_div_eq_div_mul]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have hsize : 2 * bands.card * L ≤ 3*x := by
    dsimp only [bands]
    rw [card_product, card_range, card_range]
    calc
      _ = 2*(x/(s*L)*(s*L)) + 2*s*L := by ring
      _ ≤ _ := by have := Nat.div_mul_le_self x (s*L); omega
  have localMass : ∃ q ∈ bands, 4*x*k < ∑ n ∈ block q, (windowPrimes n).card := by
    by_contra hc
    have hsum : (bandPrimes x).card ≤ bands.card * (4*x*k) := by
      rw [band_card_eq_sum, ← sum_fiberwise_of_maps_to hmap, ← Nat.nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun q hq => le_of_not_gt fun h => hc ⟨q,hq,h⟩
    have hlow := band_mass hr hbase
    have hu := Nat.mul_le_mul_left (4*R) hsum
    have hhigh := Nat.mul_le_mul_right x hsize
    rw [hl] at hhigh
    nlinarith only [hlow,hu,hhigh]
  obtain ⟨q,_,h⟩ := localMass
  let u := x + (q.1 + s*(L*q.2))
  have hrepr : ∀ n ∈ block q, u + s*r n = n := by
    intro n hn
    obtain ⟨hn',he⟩ := mem_filter.mp hn
    dsimp only [u,r]
    rw [← he]
    change x + ((n-x)%s + s*(L*((n-x)/s/L))) + s*((n-x)/s%L) = n
    rw [add_assoc x, add_assoc, ← mul_add, Nat.div_add_mod, Nat.mod_add_div,
      Nat.add_sub_of_le (mem_Ico.mp hn').1]
  refine ⟨block q,filter_subset _ _,?_,?_,h⟩
  · rw [← card_range L]
    apply card_le_card_of_injOn r (fun _ _ => mem_range.mpr (Nat.mod_lt _ hL))
    intro n hn m hm he
    exact (hrepr n hn).symm.trans ((congrArg (fun a => u+s*a) he).trans (hrepr m hm))
  · intro n hn m hm
    have hnr : r n < L := Nat.mod_lt _ hL
    have hlt : s*r n < s*L := Nat.mul_lt_mul_of_pos_left hnr hs
    rw [← hrepr n hn, ← hrepr m hm]
    constructor
    · simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    · omega

/-- In every band meeting the displayed size threshold, k rows in a single
residue class modulo s, spanning fewer than sL indices, share more than
4x / choose(L,k) exact prime offsets. Here L = 8k(⌊log₂ x⌋ + 2). -/
theorem shared_offsets_in_band (x k s : ℕ) (hk : 0 < k) (hs : 0 < s)
    (hx : 16*s*k*(Nat.log 2 x + 2) ≤ x) :
    let L := 8*k*(Nat.log 2 x + 2)
    ∃ T : Finset ℕ, T ⊆ Ico x (2*x) ∧ T.card = k ∧
      (∀ n ∈ T, ∀ m ∈ T, n ≡ m [MOD s] ∧ n < m + s*L) ∧
      4*x < L.choose k * (offsets x T).card := by
  let L := 8*k*(Nat.log 2 x + 2)
  have he : 2*s*L ≤ x := by dsimp [L]; nlinarith only [hx]
  obtain ⟨S,hS,hsize,hnear,hcount⟩ := select_block hs hk rfl rfl he
  obtain ⟨T,hT,hm⟩ := extract hk hS hsize hcount
  obtain ⟨ht,hk'⟩ := mem_powersetCard.mp hT
  exact ⟨T,ht.trans hS,hk',fun n hn m hh => hnear n (ht hn) m (ht hh),hm⟩


private lemma square_vs_power (a : ℕ) (ha : 4 ≤ a) : a^2 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ (2:ℕ) a]
    nlinarith

/-- An elementary way to choose the band high enough for the rectangle to
contain any prescribed number of columns. No asymptotic result is used. -/
private lemma large_band (N M k s : ℕ) :
    ∃ x : ℕ, N < x ∧ 16*s*k*(Nat.log 2 x + 2) ≤ x ∧
      (8*k*(Nat.log 2 x + 2)).choose k * M ≤ x := by
  let u := N + M + s + 3*k + 8
  let r := 2 ^ u
  let L := 8*k*(r+2)
  have hu : 4 ≤ u := by dsimp [u]; omega
  have hr : u^2 ≤ r := square_vs_power _ hu
  have hL : L ≤ 2 ^ (k+u+4) := by
    have hr' : r + 2 ≤ 2 ^ (u+1) := by
      rw [pow_succ]
      change r + 2 ≤ r * 2
      have : u < r := Nat.lt_two_pow_self
      omega
    calc
      _ ≤ 8*(2^k)*2^(u+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) hr'
      _ = 2 ^ (k+u+4) := by
        conv_rhs => rw [show k+u+4 = 3+k+(u+1) by omega, pow_add, pow_add]
        rfl
  have h1 : 2*s*L ≤ 2^r := by
    calc
      _ ≤ 2*(2^s)*2^(k+u+4) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) hL
      _ = 2 ^ (1+s+(k+u+4)) := by
        conv_rhs => rw [pow_add, pow_add, pow_one]
      _ ≤ 2^r := by
        apply Nat.pow_le_pow_right (by decide)
        have : 1+s+(k+u+4) ≤ 2*u := by dsimp [u]; omega
        nlinarith
  have h2 : L.choose k * M ≤ 2^r := by
    calc
      _ ≤ (2 ^ (k+u+4)) ^ k * 2^M := Nat.mul_le_mul
        ((Nat.choose_le_pow L k).trans (Nat.pow_le_pow_left hL k)) Nat.lt_two_pow_self.le
      _ = 2 ^ ((k+u+4)*k + M) := by
        conv_rhs => rw [pow_add, pow_mul]
      _ ≤ 2^r := by
        apply Nat.pow_le_pow_right (by decide)
        have hka : k+u+4 ≤ 2*u := by dsimp [u]; omega
        have hkb : 2*k+1 ≤ u := by dsimp [u]; omega
        have hm : M ≤ u := by dsimp [u]; omega
        nlinarith only [Nat.mul_le_mul_right k hka, Nat.mul_le_mul_left u hkb, hm, hr]
  refine ⟨2^r, ?_, ?_⟩
  · have hn : N ≤ u := by dsimp [u]; omega
    exact (hn.trans_lt Nat.lt_two_pow_self).trans Nat.lt_two_pow_self
  · rw [Nat.log_pow (by decide : 1 < 2)]
    exact ⟨by dsimp only [L] at h1; nlinarith only [h1], h2⟩

private lemma column_block {x C M s : ℕ} (hs : 0 < s) {U : Finset ℕ}
    (hU : U ⊆ Ioc 0 (4*x)) (hu : 4*x < C * U.card) (hx : s*(M+1)*C ≤ x) :
    ∃ T : Finset ℕ, T ⊆ U ∧ M < T.card ∧
      ∀ t ∈ T, ∀ u ∈ T, t ≡ u [MOD s] ∧ t < u + 2*s*(M+1)*C := by
  let L := 2*s*(M+1)*C
  have hc : 0 < C := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) hu)
  have hl : 0 < L := by dsimp [L]; positivity
  let bands := range s ×ˢ range (4*x/L+1)
  let f (t : ℕ) := (t%s,t/L)
  have hmap : Set.MapsTo f (↑U) (↑bands) := by
    intro t ht
    have := (mem_Ioc.mp (hU ht)).2
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt t hs),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right this))⟩
  have hh : C * (bands.card * M) ≤ 3*x := by
    apply le_trans (Nat.mul_le_mul_left C (Nat.mul_le_mul_left bands.card (Nat.le_succ M)))
    dsimp only [bands]
    rw [card_product, card_range, card_range]
    let j := 4*x/L
    have hj : j * (2*s*(M+1)*C) ≤ 4*x := Nat.div_mul_le_self _ _
    change C * (s * (j+1) * (M+1)) ≤ 3*x
    nlinarith only [hj,hx]
  have hmany : ∃ q ∈ bands, M < (U.filter fun t => f t = q).card := by
    by_contra hb
    have hbound : U.card ≤ bands.card * M := by
      rw [card_eq_sum_card_fiberwise hmap, ← Nat.nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun q hq => le_of_not_gt fun h => hb ⟨q,hq,h⟩)
    have h := hu.trans_le ((Nat.mul_le_mul_left C hbound).trans hh)
    omega
  obtain ⟨q,_,h⟩ := hmany
  refine ⟨_, filter_subset _ _, h, ?_⟩
  intro t ht u hu'
  have he : f t = f u := (mem_filter.mp ht).2.trans (mem_filter.mp hu').2.symm
  have hq : t/L = u/L := congrArg Prod.snd he
  have ht' : t < t/L * L + L := Nat.lt_div_mul_add hl
  rw [hq] at ht'
  exact ⟨congrArg Prod.fst he, ht'.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self u L) _)⟩

/-- A rectangle of simultaneous prime values in a prescribed band. Both
dimensions are localized: row span is less than sL, column span less
than 2s(M+1)C. Here L = 8k(⌊log₂ x⌋ + 2) and C = choose(L,k). -/
theorem rectangles_in_band (x M k s : ℕ) (hk : 0 < k) (hs : 0 < s)
    (hx : 16*s*k*(Nat.log 2 x + 2) ≤ x)
    (hsize : s*(M+1)*(8*k*(Nat.log 2 x + 2)).choose k ≤ x) :
    let L := 8*k*(Nat.log 2 x + 2)
    ∃ S T : Finset ℕ, S ⊆ Ico x (2*x) ∧ S.card = k ∧ M < T.card ∧
      (∀ n ∈ S, ∀ m ∈ S, n ≡ m [MOD s] ∧ n < m + s*L) ∧
      (∀ t ∈ T, ∀ u ∈ T, t ≡ u [MOD s] ∧ t < u + 2*s*(M+1)*L.choose k) ∧
      ∃ a : ℕ, ∀ n ∈ S, ∀ t ∈ T,
        Nat.Prime (n^2+t) ∧ n^2 < n^2+t ∧ n^2+t < (n+1)^2 ∧ n^2+t ≡ a [MOD s] := by
  obtain ⟨S,hS,hk',hspan,hcommon⟩ := shared_offsets_in_band x k s hk hs hx
  obtain ⟨T,hT,hM,ht⟩ := column_block hs (show offsets x S ⊆ Ioc 0 (4*x) from filter_subset _ _)
    hcommon hsize
  obtain ⟨n₀,h₀⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨t₀,ht₀⟩ := card_pos.mp (show 0 < T.card by omega)
  refine ⟨S,T,hS,hk',hM,hspan,ht,n₀^2+t₀,?_⟩
  intro n hn t htt
  have hw := (mem_filter.mp (hT htt)).2 n hn
  obtain ⟨hI,hp⟩ := mem_filter.mp hw
  obtain ⟨hlo,hhi⟩ := mem_Ioo.mp hI
  exact ⟨hp,hlo,hhi, ((hspan n hn n₀ h₀).1.pow 2).add (ht t htt t₀ ht₀).1⟩

/-- Arbitrarily large rectangles of primes on nearby square windows. For
each modulus s, all k rows use the very same set of more than M offsets.
All resulting primes can additionally be taken in one common residue class
modulo s. Neither that class nor any offset is prescribed in advance. -/
theorem prime_rectangles (N M k s : ℕ) (hk : 0 < k) (hs : 0 < s) :
    ∃ x : ℕ, N < x ∧ ∃ S T : Finset ℕ, S ⊆ Ico x (2*x) ∧ S.card = k ∧ M < T.card ∧
      (∀ n ∈ S, ∀ m ∈ S, n ≡ m [MOD s] ∧ n < m + s*(8*k*(Nat.log 2 x + 2))) ∧
      (∀ t ∈ T, ∀ u ∈ T, t ≡ u [MOD s] ∧
        t < u + 2*s*(M+1)*(8*k*(Nat.log 2 x + 2)).choose k) ∧
      ∃ a : ℕ, ∀ n ∈ S, ∀ t ∈ T,
        Nat.Prime (n^2+t) ∧ n^2 < n^2+t ∧ n^2+t < (n+1)^2 ∧ n^2+t ≡ a [MOD s] := by
  obtain ⟨x,hx,hsize,hcount⟩ := large_band N (s*(M+1)) k s
  rw [Nat.mul_comm] at hcount
  exact ⟨x,hx,rectangles_in_band x M k s hk hs hsize hcount⟩

/-- The arithmetic entry of a valid cell identifies the row and offset.
Thus entries of the prime rectangles above are pairwise distinct. -/
theorem prime_cell_injective {n m t u : ℕ}
    (hn : n^2+t ∈ windowPrimes n) (hm : m^2+u ∈ windowPrimes m) :
    n^2+t = m^2+u ↔ n = m ∧ t = u := by
  constructor
  · intro he
    have h₁ := (mem_windowPrimes.mp hn).2
    have h₂ := (mem_windowPrimes.mp hm).2
    rw [he] at h₁
    have hnm := h₁.trans h₂.symm
    subst m
    exact ⟨rfl,Nat.add_left_cancel he⟩
  · rintro ⟨rfl,rfl⟩
    rfl

end Legendre.Shared
