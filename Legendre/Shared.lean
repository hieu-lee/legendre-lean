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

The packing result first allows an arbitrary mask retaining at least 1/e
of the primes. If a disjoint packing were maximal and this many primes
remained unused, the same test would produce one more rectangle.

This is an elementary finite analogue of shared-index projection, not an
invocation of an external tensor or zero-distribution theorem.
-/

namespace Legendre.Shared
open Finset

/-- All offsets that work on every row of S, with the natural cutoff for
indices in the band [x,2x). -/
def offsets (x : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Ioc 0 (4*x)).filter fun t => ∀ n ∈ S, n^2+t ∈ windowPrimes n

private def live (A : Finset ℕ) (n : ℕ) := (windowPrimes n).filter (· ∈ A)

private def sharedIn (A : Finset ℕ) (x : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Ioc 0 (4*x)).filter fun t => ∀ n ∈ S, n^2+t ∈ live A n

private lemma live_count {A : Finset ℕ} {x : ℕ} (hA : A ⊆ bandPrimes x) :
    (∑ n ∈ Ico x (2*x), (live A n).card) = A.card := by
  have hmap : Set.MapsTo Nat.sqrt (↑A) (↑(Ico x (2*x))) := by
    intro p hp
    obtain ⟨hl,hu⟩ := mem_Ioo.mp (mem_filter.mp (hA hp)).1
    exact mem_Ico.mpr ⟨Nat.le_sqrt'.mpr hl.le,Nat.sqrt_lt'.mpr hu⟩
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun n _ => congrArg Finset.card ?_
  ext p
  rw [live,mem_filter,mem_filter,mem_windowPrimes]
  exact ⟨fun h => ⟨h.2,h.1.2.symm⟩,fun h => ⟨⟨(mem_filter.mp (hA h.1)).2,h.2.symm⟩,h.1⟩⟩

private def rows (A S : Finset ℕ) (t : ℕ) : Finset ℕ :=
  S.filter fun n => n^2+t ∈ live A n

private lemma offset_count (A : Finset ℕ) {x n : ℕ} (hn : n ∈ Ico x (2*x)) :
    (∑ t ∈ Ioc 0 (4*x), if n^2+t ∈ live A n then (1:ℕ) else 0) =
      (live A n).card := by
  rw [sum_boole, Nat.cast_id]
  refine card_bij' (fun t _ => n^2+t) (fun p _ => p-n^2) ?_ ?_ ?_ ?_
  · intro t ht
    exact (mem_filter.mp ht).2
  · intro p hp
    obtain ⟨hl,hu⟩ := mem_Ioo.mp (mem_filter.mp (mem_filter.mp hp).1).1
    have := (mem_Ico.mp hn).2
    have he : (n+1)^2 = n^2 + 2*n + 1 := by ring
    have ht : 0 < p - n^2 ∧ p - n^2 ≤ 4*x := by omega
    exact mem_filter.mpr ⟨mem_Ioc.mpr ht, by rwa [Nat.add_sub_of_le hl.le]⟩
  · intro t _
    exact Nat.add_sub_cancel_left _ _
  · intro p hp
    exact Nat.add_sub_of_le (mem_Ioo.mp (mem_filter.mp (mem_filter.mp hp).1).1).1.le

private lemma count_by_columns (A : Finset ℕ) {x : ℕ} {S : Finset ℕ} (hs : S ⊆ Ico x (2*x)) :
    (∑ n ∈ S, (live A n).card) = ∑ t ∈ Ioc 0 (4*x), (rows A S t).card := by
  calc
    _ = ∑ n ∈ S, ∑ t ∈ Ioc 0 (4*x),
        if n^2+t ∈ live A n then (1:ℕ) else 0 :=
      sum_congr rfl fun n hn => (offset_count A (hs hn)).symm
    _ = _ := by
      rw [sum_comm]
      simp only [sum_boole, Nat.cast_id, rows]

private lemma column_choices (A S : Finset ℕ) (k t : ℕ) :
    (S.powersetCard k).filter (fun T => ∀ n ∈ T, n^2+t ∈ live A n) =
      (rows A S t).powersetCard k := by
  ext T
  simp only [mem_filter, mem_powersetCard, rows]
  constructor
  · rintro ⟨⟨hs,he⟩,hp⟩
    exact ⟨fun n hn => mem_filter.mpr ⟨hs hn, hp n hn⟩,he⟩
  · rintro ⟨hs,he⟩
    exact ⟨⟨fun _ hn => (mem_filter.mp (hs hn)).1,he⟩,
      fun _ hn => (mem_filter.mp (hs hn)).2⟩

private lemma diagonal (A : Finset ℕ) (x k : ℕ) (S : Finset ℕ) :
    (∑ T ∈ S.powersetCard k, (sharedIn A x T).card) =
      ∑ t ∈ Ioc 0 (4*x), (rows A S t).card.choose k := by
  calc
    _ = ∑ T ∈ S.powersetCard k, ∑ t ∈ Ioc 0 (4*x),
        if ∀ n ∈ T, n^2+t ∈ live A n then (1:ℕ) else 0 := by
      simp only [sharedIn, sum_boole, Nat.cast_id]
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
private lemma extract (A : Finset ℕ) {x k L : ℕ} (hk : 0 < k) {S : Finset ℕ}
    (hs : S ⊆ Ico x (2*x)) (hl : S.card ≤ L)
    (h : 4*x*k < ∑ n ∈ S, (live A n).card) :
    ∃ T ∈ S.powersetCard k, 4*x < L.choose k * (sharedIn A x T).card := by
  have hdiag : 4*x < ∑ T ∈ S.powersetCard k, (sharedIn A x T).card := by
    rw [diagonal]
    rw [count_by_columns A hs] at h
    have hbound := sum_le_sum (s := Ioc 0 (4*x))
      (fun t _ => first_to_kth (rows A S t).card k hk)
    rw [sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, Nat.nsmul_eq_mul] at hbound
    rw [show 4*x*k = 4*x*(k-1) + 4*x by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]] at h
    omega
  obtain ⟨T,ht,hmax⟩ := exists_max_image (S.powersetCard k)
    (fun T => (sharedIn A x T).card)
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
private lemma select_block {x k s e R L : ℕ} {A : Finset ℕ}
    (hA : A ⊆ bandPrimes x) (hkeep : (bandPrimes x).card ≤ e * A.card)
    (hs : 0 < s) (hk : 0 < k) (he : 0 < e)
    (hr : R = Nat.log 2 x + 2) (hl : L = 8*e*k*R) (hx : 2*s*L ≤ x) :
    ∃ S : Finset ℕ, S ⊆ Ico x (2*x) ∧ S.card ≤ L ∧
      (∀ n ∈ S, ∀ m ∈ S, n ≡ m [MOD s] ∧ n < m + s*L) ∧
      4*x*k < ∑ n ∈ S, (live A n).card := by
  have hL : 0 < L := by rw [hl,hr]; positivity
  have hR : 0 < R := by omega
  have hbase : 16 * R ≤ x := by
    have hsk : 1 ≤ s*e*k := Nat.mul_pos (Nat.mul_pos hs he) hk
    calc
      _ ≤ s*e*k*(16*R) := Nat.le_mul_of_pos_left _ hsk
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
  have localMass : ∃ q ∈ bands, 4*x*k < ∑ n ∈ block q, (live A n).card := by
    by_contra hc
    have hsum : A.card ≤ bands.card * (4*x*k) := by
      rw [← live_count hA, ← sum_fiberwise_of_maps_to hmap, ← Nat.nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun q hq => le_of_not_gt fun h => hc ⟨q,hq,h⟩
    have hlow := band_mass hr hbase
    have hu := Nat.mul_le_mul_left (4*R) (hkeep.trans (Nat.mul_le_mul_left e hsum))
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

private lemma robust_offsets {x k s e : ℕ} {A : Finset ℕ}
    (hA : A ⊆ bandPrimes x) (hkeep : (bandPrimes x).card ≤ e * A.card)
    (hs : 0 < s) (hk : 0 < k) (he : 0 < e)
    (hx : 16*s*e*k*(Nat.log 2 x + 2) ≤ x) :
    let L := 8*e*k*(Nat.log 2 x + 2)
    ∃ T : Finset ℕ, T ⊆ Ico x (2*x) ∧ T.card = k ∧
      (∀ n ∈ T, ∀ m ∈ T, n ≡ m [MOD s] ∧ n < m + s*L) ∧
      4*x < L.choose k * (sharedIn A x T).card := by
  let L := 8*e*k*(Nat.log 2 x + 2)
  have heq : 2*s*L ≤ x := by dsimp [L]; nlinarith only [hx]
  obtain ⟨S,hS,hsize,hnear,hcount⟩ := select_block hA hkeep hs hk he rfl rfl heq
  obtain ⟨T,hT,hm⟩ := extract A hk hS hsize hcount
  obtain ⟨ht,hk'⟩ := mem_powersetCard.mp hT
  exact ⟨T,ht.trans hS,hk',fun n hn m hh => hnear n (ht hn) m (ht hh),hm⟩

/-- In every band meeting the displayed size threshold, k rows in a single
residue class modulo s, spanning fewer than sL indices, share more than
4x / choose(L,k) exact prime offsets. Here L = 8k(⌊log₂ x⌋ + 2). -/
theorem shared_offsets_in_band (x k s : ℕ) (hk : 0 < k) (hs : 0 < s)
    (hx : 16*s*k*(Nat.log 2 x + 2) ≤ x) :
    let L := 8*k*(Nat.log 2 x + 2)
    ∃ T : Finset ℕ, T ⊆ Ico x (2*x) ∧ T.card = k ∧
      (∀ n ∈ T, ∀ m ∈ T, n ≡ m [MOD s] ∧ n < m + s*L) ∧
      4*x < L.choose k * (offsets x T).card := by
  obtain ⟨T,ht,hcard,hspan,hcount⟩ := robust_offsets
    (A := bandPrimes x) (e := 1) (k := k) (s := s) (by exact Finset.Subset.rfl)
    (by simp) hs hk (by decide) (by simpa using hx)
  have hsub : sharedIn (bandPrimes x) x T ⊆ offsets x T := by
    intro t ht
    obtain ⟨hlo, hall⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hlo,fun n hn => (mem_filter.mp (hall n hn)).1⟩
  exact ⟨T,ht,hcard,hspan,hcount.trans_le (Nat.mul_le_mul_left _ (card_le_card hsub))⟩

private lemma square_vs_power (a : ℕ) (ha : 7 ≤ a) : 2*a^2 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ (2:ℕ) a]
    nlinarith

private def bits (n : ℕ) := Nat.log 2 n + 1

private lemma bit_bound (n : ℕ) : n ≤ 2^(bits n) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

/-- A sufficient log₂ threshold; the inequalities in the band theorem
are sharper if numerical cutoffs are desired. -/
private def threshold (M k s e : ℕ) : ℕ :=
  let w := bits (8*e*k)
  128 + 2*(k^2 + bits M + bits s + w + 3 + k*(w+2))

private lemma large_band_sizes {x M k s e : ℕ}
    (hx : 2 ^ threshold M k s e ≤ x) :
    16*s*e*k*(Nat.log 2 x + 2) ≤ x ∧
      (8*e*k*(Nat.log 2 x + 2)).choose k * M ≤ x := by
  let r := Nat.log 2 x
  let u := Nat.log 2 r
  let w := bits (8*e*k)
  let L := 8*e*k*(r+2)
  have hr : 128 + 2*(k^2 + bits M + bits s + w + 3 + k*(w+2)) ≤ r :=
    Nat.le_log_of_pow_le (by decide) hx
  have hu : 7 ≤ u :=
    Nat.le_log_of_pow_le (by decide) (by change 128 ≤ r; omega)
  have hsq : 2*u^2 ≤ r := (square_vs_power _ hu).trans (Nat.pow_log_le_self _ (by omega))
  have he : 2^r ≤ x := Nat.pow_log_le_self _ (by
    exact (lt_of_lt_of_le (by positivity) hx).ne')
  have hL : L ≤ 2 ^ (w+(u+2)) := by
    have hr' : r + 2 ≤ 2 ^ (u+2) := by
      have hh : r ≤ 2^(u+1) := bit_bound r
      rw [show u+2 = (u+1)+1 by omega,pow_succ]
      omega
    rw [pow_add]
    exact Nat.mul_le_mul (bit_bound _) hr'
  have h1 : 2*s*L ≤ 2^r := by
    calc
      _ ≤ 2*(2^(bits s))*2^(w+(u+2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (bit_bound _)) hL
      _ = 2 ^ (1+bits s+(w+(u+2))) := by
        conv_rhs => rw [pow_add, pow_add, pow_one]
      _ ≤ 2^r := by
        apply Nat.pow_le_pow_right (by decide)
        have := Nat.le_self_pow (by decide : 2 ≠ 0) u
        omega
  have h2 : L.choose k * M ≤ 2^r := by
    calc
      _ ≤ (2 ^ (w+(u+2))) ^ k * 2^(bits M) := Nat.mul_le_mul
        ((Nat.choose_le_pow L k).trans (Nat.pow_le_pow_left hL k)) (bit_bound M)
      _ = 2 ^ ((w+(u+2))*k + bits M) := by
        conv_rhs => rw [pow_add, pow_mul]
      _ ≤ 2^r := by
        apply Nat.pow_le_pow_right (by decide)
        nlinarith only [hr,hsq,two_mul_le_add_sq k u, Nat.zero_le (bits s), Nat.zero_le w]
  constructor
  · have hc : 16*s*e*k*(r+2) = 2*s*L := by dsimp [L]; ring
    exact hc.trans_le (h1.trans he)
  · exact h2.trans he

private lemma large_band (N M k s : ℕ) :
    ∃ x : ℕ, N < x ∧ 16*s*k*(Nat.log 2 x + 2) ≤ x ∧
      (8*k*(Nat.log 2 x + 2)).choose k * M ≤ x := by
  let x := N+1 + 2^(threshold M k s 1)
  have hx : 2^(threshold M k s 1) ≤ x := Nat.le_add_left _ _
  refine ⟨x, Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_add_right _ _), ?_⟩
  simpa only [Nat.mul_one] using large_band_sizes hx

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


/-- The arithmetic entries of a k by m rectangle share the same row
indices and column offsets. Both spans and the residue agreement are local
to the rectangle. Different rectangles may have different residues. -/
def IsPrimeRectangle (x k m s e : ℕ) (V : Finset ℕ) : Prop :=
  let L := 8*e*k*(Nat.log 2 x + 2)
  V.card = k*m ∧ ∃ S T : Finset ℕ, S ⊆ Ico x (2*x) ∧ S.card = k ∧ T.card = m ∧
    V = (S ×ˢ T).image (fun z => z.1^2+z.2) ∧
    (∀ n ∈ S, ∀ n' ∈ S, n ≡ n' [MOD s] ∧ n < n' + s*L) ∧
    (∀ t ∈ T, ∀ u ∈ T, t ≡ u [MOD s] ∧ t < u + 2*s*m*L.choose k) ∧
    ∃ a : ℕ, ∀ n ∈ S, ∀ t ∈ T,
      Nat.Prime (n^2+t) ∧ n^2 < n^2+t ∧ n^2+t < (n+1)^2 ∧ n^2+t ≡ a [MOD s]

/-- Masked diagonal extraction. We may choose *any* fraction at least 1/e
of the band primes before the simultaneous test. -/
theorem rectangle_in_mask {x k m s e : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hs : 0 < s) (he : 0 < e)
    (hx : 16*s*e*k*(Nat.log 2 x + 2) ≤ x)
    (hsize : s*m*(8*e*k*(Nat.log 2 x + 2)).choose k ≤ x)
    {A : Finset ℕ} (hA : A ⊆ bandPrimes x) (hkeep : (bandPrimes x).card ≤ e * A.card) :
    ∃ V ⊆ A, V.Nonempty ∧ IsPrimeRectangle x k m s e V := by
  obtain ⟨S,hS,hk',hspan,hcommon⟩ := robust_offsets hA hkeep hs hk he hx
  obtain ⟨U,hU,hM,hu⟩ := column_block (M := m-1) hs
    (show sharedIn A x S ⊆ Ioc 0 (4*x) from filter_subset _ _)
    hcommon (by rwa [Nat.sub_add_cancel hm])
  rw [Nat.sub_add_cancel hm] at hu
  have htpos : 0 < (U.powersetCard m).card := by
    rw [card_powersetCard]
    exact Nat.choose_pos (by omega)
  obtain ⟨T,ht⟩ := card_pos.mp htpos
  obtain ⟨htU,htm⟩ := mem_powersetCard.mp ht
  have hcell : ∀ n ∈ S, ∀ t ∈ T, n^2+t ∈ windowPrimes n ∧ n^2+t ∈ A := by
    intro n hn t htt
    exact mem_filter.mp ((mem_filter.mp (hU (htU htt))).2 n hn)
  let V := (S ×ˢ T).image (fun z => z.1^2+z.2)
  have hc : V.card = k*m := by
    dsimp only [V]
    rw [card_image_of_injOn,card_product,hk',htm]
    intro a ha b hb heq
    obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
    obtain ⟨hb₁,hb₂⟩ := mem_product.mp hb
    obtain ⟨h₁,h₂⟩ := (prime_cell_injective (hcell _ ha₁ _ ha₂).1
      (hcell _ hb₁ _ hb₂).1).mp heq
    exact Prod.ext h₁ h₂
  have hv : V ⊆ A := by
    intro p hp
    obtain ⟨⟨n,t⟩,hnt,rfl⟩ := mem_image.mp hp
    obtain ⟨hn,htt⟩ := mem_product.mp hnt
    exact (hcell _ hn _ htt).2
  obtain ⟨n₀,h₀⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨t₀,ht₀⟩ := card_pos.mp (show 0 < T.card by omega)
  refine ⟨V,hv,card_pos.mp (by rw [hc];exact Nat.mul_pos hk hm),hc,S,T,hS,hk',htm,rfl,
    hspan,fun t ht u hu' => hu t (htU ht) u (htU hu'),n₀^2+t₀,?_⟩
  intro n hn t htt
  obtain ⟨hI,hp⟩ := mem_filter.mp (hcell n hn t htt).1
  obtain ⟨hlo,hhi⟩ := mem_Ioo.mp hI
  exact ⟨hp,hlo,hhi, ((hspan n hn n₀ h₀).1.pow 2).add (hu t (htU htt) t₀ (htU ht₀)).1⟩

private lemma pack {B : Finset ℕ} {e : ℕ} {ok : Finset ℕ → Prop}
    (extract : ∀ A ⊆ B, B.card ≤ e*A.card → ∃ V ⊆ A, V.Nonempty ∧ ok V) :
    ∃ F : Finset (Finset ℕ), (∀ V ∈ F, V ⊆ B ∧ ok V) ∧
      (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) ∧
      e * (B \ F.biUnion id).card < B.card := by
  classical
  let families := B.powerset.powerset.filter fun F =>
    (∀ V ∈ F, ok V) ∧ (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V)
  have hne : families.Nonempty := ⟨∅,by simp [families]⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image families Finset.card hne
  obtain ⟨hsub,hok,hdis⟩ := mem_filter.mp hF
  have hFB : F ⊆ B.powerset := mem_powerset.mp hsub
  refine ⟨F,fun V hV => ⟨mem_powerset.mp (hFB hV),hok V hV⟩,hdis,?_⟩
  by_contra hbad
  obtain ⟨V,hV,hvne,hvok⟩ := extract _ sdiff_subset (le_of_not_gt hbad)
  have hd : ∀ U ∈ F, Disjoint V U := by
    intro U hU
    exact disjoint_left.mpr fun p hp hp' =>
      (mem_sdiff.mp (hV hp)).2 (mem_biUnion.mpr ⟨U,hU,hp'⟩)
  have hvnew : V ∉ F := by
    intro hh
    obtain ⟨p,hp⟩ := hvne
    exact disjoint_left.mp (hd V hh) hp hp
  have hgood : insert V F ∈ families := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr
      ⟨mem_powerset.mpr (hV.trans sdiff_subset), hFB⟩),?_,?_⟩
    · intro U hU
      rcases mem_insert.mp hU with rfl | hu
      · exact hvok
      · exact hok U hu
    · intro W hw X hX hne'
      rcases mem_insert.mp hw with rfl | hw' <;> rcases mem_insert.mp hX with rfl | hx'
      · exact (hne' rfl).elim
      · exact hd _ hx'
      · exact (hd _ hw').symm
      · exact hdis _ hw' _ hx' hne'
  have := hmax _ hgood
  rw [card_insert_of_notMem hvnew] at this
  omega

/-- Pack all but strictly less than a 1/e fraction of the primes between
x² and (2x)² into pairwise disjoint k by m rectangles. Every rectangle has
a common offset set across the rows, an explicit bound on both spans and
a single residue class modulo the requested positive modulus s. -/
theorem rectangle_packing (x k m s e : ℕ) (hk : 0 < k) (hm : 0 < m)
    (hs : 0 < s) (he : 0 < e)
    (hx : 16*s*e*k*(Nat.log 2 x + 2) ≤ x)
    (hsize : s*m*(8*e*k*(Nat.log 2 x + 2)).choose k ≤ x) :
    ∃ F : Finset (Finset ℕ), (∀ V ∈ F, V ⊆ bandPrimes x ∧ IsPrimeRectangle x k m s e V) ∧
      (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) ∧
      e * (bandPrimes x \ F.biUnion id).card < (bandPrimes x).card :=
  pack fun _ hA hkeep => rectangle_in_mask hk hm hs he hx hsize hA hkeep

/-- For any fixed dimensions, modulus and error denominator, the disjoint
packing conclusion holds in **every** sufficiently high band. -/
theorem eventual_rectangle_packing (k m s e : ℕ) (hk : 0 < k) (hm : 0 < m)
    (hs : 0 < s) (he : 0 < e) :
    ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
      ∃ F : Finset (Finset ℕ), (∀ V ∈ F, V ⊆ bandPrimes x ∧ IsPrimeRectangle x k m s e V) ∧
        (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) ∧
        e * (bandPrimes x \ F.biUnion id).card < (bandPrimes x).card := by
  refine ⟨2 ^ threshold (s*m) k s e, ?_⟩
  intro x hx
  obtain ⟨h1,h2⟩ := large_band_sizes hx
  rw [Nat.mul_comm] at h2
  exact rectangle_packing x k m s e hk hm hs he h1 h2

end Legendre.Shared
