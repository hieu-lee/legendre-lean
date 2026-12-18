import Legendre.SignedProfile
import Legendre.SmallEuler
import Legendre.Sharp

/-!
# A signed seed with no additive width requirement

The seven upper comparisons use smaller initial prime sets. The lower
comparison subtracts a single cofactor shell, still sifted by the first
eleven primes. At width 2^38 and above the 31-prime inclusion-exclusion
bound already beats both polynomial tails.
-/
namespace Legendre.Profile
open Finset Rough

def discrepancy (S : Finset ℕ) (a b : ℕ) (x : ℚ) : ℚ :=
  (sift S a b).card - x*density S

def accurate (M : ℚ) (S : Finset ℕ) : Prop :=
  ∀ (t a b : ℕ) (x : ℚ), 0 < t → aligned a b x → 2^t ≤ x →
    discrepancy S a b x ≤ upper (t/M)*(x*density S) ∧
    -discrepancy S a b x ≤ lower (t/M)*(x*density S)

theorem through_mono {u v : ℕ} (h : u ≤ v) : through u ⊆ through v := by
  intro p hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans h⟩,(mem_filter.mp hp).2⟩

private theorem density_lo : 113/1000 ≤ density (through 128) := euler_small.1.1

private theorem odd_error {a b : ℕ} {x : ℚ} (ha : aligned a b x) :
    error {2} a b x ≤ 1 := by
  have hh := sift_insert (S := ∅) (by simp [primes]) Nat.prime_two (by simp) a b
  have hz (u v : ℕ) : (sift ∅ u v).card = v-u := by simp [sift]
  rw [hz,hz] at hh
  change (sift {2} a b).card + (b/2-a/2) = b-a at hh
  have hab := ha.1
  have h1 : 2*((sift {2} a b).card)+1 ≤ b+2-a := by
    omega
  have h2 : b ≤ a + 2*((sift {2} a b).card)+1 := by
    omega
  have hb : 2*((sift {2} a b).card:ℚ)+1+a ≤ b+2 := by
    exact_mod_cast (show 2*((sift {2} a b).card)+1+a ≤ b+2 by omega)
  have hc : (b:ℚ) ≤ a + 2*((sift {2} a b).card:ℚ)+1 := by exact_mod_cast h2
  rw [error,abs_le,show density {2} = 1/2 by decide +kernel]
  obtain ⟨hl,hu⟩ := abs_le.mp ha.2
  constructor <;> linarith only [hb,hc,hl,hu]

private theorem even_error {S : Finset ℕ} (hS : primes S) (he : 2 ∉ S)
    {a b : ℕ} {x : ℚ} (ha : aligned a b x) : error (insert 2 S) a b x ≤ 2^S.card := by
  induction S using Finset.induction_on generalizing a b x with
  | empty => simpa only [card_empty,pow_zero,insert_empty_eq] using odd_error ha
  | @insert p S hp ih =>
    have hS' : primes S := fun q hq => hS q (mem_insert_of_mem hq)
    have hpp := hS p (mem_insert_self _ _)
    have he' : 2 ∉ S := fun h => he (mem_insert_of_mem h)
    have hS2 : primes (insert 2 S) := by
      intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact Nat.prime_two
      exact hS' _ hq
    have hp2 : p ∉ insert 2 S := by simp at he ⊢; exact ⟨Ne.symm he.1,hp⟩
    rw [insert_comm,card_insert_of_notMem hp,pow_succ]
    exact (error_insert hS2 hpp hp2 a b x).trans (by
      linarith only [ih hS' he' ha, ih hS' he' (aligned_div ha hpp.pos)])

/-- Count odd labels first, then impose the remaining wheel primes. -/
theorem short_upper {u z a b : ℕ} {x : ℚ} (ha : aligned a b x) (h : u ≤ z) :
    ((sift (through z) a b).card:ℚ) ≤ x*density (through u) + 2^((through u).card-1) := by
  by_cases hu : 2 ≤ u
  case neg =>
    have hz : through u = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      exact hu ((mem_filter.mp hp).2.two_le.trans (mem_Ioc.mp (mem_filter.mp hp).1).2)
    have ht := error_crude (S := through u) (fun _ f => (mem_filter.mp f).2) ha
    have hs : ((sift (through z) a b).card:ℚ) ≤ (sift (through u) a b).card :=
      by exact_mod_cast sift_mono (through_mono h) a b
    rw [error,abs_le,hz] at ht
    rw [hz] at hs ⊢
    simpa only [card_empty,Nat.zero_sub] using hs.trans (sub_le_iff_le_add'.mp ht.2)
  have he : 2 ∈ through u :=
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,hu⟩,Nat.prime_two⟩
  have hS : primes ((through u).erase 2) := fun _ hq => (mem_filter.mp (mem_erase.mp hq).2).2
  have ht := even_error hS (notMem_erase _ _) ha
  rw [insert_erase he,card_erase_of_mem he,error,abs_le] at ht
  have hs : ((sift (through z) a b).card:ℚ) ≤ (sift (through u) a b).card :=
    by exact_mod_cast sift_mono (through_mono h) a b
  linarith only [hs,ht.2]

private abbrev test_upper (l r u : ℕ) : Prop :=
  u ≤ 128 ∧ density (through u) + 2^((through u).card-1)/(2:ℚ)^l ≤
    (1+upper (r/8))*density (through 128)

private theorem small_upper {t a b : ℕ} {x : ℚ} (ht : 0 < t) (ht' : t ≤ 37)
    (ha : aligned a b x) (hx : 2^t ≤ x) :
    discrepancy (through 128) a b x ≤ upper (t/8)*(x*density (through 128)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hD : 0 < density (through 128) := lt_of_lt_of_le (by norm_num) density_lo
  have step {l r u : ℕ} (hh : test_upper l r u) (hl : l ≤ t) (hr : t ≤ r) :
      discrepancy (through 128) a b x ≤ upper (t/8)*(x*density (through 128)) := by
    have hu := upper_anti (div_pos (by exact_mod_cast ht : (0:ℚ) < t) (by norm_num : (0:ℚ) < 8))
      (div_le_div_of_nonneg_right (by exact_mod_cast hr : (t:ℚ) ≤ r) (by norm_num))
    have h1 := mul_le_mul_of_nonneg_right hu (mul_pos hx0 hD).le
    have h2 := mul_le_mul_of_nonneg_right hh.2 hx0.le
    have hxl := (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hl).trans hx
    have h3 : (2:ℚ)^((through u).card-1) ≤ 2^((through u).card-1) / (2:ℚ)^l * x := by
      exact le_trans (by rw [div_mul_cancel₀ _ (by positivity : (2:ℚ)^l ≠ 0)])
        (mul_le_mul_of_nonneg_left hxl (div_nonneg (by positivity : 0 ≤ (2:ℚ)^((through u).card-1)) (by positivity)))
    unfold discrepancy
    linarith only [h1,h2,h3,short_upper ha hh.1]
  by_cases h3 : t ≤ 3
  · exact step (by decide +kernel : test_upper 1 3 0) ht h3
  by_cases h7 : t ≤ 7
  · exact step (by decide +kernel : test_upper 4 7 2) (by omega) h7
  by_cases h11 : t ≤ 11
  · exact step (by decide +kernel : test_upper 8 11 3) (by omega) h11
  by_cases h20 : t ≤ 20
  · exact step (by decide +kernel : test_upper 12 20 16) (by omega) h20
  by_cases h28 : t ≤ 28
  · exact step (by decide +kernel : test_upper 21 28 32) (by omega) h28
  by_cases h34 : t ≤ 34
  · exact step (by decide +kernel : test_upper 29 34 64) (by omega) h34
  exact step (by decide +kernel : test_upper 35 37 79) (by omega) ht'

private theorem drop_cost {S T : Finset ℕ} (hS : primes S) (hT : primes T)
    (a b : ℕ) : (sift S a b).card ≤ (sift (S ∪ T) a b).card +
      ∑ p ∈ T, (sift S (a/p) (b/p)).card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hpp := hT p (mem_insert_self _ _)
    have hT' : primes T := fun q hq => hT q (mem_insert_of_mem hq)
    have hu : primes (S ∪ T) := fun q h => (mem_union.mp h).elim (hS q) (hT' q)
    rw [union_insert, sum_insert hp]
    by_cases h : p ∈ S ∪ T
    · rw [insert_eq_of_mem h]
      have h' := ih hT'
      omega
    have h1 := sift_insert hu hpp h a b
    have h2 := sift_mono (subset_union_left (s₁ := S) (s₂ := T)) (a/p) (b/p)
    have h3 := ih hT'
    omega

private theorem small_lower {t a b : ℕ} {x : ℚ} (ht : 0 < t) (ht' : t ≤ 37)
    (ha : aligned a b x) (hx : 2^t ≤ x) :
    -discrepancy (through 128) a b x ≤ lower (t/8)*(x*density (through 128)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hD : 0 < density (through 128) := lt_of_lt_of_le (by norm_num) density_lo
  by_cases hlo : lower (t/8) < 1
  case neg =>
    refine le_trans ?_ (le_mul_of_one_le_left (mul_pos hx0 hD).le (not_lt.mp hlo))
    unfold discrepancy
    linarith only [Nat.cast_nonneg (α := ℚ) (sift (through 128) a b).card]
  have h24 : 24 ≤ t := by
    have h := live (div_pos (by exact_mod_cast ht : (0:ℚ) < t) (by norm_num : (0:ℚ) < 8)) hlo
    by_contra! h1
    have h2 : (t:ℚ) ≤ 23 := by exact_mod_cast (show t ≤ 23 by omega)
    linarith
  let T := through 128 \ through 64
  have htP : primes T := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have hs : ∀ p ∈ T, 2^6 < p ∧ p ≤ 2^(6+1) := by
    intro p hp
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    obtain ⟨hh,hp⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hh
    exact ⟨lt_of_not_ge (fun h => hq (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,h⟩,hp⟩)),hi⟩
  have hm := Sharp.shell_mass (by decide : 5 ≤ 6) htP hs
  have hv : Sharp.limit 6 = 156/1000 := by decide +kernel
  rw [hv] at hm
  have hcap : ∀ p ∈ T, ((sift (through 64) (a/p) (b/p)).card:ℚ)
      ≤ (17/100*x)*(1/(p:ℚ)) := by
    intro p hp
    have hp0 := (htP p hp).pos
    have h17 : (2:ℚ)^17 ≤ x/p := by
      rw [le_div_iff₀ (by exact_mod_cast hp0 : 0 < (p:ℚ))]
      have h1 : (p:ℚ) ≤ 128 := by exact_mod_cast (show p ≤ 128 from (hs p hp).2)
      have h2 := (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h24).trans hx
      linarith
    have h1 := short_upper (aligned_div ha hp0) (by decide : 32 ≤ 64)
    rw [show (through 32).card = 11 by decide +kernel] at h1
    have h2 : density (through 32) ≤ 153/1000 := by decide +kernel
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ x/(p:ℚ))
    rw [show (17/100*x)*(1/(p:ℚ)) = 17/100*(x/p) by ring]
    linarith only [h1,h3,h17]
  have hcost := sum_le_sum hcap
  rw [← Nat.cast_sum, ← mul_sum] at hcost
  have h2 := hcost.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have h3 := drop_cost (S := through 64) (fun _ h => (mem_filter.mp h).2) htP a b
  have he : through 64 ∪ T = through 128 := union_sdiff_of_subset (through_mono (by decide))
  rw [he] at h3
  have h4 := Nat.cast_le (α := ℚ) |>.mpr h3
  rw [Nat.cast_add] at h4
  have h5 := error_crude (S := through 64) (fun _ h => (mem_filter.mp h).2) ha
  rw [error, abs_le, show (through 64).card = 18 by decide +kernel] at h5
  have hd : 131/1000 ≤ density (through 64) := by decide +kernel
  have h6 := mul_le_mul_of_nonneg_left hd hx0.le
  have h7 := mul_le_mul_of_nonneg_left euler_small.1.2 hx0.le
  norm_num only [Nat.cast_ofNat] at h7
  unfold discrepancy
  by_cases h : t ≤ 27
  · have hl := lower_anti (div_pos (by exact_mod_cast ht : (0:ℚ) < t) (by norm_num : (0:ℚ) < 8))
      (div_le_div_of_nonneg_right (by exact_mod_cast h : (t:ℚ) ≤ 27) (by norm_num))
    have hl0 : 1/2 ≤ lower (27/8) := by decide +kernel
    have h8 := mul_le_mul_of_nonneg_right (hl0.trans hl) (mul_pos hx0 hD).le
    have h9 := (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h24).trans hx
    linarith only [h2,h4,h5.1,h6,h7,h8,h9]
  · have hl := lower_anti (div_pos (by exact_mod_cast ht : (0:ℚ) < t) (by norm_num : (0:ℚ) < 8))
      (div_le_div_of_nonneg_right (by exact_mod_cast ht' : (t:ℚ) ≤ 37) (by norm_num))
    have hl0 : 1/10 ≤ lower (37/8) := by decide +kernel
    have h8 := mul_le_mul_of_nonneg_right (hl0.trans hl) (mul_pos hx0 hD).le
    have h9 := (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
      (show 28 ≤ t by omega)).trans hx
    linarith only [h2,h4,h5.1,h6,h7,h8,h9]

private theorem late {t : ℕ} (ht : 38 ≤ t) :
    (2:ℚ)^31*(t/8)^5 ≤ 222*(2^t*(113/1000)) := by
  induction t,ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have ht' : (38:ℚ) ≤ t := by exact_mod_cast ht
    have h : (((t+1:ℕ):ℚ)/8)^5 ≤ 2*((t:ℚ)/8)^5 := by
      calc
        _ ≤ (39/38*((t:ℚ)/8))^5 := by
          push_cast
          exact pow_le_pow_left₀ (by linarith) (by linarith) _
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by linarith) _)
    rw [pow_succ (2:ℚ) t]
    linarith only [ih,h]

private theorem at_eight : accurate 8 (through 128) := by
  intro t a b x ht ha hx
  by_cases hu : t ≤ 37
  · exact ⟨small_upper ht hu ha hx,small_lower ht hu ha hx⟩
  have ht' : (38:ℚ) ≤ t := by exact_mod_cast (show 38 ≤ t by omega)
  have ht0 : 0 < (t:ℚ)/8 := by linarith
  have hD := density_pos (S := through 128) (fun _ h => (mem_filter.mp h).2)
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 := error_crude (S := through 128) (fun _ h => (mem_filter.mp h).2) ha
  rw [show (through 128).card = 31 by decide +kernel] at h1
  have h2 : (2:ℚ)^31 ≤ 222/(t/8)^5 * (x*density (through 128)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht0 _)]
    refine (late (by omega : 38 ≤ t)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul hx density_lo (by norm_num) hx0.le) (by norm_num)
  have hsmall : 222/((t:ℚ)/8)^5 ≤ 1 := by
    rw [div_le_iff₀ (pow_pos ht0 _)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 4)
      (by linarith : 4 ≤ (t:ℚ)/8) 5]
  rw [upper, ite_eq_right (by linarith : ¬ (t:ℚ)/8 ≤ 4),lower,min_eq_right hsmall]
  change |discrepancy (through 128) a b x| ≤ _ at h1
  constructor
  · exact (le_abs_self _).trans ((h1.trans h2).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num)
        (pow_pos ht0 _).le) (mul_pos hx0 hD).le))
  · exact (neg_le_abs _).trans (h1.trans h2)

theorem seed {M : ℚ} (hm : 8 ≤ M) : accurate M (through 128) := by
  intro t a b x ht ha hx
  have hm0 : 0 < M := by linarith
  have hs : 0 < (t:ℚ)/M := div_pos (by exact_mod_cast ht) hm0
  have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℚ) t) (by norm_num) hm
  have hD := density_pos (S := through 128) (fun _ h => (mem_filter.mp h).2)
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  obtain ⟨h0,h1⟩ := at_eight t a b x ht ha hx
  exact ⟨h0.trans (mul_le_mul_of_nonneg_right (upper_anti hs h) (mul_pos hx0 hD).le),
    h1.trans (mul_le_mul_of_nonneg_right (lower_anti hs h) (mul_pos hx0 hD).le)⟩

end Legendre.Profile
