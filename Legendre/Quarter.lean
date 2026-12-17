import Legendre.PowerSplit

/-!
# Dense power-separated two-almost-primes

Price the same Richert weight at a lower initial roughness cutoff.
The quarter-power schedule leaves enough mass for a stronger density
bound and allows a wider central band to be removed at the same time.
-/

open Finset
namespace Legendre.Two
open Rough WeightedLabels

/-- Labels above the quarter-power roughness floor, with central
divisors removed at the segment's radius. -/
def quarterGood (n a x : ℕ) := Strip.retain n x (shortGood n a x 1 4)

def quarterAvoiding (n a x : ℕ) (R : Finset ℕ) :=
  (quarterGood n a x).filter (fun m => ∀ p ∈ R, ¬p ∣ m)

private theorem quarter_yield {x k t G A B E : ℕ} (hk : 0 < k) (hu : t ≤ 10001*k)
    {M V : ℚ} (hm : 0 ≤ M) (hv : 0 ≤ V)
    (h₁ : (99465/100000:ℚ)*M ≤ A)
    (h₂ : (B:ℚ) ≤ (9998:ℚ)*k*(83554/100000)*M)
    (h₃ : (E:ℚ) ≤ (3582/1000)*M*V + k*M/500)
    (hcov : 9992*k*A ≤ B+E+9992*k*G)
    (hden : (10000:ℚ)*x ≤ 3158*t*M) :
    (x:ℚ)*(t-23*V) ≤ 2*(t:ℚ)^2*G := by
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have hcov' : (9992:ℚ)*k*A ≤ B+E+9992*k*G := by exact_mod_cast hcov
  have hpay : (1584:ℚ)*k*M ≤ 9992*k*G + (3582/1000)*M*V := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hk'.le,h₂,h₃,hcov',mul_nonneg hk'.le hm]
  have hu' : (t:ℚ) ≤ 10001*k := by exact_mod_cast hu
  have hb : (1584:ℚ)*M*(t-23*V) ≤ 9992*t*G := by
    apply le_of_mul_le_mul_left _ hk'
    linarith only [mul_le_mul_of_nonneg_left hpay (Nat.cast_nonneg (α:=ℚ) t),
      mul_le_mul_of_nonneg_right hu' (mul_nonneg hm hv),
      mul_nonneg hk'.le (mul_nonneg hm hv)]
  by_cases hpos : 0 ≤ (t:ℚ)-23*V
  · linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℚ) t),
      mul_le_mul_of_nonneg_right hden hpos, mul_nonneg (Nat.cast_nonneg (α:=ℚ) x) hpos]
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hpos)).trans
      (by positivity)

/-- For any translate at least half the window length and any family R
of primes below the central band, charge 23 times its binary log mass. -/
theorem avoiding_quarter_P2 (n a x : ℕ) (hn : effective ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x)
    (R : Finset ℕ) (hr : ∀ p ∈ R, p.Prime ∧ Strip.radius n (2*n)*p ≤ n) :
    let t := (Nat.log 2 n : ℚ)
    (x:ℚ)*(t-23*logMass R) ≤ 2*t^2*(quarterAvoiding n a x R).card := by
  intro t
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h,effective] at hn)
  let k := Nat.log 2 n / 10000
  have hk : 1000000 ≤ k := by unfold k; unfold effective at hn; omega
  have ht₁ : 10000*k ≤ Nat.log 2 n := by unfold k; omega
  have ht₂ : Nat.log 2 n+1 ≤ 10001*k := by unfold k; omega
  have hl : 2^(10000*k) ≤ n := Nat.pow_le_of_le_log hn0.ne' ht₁
  have hu : n < 2^(10001*k) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le (Nat.pow_le_pow_right (by decide) ht₂)
  have seg : LinearSieve.Segment k n a x 0 := ⟨hn0,ha,hb,by simpa using hx,by omega,by omega⟩
  let S := through (2^(2501*k))
  let A := LinearSieve.clipped a x (2^(2501*k))
  let T := Strip.retain n x A
  let M := (x:ℚ)*density S
  obtain ⟨h₁,h₂⟩ := weighted_quarter k n a x 0 hk seg
  have hmass : (99465/100000:ℚ)*M ≤ T.card := by
    have hg : 630*((A.card:ℚ)-T.card) ≤ M := by
      simpa only [Nat.cast_ofNat] using Strip.clean_loss (l:=2501) (b:=630) (by decide)
        (by decide) k n a x hk hl hu ha hb hx
    change (99625/100000:ℚ)*M ≤ A.card at h₁
    linarith only [hg,h₁,show 0 ≤ M from mul_nonneg (by positivity)
      (density_pos (fun _ hp => (mem_filter.mp hp).2)).le]
  have hfee : ((∑ m ∈ T, loss (2501*k) (9998*k) m : ℕ):ℚ) ≤
      (9998:ℚ)*k*(83554/100000)*M := by
    refine le_trans ?_ h₂
    exact Nat.cast_le.mpr (sum_le_sum_of_subset_of_nonneg
      (show T ⊆ A from filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have h₃ : ((∑ p ∈ R, Nat.log 2 p * (T.filter (p ∣ ·)).card : ℕ) : ℚ) ≤
      (3582/1000)*M*logMass R + k*M/500 := by
    refine le_trans ?_ (incidence_cost k n a x 2501 hk (by decide) (by decide) seg
      (Nat.log 2 n+1-k) 319 2498 (3582/1000) (by omega)
      (by decide) (by decide) (by decide +kernel) (Or.inl ⟨by omega,by omega⟩) R
      (radius_cap hn0 hr))
    exact Nat.cast_le.mpr (sum_le_sum fun p _ => Nat.mul_le_mul_left _
      (card_le_card (filter_subset_filter _ (show T ⊆ A from filter_subset _ _))))
  have hS : 0 ≤ density S := (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have hM : 0 ≤ M := mul_nonneg (by positivity) hS
  have hV : 0 ≤ logMass R := sum_nonneg (fun _ _ => by positivity)
  refine quarter_yield (x := x) (k := k) (t := Nat.log 2 n) (by omega) (by omega)
    hM hV hmass hfee h₃ ?_ ?_
  · have hc := cover (l:=2501) (d:=4) seg hu (P := ∅) (Q := ∅) (R := R)
      (G := quarterAvoiding n a x R) (by decide) (by simp) (by simp)
      (fun p h => (hr p h).1) (A := T) (by
        intro m h
        obtain ⟨h0,hsep⟩ := mem_filter.mp h
        obtain ⟨hh,hs⟩ := mem_filter.mp h0
        obtain ⟨hi,hav⟩ := mem_filter.mp hh
        exact ⟨hi,hs,hsep,hav⟩) (by
        intro m hI hs hsize hmin hsep hfree
        rw [empty_union,empty_union] at hfree
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
          ⟨hI,hs,hsize,by simpa only [pow_one] using hmin⟩,hsep⟩,hfree⟩)
    simpa only [sum_empty,add_zero] using hc
  · have he : 1 ≤ (101/80:ℚ)*(2501*(k:ℚ))*density S := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        Mertens.euler_lower (k:=2501*k) (by omega)
    have ht' : (10000:ℚ)*k ≤ Nat.log 2 n := by exact_mod_cast ht₁
    dsimp only [M]
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) x),
      mul_le_mul_of_nonneg_right ht' (mul_nonneg (Nat.cast_nonneg (α:=ℚ) x) hS),
      Nat.cast_nonneg (α:=ℚ) x]

/-- At least x/(2t) separated P₂s above the quarter-power floor
in every segment (a,a+x] of length at least n. -/
theorem quarter_segment_P2 (n a x : ℕ) (hn : effective ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    x ≤ 2 * Nat.log 2 n * (quarterGood n a x).card := by
  have ht : 0 < Nat.log 2 n := lt_of_lt_of_le (by decide) hn
  have he := avoiding_quarter_P2 n a x hn ha hb hx ∅ (by simp)
  have he' : quarterAvoiding n a x ∅ = quarterGood n a x := by simp [quarterAvoiding]
  simp only [logMass,sum_empty,mul_zero,sub_zero,he'] at he
  apply Nat.le_of_mul_le_mul_right _ ht
  have hh : x * Nat.log 2 n ≤ 2 * (Nat.log 2 n)^2 * (quarterGood n a x).card := by
    exact_mod_cast he
  linarith only [hh]

/-- Full-window labels also meeting a power separation d/e. -/
def quarterSplit (n d e : ℕ) :=
  (quarterGood n (n^2) (2*n)).filter (PowerSplit n d e)

/-- With density f/g and exponent d/e, it suffices to have
f/g + 23 max(d/e − 1/10000, 0) < 1. This gives f n/(g t)
quarter-rough squarefree labels that are prime or split as p q with
p < n^(1−d/e), q > n^(1+d/e). -/
theorem quarter_power_split {d e f g : ℕ}
    (hc : 23*g*(10000*d-e)+f*e*10000 < g*e*10000) (n : ℕ)
    (hn : max effective
      (506*g*e*10000 / (5*(g*e*10000-(23*g*(10000*d-e)+f*e*10000))) + 1) ≤ Nat.log 2 n) :
    f*n ≤ g*Nat.log 2 n*(quarterSplit n d e).card := by
  obtain ⟨heff,ht⟩ := max_le_iff.mp hn
  let t := Nat.log 2 n
  have ht' : 0 < t := lt_of_lt_of_le (by decide : 0 < effective) heff
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h,t] at ht')
  have he : 0 < e := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hc))
  have hd : d < e := by
    have hh : 23*(10000*d-e) < e*10000 := by
      refine Nat.lt_of_mul_lt_mul_left (a:=g) ?_
      linarith only [hc,Nat.zero_le (f*e)]
    omega
  let R := topMask n d e
  let A := quarterAvoiding n (n^2) (2*n) R
  let W := upperCost t d e
  have hsub : A ⊆ quarterSplit n d e := by
    intro m hm
    obtain ⟨hg,hf⟩ := mem_filter.mp hm
    obtain ⟨hs,hsep⟩ := mem_filter.mp hg
    obtain ⟨hi,_,hsize,_⟩ := mem_filter.mp hs
    have hI : m ∈ Ioo (n^2) ((n+1)^2) := by
      rw [mem_Ioo,show (n+1)^2 = n^2+2*n+1 by ring]
      exact ⟨(mem_Ioc.mp hi).1,Nat.lt_succ_of_le (mem_Ioc.mp hi).2⟩
    exact mem_filter.mpr ⟨hg,surviving_pair hn0 ht' hd hI hsize hsep hf⟩
  have hr (p : ℕ) (h : p ∈ R) : p.Prime ∧ Strip.radius n (2*n)*p ≤ n :=
    ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have hraw := avoiding_quarter_P2 n (n^2) (2*n) heff le_rfl le_rfl (by omega) R hr
  have hcount : 5*n*t ≤ 5*t^2*A.card + 23*n*W := by
    push_cast at hraw
    have hm : 5 * logMass R ≤ (W:ℚ) := upper_mass heff d e
    have hq : (5:ℚ)*n*t ≤ 5*(t:ℚ)^2*A.card + 23*n*W := by
      linarith only [hraw,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) n)]
    exact_mod_cast hq
  have hprice : 23*g*W + 5*f*t ≤ 5*g*t := by
    have hmargin := (Nat.div_lt_iff_lt_mul
      (Nat.mul_pos (by decide : 0 < 5) (Nat.sub_pos_of_lt hc))).mp
      (show _ < t from ht)
    rw [←mul_assoc,Nat.mul_sub] at hmargin
    have hfee := (Nat.le_sub_iff_add_le (Nat.mul_le_mul_left (t*5) hc.le)).mp hmargin.le
    have hp := upper_price t d e
    have hmax : (if d = 0 then 0 else 704) ≤ 704 := by split <;> decide
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 32*e*10000 by positivity)
    linarith only [hfee,Nat.mul_le_mul_left (23*g) hp,Nat.mul_le_mul_left (e*10000*g) hmax]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (card_le_card hsub))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 5*t by positivity)
  linarith only [Nat.mul_le_mul_left g hcount,Nat.mul_le_mul_left n hprice]

end Legendre.Two
