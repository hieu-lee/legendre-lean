import Legendre.Balanced
import Legendre.Coprime

/-!
# A simultaneous tradeoff for both prime factors

Reserve two disjoint ranges of dyadic bins. The lower range raises the
least factor from the cube-root threshold to n^(a/b); the upper range
separates the factors across n by powers n^(d/e). We pay for the lower
range at the smaller incidence rate. Both ranges may be empty.
-/

open Finset
namespace Legendre.Two
open Legendre.WeightedLabels

/-- Prime or split as p q with p < n^(1−d/e), q > n^(1+d/e). -/
def PowerSplit (n d e m : ℕ) : Prop :=
  m.Prime ∨ ∃ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors,
    p*q=m ∧ p^e < n^(e-d) ∧ n^(e+d) < q^e

instance (n d e m : ℕ) : Decidable (PowerSplit n d e m) := by
  unfold PowerSplit
  infer_instance

/-- Prime and semiprime witnesses meeting both cutoffs. -/
def splitValues (n a b d e : ℕ) := (highFloor n a b).filter (PowerSplit n d e)

private def low (t a b : ℕ) := a*(t+1)/b+1
private def top (t d e : ℕ) := t - t*d/e - 1
private def cap (t : ℕ) := t - t/10000 + 1

private def lowerCost (t a b : ℕ) :=
  if b = 3*a then 0 else 5*(low t a b - t/3) + 7

def upperCost (t d e : ℕ) :=
  if d = 0 then 0 else 5*(cap t - top t d e) + 7

private theorem lower_price {t a b : ℕ} (h : b ≤ 3*a) (hs : 9*a ≤ 4*b) (hb : 0 < b) :
    30*b*lowerCost t a b + 50*b*t ≤ 150*a*t + b*(if b = 3*a then 0 else 540) := by
  by_cases he : b = 3*a
  · simp only [lowerCost,ite_eq_left he]
    rw [he]
    linarith
  simp only [lowerCost,ite_eq_right he]
  have hu : b*low t a b ≤ a*(t+1)+b := by
    unfold low
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hlu : t/3 ≤ low t a b := by
    apply Nat.le_of_mul_le_mul_left _ hb
    have hu' : a*(t+1) ≤ b*low t a b := (Nat.lt_mul_div_succ _ hb).le
    linarith only [hu',Nat.mul_le_mul_right t h,Nat.zero_le a,
      Nat.mul_le_mul_left b (show 3*(t/3) ≤ t by omega)]
  have heq := congrArg (b * ·) (Nat.sub_add_cancel hlu)
  linarith only [heq,hu,hs,Nat.zero_le b,Nat.mul_le_mul_left b
    (show t ≤ 3*(t/3)+2 by omega)]

theorem upper_price (t d e : ℕ) :
    32*e*10000*upperCost t d e ≤
      160*(10000*d-e)*t + e*10000*(if d = 0 then 0 else 704) := by
  by_cases hd : d = 0
  · simp [hd,upperCost]
  simp only [upperCost,ite_eq_right hd]
  by_cases h : top t d e ≤ cap t
  · have hh : cap t-top t d e + t/10000 ≤ t*d/e+2 := by unfold top cap at *;omega
    linarith only [Nat.mul_le_mul_left (e*10000) hh,
      Nat.mul_le_mul_left 10000 (Nat.mul_div_le (t*d) e),
      Nat.mul_le_mul_left e (Nat.lt_div_mul_add (a:=t) (by decide : 0 < 10000)),
      Nat.mul_le_mul_right t (by omega : 10000*d ≤ e+(10000*d-e))]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    linarith only [Nat.zero_le e,Nat.zero_le ((10000*d-e)*t)]

private theorem lower_bound {t d e : ℕ} (ht : 0 < t) (hd : d < e) :
    top t d e * e < t*(e-d) := by
  have he : 0 < e := by omega
  have hd' := (Nat.div_lt_iff_lt_mul he).mpr (Nat.mul_lt_mul_of_pos_left hd ht)
  have heq : top t d e + t*d/e + 1 = t := by unfold top; omega
  have hs : (top t d e + t*d/e + 1)*e = t*e := congrArg (· * e) heq
  rw [add_mul,add_mul,one_mul] at hs
  have hi := Nat.lt_div_mul_add (a:=t*d) he
  rw [Nat.mul_sub]
  omega

private def Q (n a b : ℕ) :=
  ((shell (Nat.log 2 n/3) (low (Nat.log 2 n) a b)).filter fun p => n < p^3 ∧ p^b ≤ n^a)

def topMask (n d e : ℕ) :=
  ((shell (top (Nat.log 2 n) d e) (cap (Nat.log 2 n))).filter fun p =>
    Strip.radius n (2*n)*p ≤ n)

private theorem partial_mass {l u : ℕ} {S : Finset ℕ} (hs : S ⊆ shell l u) :
    5 * logMass S ≤ ((5*(u-l)+7:ℕ):ℚ) := by
  refine le_trans ?_ (shell_mass l u)
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    by positivity) (by decide)

private theorem lower_mass (n a b : ℕ) (ha : 0 < a) :
    5 * logMass (Q n a b) ≤ (lowerCost (Nat.log 2 n) a b:ℚ) := by
  unfold lowerCost
  split
  next h =>
    have hem : Q n a b = ∅ := by
      ext p
      simp only [Q,mem_filter,notMem_empty,iff_false]
      rintro ⟨_,h₁,h₂⟩
      rw [h,pow_mul] at h₂
      exact (Nat.pow_lt_pow_left h₁ ha.ne').not_ge h₂
    simp [hem,logMass]
  next => exact partial_mass (filter_subset _ _)

theorem upper_mass {n : ℕ} (ht : effective ≤ Nat.log 2 n) (d e : ℕ) :
    5 * logMass (topMask n d e) ≤ (upperCost (Nat.log 2 n) d e:ℚ) := by
  unfold upperCost
  split
  next h =>
    have hem : topMask n d e = ∅ := by
      have hh : cap (Nat.log 2 n) ≤ top (Nat.log 2 n) d e := by
        unfold cap top
        rw [h,mul_zero,Nat.zero_div]
        unfold effective at ht
        omega
      unfold topMask shell
      rw [Ioc_eq_empty_of_le (Nat.pow_le_pow_right (by decide) hh)]
      simp
    simp [hem,logMass]
  next => exact partial_mass (filter_subset _ _)

private theorem surviving_floor {n m a b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (hm : m ∈ good n) (hf : ∀ p ∈ Q n a b, ¬p ∣ m) : m ∈ highFloor n a b := by
  obtain ⟨hi,_,_,hrough,_⟩ := mem_filter.mp hm
  have hm' : 1 < m := (Nat.one_le_pow _ _ hn).trans_lt (mem_Ioo.mp hi).1
  let t := Nat.log 2 n
  have hl : 2^(t/3) < m.minFac := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    refine lt_of_le_of_lt (le_trans ?_ (Nat.pow_log_le_self 2 hn.ne')) hrough
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold t;omega)
  refine mem_filter.mpr ⟨hm,?_⟩
  by_contra! h
  have hu : m.minFac ≤ 2^(low t a b) := by
    apply (Nat.pow_le_pow_iff_left hb.ne').mp
    refine h.trans ((Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
      a).trans ?_)
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      change (t+1)*a ≤ low t a b*b
      rw [mul_comm _ a,mul_comm _ b]
      exact (Nat.lt_mul_div_succ _ hb).le)
  exact hf _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,
    Nat.minFac_prime hm'.ne'⟩,hrough,h⟩) (Nat.minFac_dvd m)

theorem surviving_pair {n m d e : ℕ} (hn : 0 < n) (ht : 0 < Nat.log 2 n)
    (hd : d < e) (hi : m ∈ Ioo (n^2) ((n+1)^2))
    (hsize : m.primeFactorsList.length ≤ 2) (hsep : Strip.separated n (2*n) m)
    (hf : ∀ p ∈ topMask n d e, ¬p ∣ m) :
    PowerSplit n d e m := by
  rcases factor_pair hn hi hsize hsep with h | ⟨q,hq,he,hsmall,_⟩
  · exact Or.inl h
  have hl := (mem_Ioo.mp hi).1
  have hm' : 1 < m := (Nat.one_le_pow _ _ hn).trans_lt hl
  have hm0 : m ≠ 0 := by omega
  have hp := Nat.minFac_prime hm'.ne'
  let t := Nat.log 2 n
  have hcut : m.minFac ≤ 2^cap t := by
    rw [Strip.full_radius hn] at hsmall
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(t/10000) by positivity)
    rw [←pow_add,show t/10000+cap t=t+1 by unfold cap;omega]
    exact hsmall.trans (Nat.lt_pow_succ_log_self (by decide) _).le
  have hbin : m.minFac ≤ 2^(top t d e) := by
    by_contra! h
    exact hf _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hcut⟩,hp⟩,hsmall⟩) (Nat.minFac_dvd m)
  have hc : m.minFac^e < n^(e-d) := by
    refine (Nat.pow_le_pow_left hbin e).trans_lt (lt_of_lt_of_le ?_
      (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn.ne') (e-d)))
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_lt_pow_of_lt (by decide) (lower_bound ht hd)
  refine Or.inr ⟨_,Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd m,hm0⟩,q,
    Nat.mem_primeFactors.mpr ⟨hq,he ▸ dvd_mul_left q m.minFac,hm0⟩,he,hc,?_⟩
  by_contra! hsmall'
  have htop : m^e ≤ (n^2)^e := by
    calc
      _ = m.minFac^e*q^e := by rw [←mul_pow,he]
      _ ≤ n^(e-d)*n^(e+d) := Nat.mul_le_mul hc.le hsmall'
      _ = _ := by rw [←pow_add,←pow_mul]; congr 1; omega
  exact (Nat.pow_lt_pow_left hl (by omega : e ≠ 0)).not_ge htop

private theorem masks {n a b d e : ℕ} (ht : effective ≤ Nat.log 2 n)
    (ha : 0 < a) (hb : 0 < b) (hs : 75*a ≤ 31*b) (hd : d < e) :
    let t := Nat.log 2 n
    4*n*t ≤ 7*t^2*(splitValues n a b d e).card +
      n*(10*lowerCost t a b + 32*upperCost t d e) := by
  intro t
  have ht' : 0 < t := lt_of_lt_of_le (by decide : 0 < effective) ht
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h,t] at ht')
  have hQ (p : ℕ) (h : p ∈ Q n a b) : p.Prime ∧ p^75 ≤ n^31 := by
    obtain ⟨hp,_,hh⟩ := mem_filter.mp h
    refine ⟨(mem_filter.mp hp).2,(Nat.pow_le_pow_iff_left hb.ne').mp ?_⟩
    rw [←pow_mul,←pow_mul,mul_comm 75 b,pow_mul]
    refine (Nat.pow_le_pow_left hh 75).trans ?_
    rw [←pow_mul,mul_comm a 75]
    exact Nat.pow_le_pow_right hn hs
  have hR (p : ℕ) (h : p ∈ topMask n d e) : p.Prime ∧ Strip.radius n (2*n)*p ≤ n :=
    ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have hsub : avoiding n (Q n a b ∪ topMask n d e) ⊆ splitValues n a b d e := by
    intro m hm
    obtain ⟨hg,hf⟩ := mem_filter.mp hm
    obtain ⟨hi,_,hsize,_,hsep⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨surviving_floor hn hb hg (fun p h => hf p (mem_union_left _ h)),
      surviving_pair hn ht' hd hi hsize hsep (fun p h => hf p (mem_union_right _ h))⟩
  have he := avoiding_squarefree_P2 n ht ∅ _ _ (by simp) hQ hR
  simp only [empty_union,show logMass ∅ = 0 by simp [logMass],mul_zero,sub_zero] at he
  refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card hsub)) _)
  have hc : (4:ℚ)*n*t ≤ 7*(t:ℚ)^2*(avoiding n (Q n a b ∪ topMask n d e)).card +
      n*(10*(lowerCost t a b:ℚ) + 32*upperCost t d e) := by
    linarith only [he,mul_le_mul_of_nonneg_left (lower_mass n a b ha) (Nat.cast_nonneg (α:=ℚ) n),
      mul_le_mul_of_nonneg_left (upper_mass ht d e) (Nat.cast_nonneg (α:=ℚ) n)]
  exact_mod_cast hc

/-- The arithmetic form of the cost at least-factor exponent a/b,
separation exponent d/e and density f/g. -/
def splitCost (a b d e f g : ℕ) :=
  (21*b*f+150*a*g)*e*10000 + 480*b*g*(10000*d-e)

/-- The extra threshold only pays for rounding at active endpoints. -/
def splitThreshold (a b d e f g : ℕ) :=
  max effective (((if b = 3*a then 0 else 540) + 3*(if d = 0 then 0 else 704)) *
    b*g*e*10000 / (62*b*g*e*10000 - splitCost a b d e f g) + 1)

/-- Let t = ⌊log₂ n⌋. If a/b ≥ 1/3 and
7 f/g + 50 (a/b − 1/3) + 160 max(d/e − 1/10000, 0) < 4,
then at least f n/(g t) labels between the squares are prime or split as
p q with n^(a/b) < p < n^(1−d/e), q > n^(1+d/e). In the same set,
more than f n^(a/b)/(11 g) labels can be chosen pairwise coprime. -/
theorem power_split {a b d e f g : ℕ} (h : b ≤ 3*a) (hf : 0 < f)
    (hc : splitCost a b d e f g < 62*b*g*e*10000) (n : ℕ)
    (hn : splitThreshold a b d e f g ≤ Nat.log 2 n) :
    f*n ≤ g*Nat.log 2 n*(splitValues n a b d e).card ∧
      ∃ B ⊆ splitValues n a b d e, (B : Set ℕ).Pairwise Nat.Coprime ∧
        f^b*n^a < (11*g*B.card)^b := by
  obtain ⟨heff,ht⟩ := max_le_iff.mp hn
  let t := Nat.log 2 n
  have ht' : 0 < t := lt_of_lt_of_le (by decide : 0 < effective) heff
  have hp := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hc)
  have he := Nat.pos_of_mul_pos_left hp
  have hb := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hp))
  have ha : 0 < a := by omega
  have hs : 150*a < 62*b := by
    refine Nat.lt_of_mul_lt_mul_left (a:=g*e*10000) ?_
    unfold splitCost at hc
    linarith only [hc,Nat.zero_le (b*f*e),Nat.zero_le (b*g*(10000*d-e))]
  have hd : d < e := by
    have hh : 480*(10000*d-e) < 62*e*10000 := by
      refine Nat.lt_of_mul_lt_mul_left (a:=b*g) ?_
      unfold splitCost at hc
      linarith only [hc,Nat.zero_le (b*f*e),Nat.zero_le (a*g*e)]
    omega
  have hs' : 9*a ≤ 4*b := by omega
  have hprice : 3*b*e*10000*g*(10*lowerCost t a b + 32*upperCost t d e) +
      21*b*e*10000*f*t ≤ 12*b*e*10000*g*t := by
    have hmargin := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hc)).mp
      (show _ < t from ht)
    rw [Nat.mul_sub] at hmargin
    have hfee := (Nat.le_sub_iff_add_le (Nat.mul_le_mul_left t hc.le)).mp hmargin.le
    unfold splitCost at hfee
    linarith only [hfee,Nat.mul_le_mul_right (g*e*10000) (lower_price (t:=t) h hs' hb),
      Nat.mul_le_mul_right (3*b*g) (upper_price t d e)]
  have hcount : f*n ≤ g*t*(splitValues n a b d e).card := by
    have hm := masks (a:=a) (d:=d) heff ha hb (by omega) hd
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 21*b*e*10000*t by positivity)
    linarith only [Nat.mul_le_mul_left (3*b*e*10000*g) hm,Nat.mul_le_mul_left n hprice]
  exact ⟨hcount,packet_of_count (K:=10000) heff (by decide) ha (by omega) hf (filter_subset _ _) hcount⟩

end Legendre.Two
