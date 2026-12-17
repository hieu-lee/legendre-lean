import Legendre.Parity.Slice
import Legendre.Mertens

/-!
Cost of large prime labels on the root scale, charged against the same
Euler-product measure that supplies the initial rough labels. In particular
the cost applies to a whole family of semiprime factorizations at once.
-/
open Finset
namespace Legendre.PrimeTransfer
open Rough LinearSieve

variable {n a x L U i r w z t : ℕ}

def tagged (a x z : ℕ) (P : Finset ℕ) :=
  (sift (through (2^z)) a (a+x)).filter fun m => ∃ q ∈ P, q ∣ m

private theorem outer_count (a x : ℕ) (hw : w ≤ z)
    {P : Finset ℕ} (hP : ∀ q ∈ P, 0 < q) :
    (∑ q ∈ P, (((sift (through (2^z)) a (a+x)).filter (q ∣ ·)).card:ℚ)) ≤
      B a x P (fun _ => 1) 1 (through (2^w)) := by
  simp only [B,one_mul,mul_one]
  refine sum_le_sum fun q hq => Nat.cast_le.mpr (le_trans ?_
    (quotient_card (a:=a) (x:=x) (z:=2^w) (hP q hq)))
  apply card_le_card
  intro m hm
  obtain ⟨hm,hd⟩ := mem_filter.mp hm
  obtain ⟨hi,hf⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,hd⟩
  intro p hp
  obtain ⟨hp,hpr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
  exact hf _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans
    (Nat.pow_le_pow_right (by decide) hw)⟩,hpr⟩)

private theorem tagged_count (a x z : ℕ) (P : Finset ℕ) :
    ((tagged a x z P).card:ℚ) ≤
      ∑ q ∈ P, (((sift (through (2^z)) a (a+x)).filter (q ∣ ·)).card:ℚ) := by
  let A := sift (through (2^z)) a (a+x)
  have hc : tagged a x z P ⊆ P.biUnion (fun q => A.filter (q ∣ ·)) := by
    intro m hm
    obtain ⟨hm,q,hq,hd⟩ := mem_filter.mp hm
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hm,hd⟩⟩
  exact_mod_cast (card_le_card hc).trans card_biUnion_le

/-- All rough labels with a specified prime divisor are bounded using a
sieve on its cofactor and the joint ℓ¹ discrepancy. -/
theorem incidence_price (ht : 5000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x*2^(Nat.log 2 n/1000/10))
    (h : Plan (Nat.log 2 n/1000) (Nat.log 2 n) i r)
    (hl : L ≤ U) (hu : U ≤ 2^i) (hw : 40 ≤ w) (hz : w ≤ z)
    {s : ℕ} (hs : 2 ≤ s) (hcost : sieveCost w s ≤ r) :
    (∑ q ∈ labels L U, (((sift (through (2^z)) a (a+x)).filter (q ∣ ·)).card:ℚ)) ≤
      (1+fine_fee false s)*(X x (labels L U) (fun _ => 1)*density (through (2^w))) +
        6*x/((Nat.log 2 n:ℚ)+1)^12 := by
  have he := slice_joint ht ha hb hx h hl hu
  have hd : 2^(sieveCost w s) ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) hcost
  have hg := (aggregate_profile _ _ a x _ hw hs hd (labels L U) (fun _ => 1)
    (by intros; norm_num) (through (2^w)) (fun p hp =>
      ⟨(mem_filter.mp hp).2,(mem_Ioc.mp (mem_filter.mp hp).1).2⟩)).2
  exact (outer_count a x hz (fun _ hp => (mem_filter.mp hp).2.pos)).trans
    (hg.trans (add_le_add_right he _))

theorem density_ratio (hw : 40 ≤ w) (hz : w ≤ z) {C : ℚ}
    (hc : (z:ℚ)-1 ≤ C*(w-12/5)) :
    density (through (2^w)) ≤ C*density (through (2^z)) := by
  have hp := density_pos (S := through (2^z)) (fun _ h => (mem_filter.mp h).2)
  have hw' : (40:ℚ) ≤ w := by exact_mod_cast hw
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < w-12/5 by linarith)
  refine ((Level.ratio hz).trans (mul_le_mul_of_nonneg_right hc hp.le)).trans_eq ?_
  ring

theorem internal_cost (x : ℕ) (ht : 5000000 ≤ t)
    (hz : 1000000 ≤ z) (hu : z ≤ t) :
    6*(x:ℚ)/((t:ℚ)+1)^12 ≤ (1/1000000)*((x:ℚ)*density (through (2^z))) := by
  have h0 := density_pos (S:=through (2^z)) (fun _ h => (mem_filter.mp h).2)
  have hm := Mertens.euler_lower hz
  have ht' : (5000000:ℚ) ≤ t := by exact_mod_cast ht
  have hu' : (z:ℚ) ≤ t := by exact_mod_cast hu
  have he : (101/80:ℚ)*z*6000000 ≤ ((t:ℚ)+1)^12 := by
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ (t:ℚ)+1) (by decide : 3 ≤ 12))
    have h2 : (5000000:ℚ)^2 ≤ ((t:ℚ)+1)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    nlinarith only [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (t:ℚ)+1),hu',ht']
  rw [div_le_iff₀ (by positivity)]
  have he' := mul_le_mul_of_nonneg_right he h0.le
  have hs : (6000000:ℚ) ≤ ((t:ℚ)+1)^12*density (through (2^z)) := by
    linarith only [hm,he']
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℚ) x)]

def central (n : ℕ) := labels n (2^(Nat.log 2 n/4000+1)*n)

private theorem central_mass (ht : 11000000000000 ≤ Nat.log 2 n) (x : ℕ) :
    X x (central n) (fun _ => 1) ≤ (x:ℚ)/3999 := by
  let t := Nat.log 2 n
  let j := t/4000+1
  have hn : n ≠ 0 := by intro h; simp [h] at ht
  change 11000000000000 ≤ t at ht
  have hh : ∀ p ∈ central n, p.Prime ∧ 2^t < p ∧ p ≤ 2^(j+(t+1)) := by
    intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
    refine ⟨hq,(Nat.pow_log_le_self _ hn).trans_lt hl,hu.trans ?_⟩
    rw [pow_add (2:ℕ) j (t+1)]
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have h := FactorShell.reciprocal (by omega : 0 < t) (by omega) hh
  have hh' : (∑ p ∈ central n, 1/(p:ℚ)) ≤ 1/3999 := by
    refine h.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_)
    exact_mod_cast (show (j+(t+1)-t+2)*3999 ≤ 1*t by unfold j; omega)
  simpa only [X,mul_div_assoc',mul_one] using mul_le_mul_of_nonneg_left hh'
    (Nat.cast_nonneg (α:=ℚ) x)

/-- A full central band costs less than .00299 of the common rough
measure; this remains true on translated slices shorter than n. -/
theorem central_debit (ht : 11000000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x*2^(Nat.log 2 n/1000/10))
    (hl : Nat.log 2 n ≤ 2*z) (hu : 1000*z ≤ 531*Nat.log 2 n) :
    ((tagged a x z (central n)).card:ℚ) ≤
      (299/100000)*((x:ℚ)*density (through (2^z))) := by
  let t := Nat.log 2 n
  let j := t/4000+1
  let w := 799*(t/10000)
  have hw : 40 ≤ w := by unfold w t; omega
  have hz : w ≤ z := by unfold w t; omega
  have hc : Plan (t/1000) t (j+(t+1)) (160*(t/1000)) := by
    unfold j t
    constructor <;> omega
  have hL : n ≤ 2^j*n := Nat.le_mul_of_pos_left _ (by positivity)
  have hU : 2^j*n ≤ 2^(j+(t+1)) := by
    rw [pow_add (2:ℕ) j (t+1)]
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hcost : sieveCost w 640 ≤ 160*(t/1000) :=
    (sieveCost_le (k := t/10000) (by unfold t; omega) (by unfold w; omega) (by norm_num)).trans
      (by unfold w t; omega)
  have hs := incidence_price (by omega : 5000000 ≤ Nat.log 2 n) ha hb hx hc hL hU hw hz
    (by decide : 2 ≤ 640) hcost
  have hd : density (through (2^w)) ≤ (20/3)*density (through (2^z)) := by
    apply density_ratio hw hz
    have hh : 3*z+48 ≤ 20*w := by unfold w t; omega
    have hh' : (3:ℚ)*z+48 ≤ 20*w := by exact_mod_cast hh
    linarith only [hh']
  have hf : 1+fine_fee false 640 ≤ 179/100 := by decide +kernel
  have h₀ := density_pos (S := through (2^z)) (fun _ h => (mem_filter.mp h).2)
  have h₁ := density_pos (S := through (2^w)) (fun _ h => (mem_filter.mp h).2)
  have h₂ : (0:ℚ) ≤ X x (central n) (fun _ => 1) := by
    unfold X
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by positivity)
  have hmain := mul_le_mul hf
    (mul_le_mul (central_mass ht x) hd h₁.le (by positivity)) (mul_nonneg h₂ h₁.le)
      (by norm_num)
  have e := internal_cost x (by omega : 5000000 ≤ Nat.log 2 n)
    (by omega : 1000000 ≤ z) (by omega)
  refine (tagged_count a x z (central n)).trans (hs.trans ((add_le_add hmain e).trans ?_))
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℚ) x) h₀.le]

end Legendre.PrimeTransfer
