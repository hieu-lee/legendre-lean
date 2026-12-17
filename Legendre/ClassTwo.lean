import Legendre.ShortTwo
import Legendre.ClassData

/-!
# Squarefree two-almost-primes in every reduced residue class

Periodic completion makes the width debit depend only on the number
of progression positions. Removing the primes dividing q from the sieve
preserves the volume gain q/φ(q) in the final count.
-/

open Finset
namespace Legendre.Two
open LinearSieve

/-- Admissible labels in the given reduced residue. L is the physical
interval length, not the number of progression positions. -/
def classGood (n a L q u i j : ℕ) :=
  (shortGood n a L i j).filter (fun m => m ≡ u [MOD q])

/-- An arithmetic parameter test for all three schedules. -/
theorem class_profile (reg : Regime) {n a x q u k r c i j : ℕ}
    (hk : 1000000 ≤ k) (ha : n^2 ≤ a) (hb : a+x*q ≤ n^2+2*n)
    (hq : 0 < q) (hu : Nat.Coprime u q)
    (hx : n ≤ x*2^r)
    (hdeep : 20000*k+3*r ≤ 2*Nat.log 2 n) (ht : Nat.log 2 n ≤ 11000*k)
    (hcost : c*k+2*(Nat.log 2 n+1) ≤ 3*height reg*k)
    (hi : 0 < i) (hij : (Nat.log 2 n+1)*i ≤ cutoff reg*k*j) :
    (retained reg*c-(height reg:ℚ)*debit reg)*((x*q:ℕ):ℚ) ≤
      (101/80:ℚ)*cutoff reg*c*k*
        ((q.totient*(classGood n a (x*q) q u i j).card:ℕ):ℚ) := by
  obtain ⟨I,hsub,hres,data⟩ := progression_data hk ha hb hq hu hx hdeep ht
  have hn : 0 < n := by
    by_contra! h
    rw [show n=0 by omega,Nat.log_zero_right] at hdeep
    omega
  have hI : I ⊆ Ioc (n^2) (n^2+2*n) := fun _ h =>
    mem_Ioc.mpr ⟨ha.trans_lt (mem_Ioc.mp (hsub h)).1,(mem_Ioc.mp (hsub h)).2.trans hb⟩
  let G := classGood n a (x*q) q u i j
  have hgood (m : ℕ) (hm : m ∈ I) (hsq : Squarefree m) (hf : m.primeFactorsList.length ≤ 2)
      (hp : n^i < m.minFac^j) : m ∈ G :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hsub hm,hsq,hf,hp⟩,hres m hm⟩
  have h := sample_rate (l:=cutoff reg) (b:=height reg) (u:=retained reg) (v:=debit reg)
    hk hn data.vol hI hgood (by cases reg <;> decide) hcost hi hij (weighted_samples reg hk data)
  unfold classVolume at h
  have hpos : (0:ℚ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [← mul_div_assoc,div_le_iff₀ hpos] at h
  rw [Nat.cast_mul,Nat.cast_mul]
  change _ ≤ (101/80:ℚ)*cutoff reg*c*k*((q.totient:ℚ)*G.card)
  linarith only [h]

private structure Offer (reg : Regime) (i j w : ℕ) : Prop where
  height_ok : 9998 ≤ height reg
  pos : 0 < i
  rough : 10639*i ≤ cutoff reg*j
  charge : 0 < retained reg*8717-(height reg:ℚ)*debit reg
  price : (w:ℚ)*(101/80*cutoff reg*8717) ≤
    10638*111*(retained reg*8717-(height reg:ℚ)*debit reg)

private theorem regular_offer : Offer .regular 5 16 1 := by
  constructor <;> norm_num [retained,height,debit,cutoff]

private theorem quarter_offer : Offer .quarter 47 200 14 := by
  constructor <;> norm_num [retained,height,debit,cutoff]

private theorem priced_class {reg : Regime} {i j w n a x q u : ℕ} (e : Offer reg i j w)
    (ht : 11000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x*q ≤ n^2+2*n) (hq : 0 < q) (hu : Nat.Coprime u q)
    (hw : n^24 ≤ (8*x)^25) :
    w*(x*q) ≤ 111*Nat.log 2 n*q.totient*(classGood n a (x*q) q u i j).card := by
  let t := Nat.log 2 n
  let R := t/25+8
  let k := (2*t-3*R)/20000
  have hx : n ≤ x*2^R := by
    refine (width_debit (d:=24) (r:=t/25+5) hw (by unfold t; omega)).trans_eq ?_
    rw [show R = t/25+5+3 by unfold R; omega,pow_add]
    ring
  have hcost : 8717*k+2*(Nat.log 2 n+1) ≤ 3*height reg*k := by
    have := Nat.mul_le_mul_right k e.height_ok
    rw [mul_assoc]
    unfold k R t at *
    omega
  have hij : (Nat.log 2 n+1)*i ≤ cutoff reg*k*j := by
    calc
      _ ≤ (10639*k)*i := Nat.mul_le_mul_right _ (by unfold k R t; omega)
      _ = 10639*i*k := by ring
      _ ≤ cutoff reg*j*k := Nat.mul_le_mul_right _ e.rough
      _ = _ := by ring
  have h := class_profile reg (k:=k) (r:=R)
    (by unfold k R t; omega) ha hb hq hu hx (by unfold k R t; omega)
    (by unfold k R t; omega) hcost e.pos hij
  rw [Nat.mul_assoc _ q.totient]
  refine priced (L:=10638) (k:=k) (V:=(w:ℚ)*(101/80*cutoff reg*8717))
    (by unfold k R t; omega) e.charge ?_ ?_
  · simpa only [Nat.cast_ofNat] using e.price
  · rw [Nat.cast_mul w]
    push_cast at h ⊢
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg w)]

/-- Every reduced class qualifies at the same width in positions as an
ordinary interval. The factor 8 includes rounding room at the endpoints. -/
theorem class_squarefree_P2 {n a x q u : ℕ} (ht : 11000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x*q ≤ n^2+2*n) (hq : 0 < q) (hu : Nat.Coprime u q)
    (hw : n^24 ≤ (8*x)^25) :
    x*q ≤ 111*Nat.log 2 n*q.totient*(classGood n a (x*q) q u 5 16).card := by
  simpa only [one_mul] using priced_class regular_offer ht ha hb hq hu hw

/-- Giving up some roughness improves the guaranteed count by a factor
of fourteen on every allowed progression segment. -/
theorem dense_class_P2 {n a x q u : ℕ} (ht : 11000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x*q ≤ n^2+2*n) (hq : 0 < q) (hu : Nat.Coprime u q)
    (hw : n^24 ≤ (8*x)^25) :
    14*(x*q) ≤ 111*Nat.log 2 n*q.totient*(classGood n a (x*q) q u 47 200).card :=
  priced_class quarter_offer ht ha hb hq hu hw

private theorem priced_residue {reg : Regime} {i j w n q u : ℕ} (e : Offer reg i j w)
    (ht : 11000000000 ≤ Nat.log 2 n)
    (hq : 0 < q) (hu : Nat.Coprime u q) (hsmall : q^25 ≤ n) :
    w*n ≤ 56*Nat.log 2 n*q.totient*(classGood n (n^2) (2*n) q u i j).card := by
  let x := 2*n/q
  have hn : 56^2 ≤ n := (show 56^2 ≤ Nat.log 2 n by omega).trans (Nat.log_le_self _ _)
  have h56 : 56*q ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,pow_two n]
    exact Nat.mul_le_mul hn ((Nat.pow_le_pow_right hq (by decide : 2 ≤ 25)).trans hsmall)
  have hlo : 2*n < x*q+q := Nat.lt_div_mul_add (a:=2*n) hq
  have hhi : x*q ≤ 2*n := Nat.div_mul_le_self _ _
  have hw : n^24 ≤ (8*x)^25 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    rw [← pow_succ]
    have he := Nat.pow_le_pow_left (by omega : n ≤ x*q) 25
    rw [mul_pow] at he
    exact he.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hsmall)
  have hc := priced_class e ht (a:=n^2) le_rfl (Nat.add_le_add_left hhi _) hq hu hw
  have hsub : classGood n (n^2) (x*q) q u i j ⊆ classGood n (n^2) (2*n) q u i j := by
    intro m hm
    obtain ⟨hm,hres⟩ := mem_filter.mp hm
    obtain ⟨hi,hp⟩ := mem_filter.mp hm
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,
      hh.trans (Nat.add_le_add_left hhi _)⟩,hp⟩,hres⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 111)
  calc
    _ = w*(111*n) := by ring
    _ ≤ w*(56*(x*q)) := Nat.mul_le_mul_left _ (by omega)
    _ = 56*(w*(x*q)) := by ring
    _ ≤ 56*(111*Nat.log 2 n*q.totient*(classGood n (n^2) (2*n) q u i j).card) :=
      Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))
    _ = _ := by ring

/-- Every reduced residue with q ≤ n^(1/25) has the expected totient
scaling in the full square window. -/
theorem residue_squarefree_P2 {n q u : ℕ} (ht : 11000000000 ≤ Nat.log 2 n)
    (hq : 0 < q) (hu : Nat.Coprime u q) (hsmall : q^25 ≤ n) :
    n ≤ 56*Nat.log 2 n*q.totient*(classGood n (n^2) (2*n) q u 5 16).card := by
  simpa only [one_mul] using priced_residue regular_offer ht hq hu hsmall

/-- A denser count at the lower roughness exponent 47/200. -/
theorem dense_residue_P2 {n q u : ℕ} (ht : 11000000000 ≤ Nat.log 2 n)
    (hq : 0 < q) (hu : Nat.Coprime u q) (hsmall : q^25 ≤ n) :
    n ≤ 4*Nat.log 2 n*q.totient*(classGood n (n^2) (2*n) q u 47 200).card := by
  have h := priced_residue quarter_offer ht hq hu hsmall
  simp only [Nat.mul_assoc] at h ⊢
  omega

/-- A direct witness statement, independent of the counting definitions. -/
theorem eventual_squarefree_P2_mod {n q u : ℕ} (ht : 11000000000 ≤ Nat.log 2 n)
    (hq : 0 < q) (hu : Nat.Coprime u q) (hsmall : q^25 ≤ n) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ m ≡ u [MOD q] ∧ Squarefree m ∧
      m.primeFactorsList.length ≤ 2 ∧ ∀ p : ℕ, p.Prime → p ∣ m → n^5 < p^16 := by
  have hc := residue_squarefree_P2 ht hq hu hsmall
  have hn : 0 < n := by have := ht.trans (Nat.log_le_self _ _); omega
  obtain ⟨m,hm⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le hc))
  obtain ⟨hm,hres⟩ := mem_filter.mp hm
  obtain ⟨hi,hs,hfew,hfac⟩ := mem_filter.mp hm
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
  refine ⟨m,hlo,by nlinarith only [hhi],hres,hs,hfew,?_⟩
  intro p hp hdiv
  exact hfac.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hdiv) _)

end Legendre.Two
