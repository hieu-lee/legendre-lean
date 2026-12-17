import Legendre.ShortTwo
import Legendre.ClassData

/-!
# Squarefree two-almost-primes in every reduced residue class

The binary width debit r and the modulus cost 3s enter the same
short-interval schedule. Removing the primes dividing q from the
sieve preserves the volume gain q/φ(q) in the final count.
-/

open Finset
namespace Legendre.Two
open LinearSieve

/-- Admissible labels in the given reduced residue. L is the physical
interval length, not the number of progression positions. -/
def classGood (n a L q u i j : ℕ) :=
  (shortGood n a L i j).filter (fun m => m ≡ u [MOD q])

/-- An arithmetic parameter test for all three schedules. -/
theorem class_profile (reg : Regime) {n a x q u k r s c i j : ℕ}
    (hk : 1000000 ≤ k) (ha : n^2 ≤ a) (hb : a+x*q ≤ n^2+2*n)
    (hq : 0 < q) (hu : Nat.Coprime u q)
    (hx : n ≤ x*2^r) (hqs : q ≤ 2^s) (hs : s ≤ 1000*k)
    (hdeep : 20000*k+3*(r+3*s) ≤ 2*Nat.log 2 n) (ht : Nat.log 2 n ≤ 10700*k)
    (hcost : c*k+2*(Nat.log 2 n+1) ≤ 3*height reg*k)
    (hi : 0 < i) (hij : (Nat.log 2 n+1)*i ≤ cutoff reg*k*j) :
    (retained reg*c-(height reg:ℚ)*debit reg)*((x*q:ℕ):ℚ) ≤
      (101/80:ℚ)*cutoff reg*c*k*
        ((q.totient*(classGood n a (x*q) q u i j).card:ℕ):ℚ) := by
  obtain ⟨I,hsub,hres,data⟩ := progression_data hk ha hb hq hu hx hqs hs hdeep ht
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

private theorem class_shift {n x q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hu : x*q ≤ 2*n) (hw : n^24*q^75 ≤ (8*x)^25) :
    let t := Nat.log 2 n
    let s := Nat.log 2 q + 1
    let R := t/25 + 8
    3*s ≤ R ∧ n ≤ x*2^(R-3*s) := by
  intro t s R
  let d := t/25+1
  have hq0 : 2^(s-1) ≤ q := Nat.pow_log_le_self _ hq.ne'
  have hn0 : n ≤ 2^(25*d) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold d t; omega))
  have hstep : n*q^3 ≤ x*2^(d+3) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 25 ≠ 0)).mp
    calc
      _ = (n^24*q^75)*n := by ring
      _ ≤ (8*x)^25 * 2^(25*d) := Nat.mul_le_mul hw hn0
      _ = _ := by
        rw [show 25*d = d*25 by omega,pow_mul,← mul_pow,pow_add]
        congr 1
        ring
  have hs : 3*s ≤ R := by
    have hu' : x ≤ 2*n := (Nat.le_mul_of_pos_right x hq).trans hu
    have h₁ : n*(2^(s-1))^3 ≤ 2*n*2^(d+3) :=
      (Nat.mul_le_mul_left n (Nat.pow_le_pow_left hq0 _)).trans
        (hstep.trans (Nat.mul_le_mul_right _ hu'))
    have h₂ : (2^(s-1))^3 ≤ 2^(d+4) := by
      apply Nat.le_of_mul_le_mul_left _ hn
      rw [show d+4 = d+3+1 by omega,pow_succ]
      exact h₁.trans_eq (by ring)
    rw [←pow_mul] at h₂
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₂
    unfold R d at *
    omega
  refine ⟨hs,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2^(s-1))^3)
  refine (Nat.mul_le_mul_left n (Nat.pow_le_pow_left hq0 _)).trans (hstep.trans ?_)
  rw [mul_assoc, ←pow_mul, ←pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold d R; omega))

/-- The factor 8 includes rounding room at the endpoints. This permits
arbitrary reduced classes when x^100 ≥ n^99, with no separate step bound. -/
theorem class_squarefree_P2 {n a x q u : ℕ} (ht : 11000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x*q ≤ n^2+2*n) (hq : 0 < q) (hu : Nat.Coprime u q)
    (hw : n^24*q^75 ≤ (8*x)^25) :
    x*q ≤ 111*Nat.log 2 n*q.totient*(classGood n a (x*q) q u 5 16).card := by
  let t := Nat.log 2 n
  let R := t/25+8
  let s := Nat.log 2 q+1
  let k := (2*t-3*R)/20000
  have hn : 0 < n := by
    by_contra! h
    rw [show n=0 by omega,Nat.log_zero_right] at ht
    omega
  obtain ⟨hs,hx⟩ := class_shift hn hq (by omega) hw
  change 3*s ≤ R at hs
  have h := class_profile .regular (k:=k) (r:=R-3*s) (s:=s) (c:=8717) (i:=5) (j:=16)
    (by unfold k R t; omega) ha hb hq hu hx (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
    (by unfold k R t at *; omega) (by unfold k R t at *; omega) (by unfold k R t; omega)
    (by simp only [height]; unfold k R t; omega)
    (by decide) (by simp only [cutoff]; unfold k R t; omega)
  rw [Nat.mul_assoc _ q.totient]
  simp only [retained,height,debit,cutoff,Nat.cast_ofNat] at h
  exact priced (L:=10638) (by unfold k R t; omega) (by norm_num) (by norm_num) h

/-- Every reduced progression of n^(99/100) or more positions, with
squarefree labels and prime factors exceeding n^(5/16). -/
theorem short_squarefree_P2_mod {n a x q u : ℕ} (ht : 11000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x*q ≤ n^2+2*n) (hq : 0 < q) (hu : Nat.Coprime u q)
    (hw : n^99 ≤ x^100) :
    x*q ≤ 111*Nat.log 2 n*q.totient*(classGood n a (x*q) q u 5 16).card := by
  apply class_squarefree_P2 ht ha hb hq hu
  have hn : 0 < n := by
    by_contra! h
    rw [show n=0 by omega,Nat.log_zero_right] at ht
    omega
  have hx : 0 < x := by by_contra! h; simp [show x=0 by omega,hn.ne'] at hw
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < x^75)
  calc
    _ = n^24*(x*q)^75 := by ring
    _ ≤ n^24*(2*n)^75 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^75*n^99 := by ring
    _ ≤ 2^75*x^100 := Nat.mul_le_mul_left _ hw
    _ = _ := by ring

/-- Every reduced residue with q ≤ n^(1/100) has the expected totient
scaling in the full square window. -/
theorem residue_squarefree_P2 {n q u : ℕ} (ht : 11000000000 ≤ Nat.log 2 n)
    (hq : 0 < q) (hu : Nat.Coprime u q) (hsmall : q^100 ≤ n) :
    n ≤ 56*Nat.log 2 n*q.totient*(classGood n (n^2) (2*n) q u 5 16).card := by
  let x := 2*n/q
  have hn : 56^2 ≤ n := (show 56^2 ≤ Nat.log 2 n by omega).trans (Nat.log_le_self _ _)
  have h56 : 56*q ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,pow_two n]
    exact Nat.mul_le_mul hn ((Nat.pow_le_pow_right hq (by decide : 2 ≤ 100)).trans hsmall)
  have hlo : 2*n < x*q+q := Nat.lt_div_mul_add (a:=2*n) hq
  have hhi : x*q ≤ 2*n := Nat.div_mul_le_self _ _
  have hx : n^99 ≤ x^100 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    rw [←pow_succ]
    have he := Nat.pow_le_pow_left (by omega : n ≤ x*q) 100
    rw [mul_pow] at he
    exact he.trans (Nat.mul_le_mul_left _ hsmall)
  have hc := short_squarefree_P2_mod ht (a:=n^2) le_rfl (Nat.add_le_add_left hhi _) hq hu hx
  have hsub : classGood n (n^2) (x*q) q u 5 16 ⊆ classGood n (n^2) (2*n) q u 5 16 := by
    intro m hm
    obtain ⟨hm,hres⟩ := mem_filter.mp hm
    obtain ⟨hi,hp⟩ := mem_filter.mp hm
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,
      hh.trans (Nat.add_le_add_left hhi _)⟩,hp⟩,hres⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 111)
  calc
    _ ≤ 56*(x*q) := by omega
    _ ≤ 56*(111*Nat.log 2 n*q.totient*(classGood n (n^2) (2*n) q u 5 16).card) :=
      Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))
    _ = _ := by ring

/-- A direct witness statement, independent of the counting definitions. -/
theorem eventual_squarefree_P2_mod {n q u : ℕ} (ht : 11000000000 ≤ Nat.log 2 n)
    (hq : 0 < q) (hu : Nat.Coprime u q) (hsmall : q^100 ≤ n) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ m ≡ u [MOD q] ∧ Squarefree m ∧
      m.primeFactorsList.length ≤ 2 ∧ ∀ p : ℕ, p.Prime → p ∣ m → n^5 < p^16 := by
  have hc := residue_squarefree_P2 ht hq hu hsmall
  have hn : 0 < n := (pow_pos hq 100).trans_le hsmall
  obtain ⟨m,hm⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le hc))
  obtain ⟨hm,hres⟩ := mem_filter.mp hm
  obtain ⟨hi,hs,hfew,hfac⟩ := mem_filter.mp hm
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
  refine ⟨m,hlo,by nlinarith only [hhi],hres,hs,hfew,?_⟩
  intro p hp hdiv
  exact hfac.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hdiv) _)

end Legendre.Two
