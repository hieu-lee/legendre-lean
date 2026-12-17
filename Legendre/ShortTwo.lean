import Legendre.P2Weights
import Legendre.Separation

/-!
# Squarefree two-almost-primes throughout shorter subintervals

A width debit of r bits replaces the distribution margin k by k+r.
All shell prices stay unchanged; the final charge on a label with at
least three factors is reduced by twice the extra height of the index.
The same extraction works with different pairs of lower and upper weights.
-/

open Finset
namespace Legendre.Two
open Rough WeightedLabels LinearSieve

/-- Sifted two-almost-primes in (a,a+x], with quantitative roughness. -/
def shortGood (n a x i j : ℕ) : Finset ℕ :=
  (Ioc a (a+x)).filter fun m =>
    Squarefree m ∧ m.primeFactorsList.length ≤ 2 ∧ n^i < m.minFac^j

private theorem local_rate {n a x k r l b c i j : ℕ} {u v : ℚ}
    (hk : 1000000 ≤ k) (seg : Segment k n a x r)
    (hl : 0 < l) (hcost : c*k+2*(Nat.log 2 n+1) ≤ 3*b*k)
    (hi : 0 < i) (hij : (Nat.log 2 n+1)*i ≤ l*k*j)
    (hw : let S := through (2^(l*k))
          let A := (sift S a (a+x)).filter Squarefree
          let M := (x:ℚ)*density S
          u*M ≤ A.card ∧
          ((∑ m ∈ A, loss (l*k) (b*k) m : ℕ):ℚ) ≤ (b:ℚ)*k*v*M) :
    (u*c-(b:ℚ)*v)*x ≤ (101/80:ℚ)*l*c*k*(shortGood n a x i j).card := by
  let S := through (2^(l*k))
  let M := (x:ℚ)*density S
  let A := clipped a x (2^(l*k))
  let B := A.filter (fun m => ¬m.primeFactorsList.length ≤ 2)
  let G := shortGood n a x i j
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  obtain ⟨ha,hw⟩ := hw
  have hbad : c*k*B.card ≤ ∑ m ∈ A, loss (l*k) (b*k) m := by
    refine excess (R:=(Nat.log 2 n+1)*2) ?_ ?_
    · rwa [mul_comm (Nat.log 2 n+1), ← mul_assoc]
    intro m hm
    obtain ⟨hI,hs⟩ := mem_filter.mp hm
    obtain ⟨hI,hfree⟩ := mem_filter.mp hI
    refine ⟨hs,hfree,?_⟩
    rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left (show n+1 ≤ 2^(Nat.log 2 n+1) from hn) 2)
    exact ((mem_Ioc.mp hI).2.trans seg.right).trans
      (by rw [show (n+1)^2=n^2+2*n+1 by ring]; omega)
  have hb : (c:ℚ)*k*B.card ≤ (b:ℚ)*k*v*M := le_trans (by exact_mod_cast hbad) hw
  have hcov : A.card ≤ G.card+B.card := by
    suffices A ⊆ G ∪ B from (card_le_card this).trans (card_union_le _ _)
    intro m hm
    by_cases h : m.primeFactorsList.length ≤ 2
    · obtain ⟨hI,hs⟩ := mem_filter.mp hm
      obtain ⟨hI,hfree⟩ := mem_filter.mp hI
      refine mem_union_left _ (mem_filter.mpr ⟨hI,hs,h,?_⟩)
      have hm' : 1 < m := (Nat.one_le_pow _ _ seg.pos).trans_lt
        (seg.left.trans_lt (mem_Ioc.mp hI).1)
      have hp := Nat.minFac_prime hm'.ne'
      have hmin : 2^(l*k) < m.minFac := by
        by_contra! hsmall
        exact hfree _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hsmall⟩,hp⟩) (Nat.minFac_dvd m)
      refine (Nat.pow_lt_pow_left hn hi.ne').trans_le
        (le_trans ?_ (Nat.pow_le_pow_left hmin.le j))
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hij
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,h⟩)
  have hcov' : (A.card:ℚ) ≤ G.card+B.card := by exact_mod_cast hcov
  have hh : (u*c-(b:ℚ)*v)*k*M ≤ (c:ℚ)*k*G.card := by
    change u*M ≤ A.card at ha
    linarith only [mul_le_mul_of_nonneg_left (ha.trans hcov') (by positivity : 0 ≤ (c:ℚ)*k),hb]
  have he : 1 ≤ (101/80:ℚ)*((l:ℚ)*k)*density S := by
    simpa only [Nat.cast_mul] using Mertens.euler_lower
      (hk.trans (Nat.le_mul_of_pos_left k hl))
  have hden : (x:ℚ) ≤ (101/80:ℚ)*l*k*M := by
    unfold M
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) x)]
  change (u*c-(b:ℚ)*v)*x ≤ (101/80:ℚ)*l*c*k*G.card
  by_cases h : 0 ≤ u*c-(b:ℚ)*v
  · linarith only [mul_le_mul_of_nonneg_left hden h,
      mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (101/80:ℚ)*l)]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (Nat.cast_nonneg x)).trans
      (by positivity)

private theorem priced {L t k x b G : ℕ} {C V : ℚ}
    (hL : L*k ≤ t) (hC : 0 < C) (hfee : V ≤ (L:ℚ)*b*C)
    (h : C*x ≤ V*k*G) : x ≤ b*t*G := by
  have hL' : (L:ℚ)*k ≤ t := by exact_mod_cast hL
  suffices (x:ℚ) ≤ (b:ℚ)*t*G by exact_mod_cast this
  apply le_of_mul_le_mul_left _ hC
  linarith only [h, mul_le_mul_of_nonneg_right hfee (by positivity : 0 ≤ (k:ℚ)*G),
    mul_le_mul_of_nonneg_right hL' (by positivity : 0 ≤ (b:ℚ)*C*G)]

private theorem width_debit {n x d r : ℕ}
    (hx : n^d ≤ x^(d+1)) (hr : Nat.log 2 n+1 ≤ r*(d+1)) : n ≤ x*2^r := by
  apply (Nat.pow_le_pow_iff_left (by omega : d+1 ≠ 0)).mp
  rw [mul_pow,← pow_mul,pow_succ n]
  exact Nat.mul_le_mul hx ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) hr))

/-- Interpolate the density and least-factor guarantees. The width
debit `r`, scale `k` and per-label charge `c` are integer parameters.
All cost and roughness tests involve only their arithmetic and the
binary index; no prime-distribution hypothesis is needed. -/
theorem short_profile {n a x k r c i j : ℕ}
    (hk : 1000000 ≤ k) (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n)
    (hx : n ≤ x*2^r) (hdeep : 20000*k+3*r ≤ 2*Nat.log 2 n)
    (hc : 8685 ≤ c) (hcost : c*k+2*(Nat.log 2 n+1) ≤ 29994*k)
    (hi : 0 < i) (hij : (Nat.log 2 n+1)*i ≤ 3334*k*j) :
    ((95071/100000:ℚ)*c-9998*(82579/100000))*x ≤
      (101/80:ℚ)*3334*c*k*(shortGood n a x i j).card := by
  have hn : 0 < n := by
    by_contra! hh
    rw [show n=0 by omega,Nat.log_zero_right] at hdeep
    omega
  have hu : Nat.log 2 n ≤ 10700*k := by
    have := Nat.mul_le_mul_right k hc
    omega
  have seg : Segment k n a x r := ⟨hn,ha,hb,hx,hdeep,hu⟩
  have h := local_rate (l:=3334) (b:=9998) (u:=95071/100000) (v:=82579/100000)
    hk seg (by decide) hcost hi hij (by
      simpa only [Nat.cast_ofNat] using weighted_labels k n a x r hk seg)
  simpa only [Nat.cast_ofNat] using h

/-- At width n^(24/25), all the factors exceed n^(5/16). -/
theorem short_squarefree_P2 {n a x : ℕ} (ht : 11000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n^24 ≤ x^25) :
    x ≤ 111*Nat.log 2 n*(shortGood n a x 5 16).card := by
  let t := Nat.log 2 n
  let r := t/25+1
  let k := (2*t-3*r)/20000
  have h := short_profile (k:=k) (r:=r) (c:=8717) (i:=5) (j:=16)
    (by unfold k r t; omega) ha hb (width_debit (d:=24) hx (by unfold r t; omega))
    (by unfold k r t; omega) (by decide) (by unfold k r t; omega)
    (by decide) (by unfold k r t; omega)
  exact priced (L:=10638) (by unfold k r t; omega) (by norm_num) (by norm_num) h

/-- At width n^(31/32), the lower count improves and so does roughness. -/
theorem medium_squarefree_P2 {n a x : ℕ} (ht : 11000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n^31 ≤ x^32) :
    x ≤ 12*Nat.log 2 n*(shortGood n a x 20 63).card := by
  let t := Nat.log 2 n
  let r := t/32+1
  let k := (2*t-3*r)/20000
  have h := short_profile (k:=k) (r:=r) (c:=9010) (i:=20) (j:=63)
    (by unfold k r t; omega) ha hb (width_debit (d:=31) hx (by unfold r t; omega))
    (by unfold k r t; omega) (by decide) (by unfold k r t; omega)
    (by decide) (by unfold k r t; omega)
  exact priced (L:=10491) (by unfold k r t; omega) (by norm_num) (by norm_num) h

/-- At width n^(59/60), the density reaches 1/(6 floor(log₂ n)). -/
theorem dense_short_squarefree_P2 {n a x : ℕ} (ht : 11000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n^59 ≤ x^60) :
    x ≤ 6*Nat.log 2 n*(shortGood n a x 13 40).card := by
  let t := Nat.log 2 n
  let r := t/60+1
  let k := (2*t-3*r)/20000
  have h := short_profile (k:=k) (r:=r) (c:=9481) (i:=13) (j:=40)
    (by unfold k r t; omega) ha hb (width_debit (d:=59) hx (by unfold r t; omega))
    (by unfold k r t; omega) (by decide) (by unfold k r t; omega)
    (by decide) (by unfold k r t; omega)
  exact priced (L:=10256) (by unfold k r t; omega) (by norm_num) (by norm_num) h

/-- At width n^(99/100), all the factors exceed n^(20/61). -/
theorem raised_short_squarefree_P2 {n a x : ℕ} (ht : 11000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n^99 ≤ x^100) :
    x ≤ 5*Nat.log 2 n*(shortGood n a x 20 61).card := by
  let t := Nat.log 2 n
  let r := t/100+1
  let k := (2*t-3*r)/20000
  have h := short_profile (k:=k) (r:=r) (c:=9689) (i:=20) (j:=61)
    (by unfold k r t; omega) ha hb (width_debit (d:=99) hx (by unfold r t; omega))
    (by unfold k r t; omega) (by decide) (by unfold k r t; omega)
    (by decide) (by unfold k r t; omega)
  exact priced (L:=10152) (by unfold k r t; omega) (by norm_num) (by norm_num) h

/-- Every translated interval of length at least n in the open
window contains squarefree P₂ labels with every factor above n^(3/7). -/
theorem high_segment_P2 {n a x : ℕ} (ht : 10000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    x ≤ 53*Nat.log 2 n*(shortGood n a x 3 7).card := by
  let t := Nat.log 2 n
  let k := t/10000
  have hk : 1000000 ≤ k := by unfold k t; omega
  have hn : 0 < n := by
    by_contra! hh
    rw [show n=0 by omega,Nat.log_zero_right] at ht
    omega
  have seg : Segment k n a x 0 :=
    ⟨hn,ha,hb,by simpa using hx,by unfold k t; omega,by unfold k t; omega⟩
  have h := local_rate (l:=4287) (b:=9000) (u:=75130/100000) (v:=57623/100000)
    (i:=3) (j:=7) (c:=6998) hk seg (by decide) (by unfold k t; omega)
    (by decide) (by unfold k t; omega) (by
      simpa only [Nat.cast_ofNat] using weighted_high k n a x 0 hk seg)
  exact priced (L:=10000) (by unfold k t; omega) (by norm_num) (by norm_num) h

/-- Retain the high roughness floor while excluding all central
divisors for the radius corresponding to the chosen width. -/
theorem high_separated_P2 {n a x : ℕ} (ht : 10000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    x ≤ 73*Nat.log 2 n*(Strip.retain n x (shortGood n a x 3 7)).card := by
  let S := shortGood n a x 3 7
  have hn : 0 < n := by
    by_contra! h
    rw [show n=0 by omega,Nat.log_zero_right] at ht
    omega
  have hs : S ⊆ sift (through (2^(1023*(Nat.log 2 n/4100)))) (n^2) (n^2+2*n) := by
    intro m hm
    obtain ⟨hI,_,_,hp⟩ := mem_filter.mp hm
    refine mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨ha.trans_lt (mem_Ioc.mp hI).1,(mem_Ioc.mp hI).2.trans hb⟩,?_⟩
    intro p h hd
    obtain ⟨hi,hpr⟩ := mem_filter.mp h
    have hu := (Nat.minFac_le_of_dvd hpr.two_le hd).trans (mem_Ioc.mp hi).2
    apply hp.not_ge
    refine (Nat.pow_le_pow_left hu 7).trans
      (le_trans ?_ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn.ne') 3))
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlo : x ≤ 53*Nat.log 2 n*S.card := high_segment_P2 ht ha hb hx
  have hhi := Strip.retain_loss hn ht hx (by omega) S hs
  rw [Nat.mul_assoc,Nat.mul_sub] at hhi
  rw [Nat.mul_assoc] at hlo ⊢
  change x ≤ 73*(Nat.log 2 n*(Strip.retain n x S).card)
  omega

end Legendre.Two
