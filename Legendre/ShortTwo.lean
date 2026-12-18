import Legendre.Two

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

/-- Extract a count from a calibrated sample, with natural support and
an arbitrary nonnegative effective volume. -/
theorem sample_rate {n k l b c i j : ℕ} {u v x : ℚ} {I G : Finset ℕ}
    (hk : 1000000 ≤ k) (hn0 : 0 < n) (hx : 0 ≤ x)
    (hI' : I ⊆ Ioc (n^2) (n^2+2*n))
    (hG : ∀ m ∈ I, Squarefree m → m.primeFactorsList.length ≤ 2 → n^i < m.minFac^j → m ∈ G)
    (hl : 0 < l) (hcost : c*k+2*(Nat.log 2 n+1) ≤ 3*b*k)
    (hi : 0 < i) (hij : (Nat.log 2 n+1)*i ≤ l*k*j)
    (hw : let S := through (2^(l*k))
          let A := samples I (2^(l*k))
          let M := x*density S
          u*M ≤ A.card ∧
          ((∑ m ∈ A, loss (l*k) (b*k) m : ℕ):ℚ) ≤ (b:ℚ)*k*v*M) :
    (u*c-(b:ℚ)*v)*x ≤ (101/80:ℚ)*l*c*k*G.card := by
  let S := through (2^(l*k))
  let M := x*density S
  let A := samples I (2^(l*k))
  let B := A.filter (fun m => ¬m.primeFactorsList.length ≤ 2)
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  obtain ⟨ha,hw⟩ := hw
  have hbad : c*k*B.card ≤ ∑ m ∈ A, loss (l*k) (b*k) m := by
    refine excess (R:=(Nat.log 2 n+1)*2) ?_ ?_
    · rwa [mul_comm (Nat.log 2 n+1), ← mul_assoc]
    intro m hm
    obtain ⟨hI,hs⟩ := mem_filter.mp hm
    obtain ⟨hi',hfree⟩ := mem_filter.mp hI
    refine ⟨hs,hfree,?_⟩
    rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left (show n+1 ≤ 2^(Nat.log 2 n+1) from hn) 2)
    exact (mem_Ioc.mp (hI' hi')).2.trans
      (by rw [show (n+1)^2=n^2+2*n+1 by ring]; omega)
  have hb : (c:ℚ)*k*B.card ≤ (b:ℚ)*k*v*M := le_trans (by exact_mod_cast hbad) hw
  have hcov : A.card ≤ G.card+B.card := by
    suffices A ⊆ G ∪ B from (card_le_card this).trans (card_union_le _ _)
    intro m hm
    by_cases h : m.primeFactorsList.length ≤ 2
    · obtain ⟨hI,hs⟩ := mem_filter.mp hm
      obtain ⟨hi',hfree⟩ := mem_filter.mp hI
      refine mem_union_left _ (hG m hi' hs h ?_)
      have hm' : 1 < m := (Nat.one_le_pow _ _ hn0).trans_lt
        (mem_Ioc.mp (hI' hi')).1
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
  have hden : x ≤ (101/80:ℚ)*l*k*M := by
    unfold M
    linarith only [mul_le_mul_of_nonneg_left he hx]
  change (u*c-(b:ℚ)*v)*x ≤ (101/80:ℚ)*l*c*k*G.card
  by_cases h : 0 ≤ u*c-(b:ℚ)*v
  · linarith only [mul_le_mul_of_nonneg_left hden h,
      mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (101/80:ℚ)*l)]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hx).trans
      (by positivity)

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
  exact sample_rate (I:=Ioc a (a+x)) (x:=(x:ℚ)) hk seg.pos (Nat.cast_nonneg _)
    (fun _ h => mem_Ioc.mpr ⟨seg.left.trans_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans seg.right⟩)
    (fun m h hs hf hp => mem_filter.mpr ⟨h,hs,hf,hp⟩) hl hcost hi hij hw

theorem priced {L t k x b G : ℕ} {C V : ℚ}
    (hL : L*k ≤ t) (hC : 0 < C) (hfee : V ≤ (L:ℚ)*b*C)
    (h : C*x ≤ V*k*G) : x ≤ b*t*G := by
  have hL' : (L:ℚ)*k ≤ t := by exact_mod_cast hL
  suffices (x:ℚ) ≤ (b:ℚ)*t*G by exact_mod_cast this
  apply le_of_mul_le_mul_left _ hC
  linarith only [h, mul_le_mul_of_nonneg_right hfee (by positivity : 0 ≤ (k:ℚ)*G),
    mul_le_mul_of_nonneg_right hL' (by positivity : 0 ≤ (b:ℚ)*C*G)]

theorem width_debit {n x d r : ℕ}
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
  have hu : Nat.log 2 n ≤ 11000*k := by
    have := Nat.mul_le_mul_right k hc
    omega
  have seg : Segment k n a x r := ⟨hn,ha,hb,hx,hdeep,hu⟩
  have h := local_rate (l:=3334) (b:=9998) (u:=95071/100000) (v:=82579/100000)
    hk seg (by decide) hcost hi hij (by
      simpa only [Nat.cast_ofNat] using weighted_labels k n a x r hk seg)
  simpa only [Nat.cast_ofNat] using h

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

/-- A prime in the next shell already contributes 9000 k − log₂ p
to the Richert loss. Paying only the remaining shortfall, rather
than discarding the label at full cost, raises the least-factor floor. -/
private theorem lifted_charge {n a x k u i b : ℕ} (seg : Segment k n a x 0)
    (ht : 100*(Nat.log 2 n+1) ≤ 1000001*k) (hu : u ≤ 4445*k)
    (hi : 0 < i) (hpow : (Nat.log 2 n+1)*i ≤ u*b) :
    let A := clipped a x (2^(4287*k))
    let P := shell (4287*k) u
    6999980*k*A.card ≤ 1000*(∑ m ∈ A, loss (4287*k) (9000*k) m) +
      551*(∑ p ∈ P, Nat.log 2 p * (A.filter (p ∣ ·)).card) +
      6999980*k*(shortGood n a x i b).card := by
  intro A P
  let G := shortGood n a x i b
  let bill (m : ℕ) := ∑ p ∈ P.filter (· ∣ m), Nat.log 2 p
  have he : (∑ m ∈ A, bill m) = ∑ p ∈ P, Nat.log 2 p * (A.filter (p ∣ ·)).card := by
    simp only [bill,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  calc
    _ = ∑ _m ∈ A, 6999980*k := by rw [sum_const,Nat.nsmul_eq_mul,mul_comm]
    _ ≤ ∑ m ∈ A, (1000*loss (4287*k) (9000*k) m + 551*bill m +
          if m ∈ G then 6999980*k else 0) := by
      apply sum_le_sum
      intro m h
      obtain ⟨hI,hs⟩ := mem_filter.mp h
      obtain ⟨hI,hfree⟩ := mem_filter.mp hI
      obtain ⟨hl,hh⟩ := mem_Ioc.mp hI
      by_cases hbad : 3 ≤ m.primeFactorsList.length
      · have hm : m ≤ 2^((Nat.log 2 n+1)*2) := by
          rw [pow_mul]
          refine (hh.trans seg.right).trans
            (le_trans ?_ (Nat.pow_le_pow_left (show n+1 ≤ 2^(Nat.log 2 n+1) from hn) 2))
          rw [show (n+1)^2=n^2+2*n+1 by ring]
          omega
        have := bad_cost (b:=9000*k) hs hfree hm hbad
        omega
      have hm : 1 < m := (Nat.one_le_pow _ _ seg.pos).trans_lt (seg.left.trans_lt hl)
      have hp := Nat.minFac_prime hm.ne'
      rcases le_or_gt m.minFac (2^u) with hsmall|hlarge
      · have hlow : 2^(4287*k) < m.minFac := lt_of_not_ge fun h =>
          hfree _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,h⟩,hp⟩) (Nat.minFac_dvd m)
        have hhigh := hsmall.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show u ≤ 9000*k by omega))
        have hf : 9000*k-Nat.log 2 m.minFac ≤ loss (4287*k) (9000*k) m :=
          single_le_sum (f:=WeightedShell.fee (9000*k)) (fun _ _ => Nat.zero_le _)
            (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlow,hhigh⟩,hp⟩,Nat.minFac_dvd m⟩)
        have hb : Nat.log 2 m.minFac ≤ bill m :=
          single_le_sum (f:=Nat.log 2) (fun _ _ => Nat.zero_le _)
            (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlow,hsmall⟩,hp⟩,Nat.minFac_dvd m⟩)
        have hlog : Nat.log 2 m.minFac ≤ u :=
          (Nat.log_mono_right hsmall).trans_eq (Nat.log_pow (by decide) _)
        omega
      · have hmin : n^i < m.minFac^b := by
          refine (Nat.pow_lt_pow_left hn hi.ne').trans_le
            (le_trans ?_ (Nat.pow_le_pow_left hlarge.le b))
          rw [←pow_mul,←pow_mul]
          exact Nat.pow_le_pow_right (by decide) hpow
        have hg : m ∈ G := mem_filter.mpr ⟨hI,hs,by omega,hmin⟩
        rw [ite_eq_left hg]
        omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,he,
        ←sum_filter,sum_const,Nat.nsmul_eq_mul,mul_comm _ (6999980*k)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _
        (card_le_card (fun _ h => (mem_filter.mp h).2))) _

private theorem lifted_rate {k t x j A B C G : ℕ} {M L : ℚ}
    (hk : 1000000 ≤ k) (ht : 10000*k ≤ t) (hj : j ≤ 158)
    (hm : 0 ≤ M) (hl : L ≤ (j:ℚ)*k+2)
    (h₁ : (75617/100000:ℚ)*M ≤ A)
    (h₂ : (B:ℚ) ≤ (9000:ℚ)*k*(56555/100000)*M)
    (h₃ : (C:ℚ) ≤ (2070/1000)*M*L + k*M/500)
    (hcov : 6999980*k*A ≤ 1000*B + 551*C + 6999980*k*G)
    (hden : (x:ℚ) ≤ (101/80:ℚ)*4287*k*M) :
    (203220-1141*j)*x ≤ 3789000*t*G := by
  have hk' : (1000000:ℚ) ≤ k := by exact_mod_cast hk
  have ht' : (10000:ℚ)*k ≤ t := by exact_mod_cast ht
  have hcov' : (6999980:ℚ)*k*A ≤ 1000*B + 551*C + 6999980*k*G := by exact_mod_cast hcov
  have hpay : ((203220:ℚ)-1141*j)*k*M ≤ 6999980*k*G := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) k),h₂,h₃,hcov',
      mul_le_mul_of_nonneg_left hl hm,mul_le_mul_of_nonneg_right hk' hm,hm,
      mul_nonneg (by positivity : 0 ≤ (j:ℚ)*k) hm]
  have hpos : (1141:ℚ)*j ≤ 203220 := by exact_mod_cast (show 1141*j ≤ 203220 by omega)
  have he : ((203220:ℚ)-1141*j)*x ≤ 3789000*t*G := by
    linarith only [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℚ) G),
      mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr hpos),hpay,
      mul_nonneg (Nat.cast_nonneg (α:=ℚ) k) (Nat.cast_nonneg (α:=ℚ) G)]
  have hh : (((203220-1141*j:ℕ):ℚ))*x ≤ 3789000*t*G := by
    push_cast [Nat.cast_sub (show 1141*j ≤ 203220 by omega)]
    exact he
  exact_mod_cast hh

/-- Raising the high cutoff by j logarithmic units permits any
least-factor exponent i/b satisfying these integer constraints. -/
def HighCut (i b j : ℕ) : Prop :=
  0 < i ∧ b ≤ 3*i ∧ j ≤ 158 ∧ 1000001*i ≤ 100*(4287+j)*b

instance (i b j : ℕ) : Decidable (HighCut i b j) := by
  unfold HighCut
  infer_instance

private theorem high_rate (i b j : ℕ) (hcut : HighCut i b j)
    {n a x : ℕ} (ht : 10000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    (203220-1141*j)*x ≤ 3789000*Nat.log 2 n*(shortGood n a x i b).card := by
  obtain ⟨hi,_,hj,hup⟩ := hcut
  let t := Nat.log 2 n
  let k := t/10000
  let u := (4287+j)*k
  have hk : 1000000 ≤ k := by unfold k t; omega
  have htop : 100*(Nat.log 2 n+1) ≤ 1000001*k := by unfold k t; omega
  have hlow : 10000*k ≤ t := by unfold k; omega
  have hn : 0 < n := by
    by_contra! hh
    rw [show n=0 by omega,Nat.log_zero_right] at ht
    omega
  have seg : Segment k n a x 0 :=
    ⟨hn,ha,hb,by simpa using hx,by unfold k t; omega,by unfold k t; omega⟩
  have hu : u ≤ 4445*k := Nat.mul_le_mul_right _ (by omega)
  have hl : 4287*k ≤ u := Nat.mul_le_mul_right _ (by omega)
  have hpow : (Nat.log 2 n+1)*i ≤ u*b := by
    unfold u
    linarith only [Nat.mul_le_mul_right k hup,Nat.mul_le_mul_right i htop]
  let S := through (2^(4287*k))
  let M := (x:ℚ)*density S
  let P := shell (4287*k) u
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ 2^(4287*k) < p ∧ p ≤ 2^u :=
    ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩
  have hmass : logMass P ≤ (j:ℚ)*k+2 := by
    have hu' : (u:ℚ) = (4287:ℚ)*k+j*k := by unfold u; push_cast; ring
    have hh := FactorShell.log_mass hl hp
    rw [hu',Nat.cast_mul,Nat.cast_ofNat] at hh
    unfold logMass
    linarith only [hh]
  have h₃ := incidence_cost k n a x 4287 hk (by decide) (by decide) seg u 552 7404
    (2070/1000) (by omega) (by decide) (by decide) (by decide +kernel)
    (Or.inr ⟨by unfold t at *;omega,by unfold t at *;omega⟩) P
    (fun p h => ⟨(hp p h).1,(hp p h).2.2⟩)
  obtain ⟨h₁,h₂⟩ := weighted_high k n a x 0 hk seg
  have hM : 0 ≤ M := mul_nonneg (by positivity)
    (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have hden : (x:ℚ) ≤ (101/80:ℚ)*4287*k*M := by
    have he : 1 ≤ (101/80:ℚ)*(4287*(k:ℚ))*density S := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        Mertens.euler_lower (k:=4287*k) (by omega)
    unfold M
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) x)]
  exact lifted_rate hk hlow hj hM hmass h₁ h₂ h₃
    (lifted_charge seg htop hu hi hpow) hden

/-- At fixed count, the largest admissible factor exponent is obtained
by taking the largest affordable j and setting i/b = 100(4287+j)/1000001. -/
theorem high_segment_P2 (i b j c : ℕ) (hcut : HighCut i b j)
    (hpay : 3789000+1141*j*c ≤ 203220*c)
    {n a x : ℕ} (ht : 10000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    x ≤ c*Nat.log 2 n*(shortGood n a x i b).card := by
  have he := high_rate i b j hcut ht ha hb hx
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3789000 by decide)
  rw [Nat.sub_mul] at he
  linarith only [Nat.mul_le_mul_right x hpay,Nat.mul_le_mul_left c (Nat.sub_le_iff_le_add.mp he)]

/-- Retain the high roughness floor while excluding all central
divisors for the radius corresponding to the chosen width. -/
theorem high_separated_P2 (i b j c K : ℕ) (hcut : HighCut i b j) (hk : Strip.Allowed K)
    (hpay : 3789000*K + 1141*j*c*K + 178083000*c ≤ 203220*c*K)
    {n a x : ℕ} (ht : 10000000000 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    x ≤ c*Nat.log 2 n*(Strip.retain n x (shortGood n a x i b) K).card := by
  let S := shortGood n a x i b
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
    have hcube : n < m.minFac^3 := by
      apply (Nat.pow_lt_pow_iff_left hcut.1.ne').mp
      rw [←pow_mul]
      exact hp.trans_le (Nat.pow_le_pow_right (Nat.minFac_pos m) hcut.2.1)
    apply hcube.not_ge
    refine (Nat.pow_le_pow_left hu 3).trans (le_trans ?_ (Nat.pow_log_le_self 2 hn.ne'))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlo : (203220-1141*j)*x ≤ 3789000*Nat.log 2 n*S.card := high_rate i b j hcut ht ha hb hx
  have hhi := Strip.retain_loss hn ht hx (by omega) hk S hs
  rw [Nat.mul_sub] at hhi
  rw [Nat.sub_mul] at hlo
  have hk' : 0 < K := lt_of_lt_of_le (by decide : 0 < 10000) hk.1
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3789000*K by positivity)
  linarith only [Nat.mul_le_mul_right x hpay,
    Nat.mul_le_mul_left (c*K) (Nat.sub_le_iff_le_add.mp hlo),
    Nat.mul_le_mul_left (3789000*c) (Nat.sub_le_iff_le_add.mp hhi)]

end Legendre.Two
