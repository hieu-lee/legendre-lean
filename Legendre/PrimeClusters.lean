import Legendre.Coprime

/-!
# Prime clusters in disjoint quotient intervals

If the original window has few primes, decompose its rough squarefree
two-almost-primes by their smaller prime p. A reciprocal-sum estimate
makes the sparse quotient intervals too small to cover many labels.
A coprime selection then supplies many *distinct* rich intervals.
The central-divisor exclusion forces gaps between these intervals.
-/

open Finset
namespace Legendre.Two

/-- Primes q for which p q lies between the two squares. -/
def quotientPrimes (n p : ℕ) :=
  (Ioc (n^2/p) ((n^2+2*n)/p)).filter Nat.Prime

/-- A large prime divisor p below the excluded strip whose quotient
interval contains at least n/(2 c p floor(log₂ n)) primes. -/
def clusterDivisors (n i b c K : ℕ) :=
  (Ioc 1 n).filter (fun p => p.Prime ∧ n^i < p^b ∧ Strip.radius n (2*n) K*p ≤ n ∧
    n ≤ 2*c * Nat.log 2 n * p * (quotientPrimes n p).card)

private def sparse (n i b c : ℕ) :=
  (Ioc 1 n).filter (fun p => p.Prime ∧ n^i < p^b ∧
    2*c * Nat.log 2 n * p * (quotientPrimes n p).card < n)

private theorem third {l u : ℕ} {S : Finset ℕ}
    (hlu : l ≤ u) (hs : 3*(u+2) ≤ 4*l)
    (hp : ∀ p ∈ S, p.Prime ∧ 2^l < p ∧ p ≤ 2^u) :
    (∑ p ∈ S, 1/(p:ℚ)) ≤ 1/3 := by
  have hl : 0 < l := by omega
  refine (FactorShell.reciprocal hl hlu hp).trans ?_
  rw [div_le_iff₀ (by exact_mod_cast hl : 0 < (l:ℚ))]
  have hh : 3*((u-l+2:ℕ):ℚ) ≤ l := by exact_mod_cast (show 3*(u-l+2) ≤ l by omega)
  linarith only [hh]

private theorem sparse_bound {n i b c : ℕ} (ht : effective ≤ Nat.log 2 n)
    (hb : 0 < b) (hexp : 13*b ≤ 30*i) :
    2*c * Nat.log 2 n * (∑ p ∈ sparse n i b c, (quotientPrimes n p).card) ≤ n := by
  let t := Nat.log 2 n
  let l := 13*t/30
  have ht' : 1000 ≤ t := le_trans (by decide) ht
  have hl : 0 < l := by unfold l;omega
  have hn := (Nat.log_pos_iff.mp (by omega : 0 < Nat.log 2 n)).1
  have hn₀ : 0 < n := by omega
  have hp (p : ℕ) (h : p ∈ sparse n i b c) : p.Prime ∧ 2^l < p ∧ p ≤ 2^(t+1) := by
    obtain ⟨hi,hp,hlarge,_⟩ := mem_filter.mp h
    refine ⟨hp,?_,(mem_Ioc.mp hi).2.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le⟩
    apply (Nat.pow_lt_pow_iff_left hb.ne').mp
    refine lt_of_le_of_lt (le_trans ?_ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn₀.ne') i))
      hlarge
    rw [←pow_mul,←pow_mul]
    refine Nat.pow_le_pow_right (by decide) ?_
    have hlt : 30*l ≤ 13*t := by unfold l;omega
    unfold t at *
    linarith only [Nat.mul_le_mul_right b hlt,Nat.mul_le_mul_left (Nat.log 2 n) hexp]
  have hmass : (∑ p ∈ sparse n i b c, 1/(p:ℚ)) ≤ 1 := by
    let r := 57*t/100
    let s := 151*t/200
    let S := sparse n i b c
    let T := S.filter (· ≤ 2^s)
    have h₁ : (∑ p ∈ T.filter (· ≤ 2^r), 1/(p:ℚ)) ≤ 1/3 := by
      refine third (l:=l) (u:=r) (by unfold l r;omega) (by unfold l r;omega) ?_
      intro p h
      obtain ⟨h,hpr⟩ := mem_filter.mp h
      obtain ⟨hpp,hpl,_⟩ := hp p (mem_filter.mp h).1
      exact ⟨hpp,hpl,hpr⟩
    have h₂ : (∑ p ∈ T.filter (fun p => ¬p ≤ 2^r), 1/(p:ℚ)) ≤ 1/3 := by
      refine third (l:=r) (u:=s) (by unfold r s;omega) (by unfold r s;omega) ?_
      intro p h
      obtain ⟨h,hpr⟩ := mem_filter.mp h
      obtain ⟨h,hps⟩ := mem_filter.mp h
      exact ⟨(hp p h).1,lt_of_not_ge hpr,hps⟩
    have h₃ : (∑ p ∈ S.filter (fun p => ¬p ≤ 2^s), 1/(p:ℚ)) ≤ 1/3 := by
      refine third (l:=s) (u:=t+1) (by unfold s;omega) (by unfold s;omega) ?_
      intro p h
      obtain ⟨h,hps⟩ := mem_filter.mp h
      exact ⟨(hp p h).1,lt_of_not_ge hps,(hp p h).2.2⟩
    have htotal := sum_filter_add_sum_filter_not S (· ≤ 2^s) (fun p => 1/(p:ℚ))
    have hpart := sum_filter_add_sum_filter_not T (· ≤ 2^r) (fun p => 1/(p:ℚ))
    linarith only [h₁,h₂,h₃,htotal,hpart]
  have hs : (2:ℚ)*c*t*(∑ p ∈ sparse n i b c, ((quotientPrimes n p).card:ℚ)) ≤
      n*(∑ p ∈ sparse n i b c, 1/(p:ℚ)) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun p h => ?_
    obtain ⟨_,hp,_,hsize⟩ := mem_filter.mp h
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast hp.pos : 0 < (p:ℚ))]
    have he : 2*c*t*(quotientPrimes n p).card*p ≤ n := by
      rw [mul_right_comm]
      exact hsize.le
    exact_mod_cast he
  have hc : (2:ℚ)*c*t*(∑ p ∈ sparse n i b c, ((quotientPrimes n p).card:ℚ)) ≤ n := by
    linarith only [hs,mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α:=ℚ) n)]
  exact_mod_cast hc

private theorem cluster_count {n i b j c K : ℕ} (ht : effective ≤ Nat.log 2 n)
    (hcut : HighCut i b j) (hexp : 13*b ≤ 30*i) (hk : Strip.Allowed K)
    (hpay : 3789000*K + 1141*j*c*K + 178083000*c ≤ 203220*c*K)
    (hfew : c * Nat.log 2 n * ((Ioo (n^2) ((n+1)^2)).filter Nat.Prime).card < n) :
    n^i < (22*c*(clusterDivisors n i b c K).card)^b := by
  let t := Nat.log 2 n
  let X := (Ioo (n^2) ((n+1)^2)).filter Nat.Prime
  let A := highFloor n i b K
  let R := clusterDivisors n i b c K
  let D := A.filter (fun m => m.minFac ∈ R)
  let F (p : ℕ) := (quotientPrimes n p).image (fun q => p*q)
  have hn := (Nat.log_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < effective) ht)).1
  have hn₀ : 0 < n := by omega
  have hc : 0 < Strip.radius n (2*n) K := by unfold Strip.radius; positivity
  have hcov : A ⊆ X ∪ D ∪ (sparse n i b c).biUnion F := by
    intro m hm
    obtain ⟨hg,hr⟩ := mem_filter.mp hm
    obtain ⟨hi,_⟩ := mem_filter.mp hg
    rcases split_label hn₀ hg with h|⟨q,hq,he,hsmall,_⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
    obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
    have hm' : 1 < m := (Nat.one_le_pow _ _ hn₀).trans_lt hl
    have hp := Nat.minFac_prime hm'.ne'
    have hpi : m.minFac ∈ Ioc 1 n :=
      mem_Ioc.mpr ⟨hp.one_lt,(Nat.le_mul_of_pos_left _ hc).trans hsmall⟩
    rcases le_or_gt n (2*c*t*m.minFac*(quotientPrimes n m.minFac).card) with h|h
    · have hp' : m.minFac ∈ R := mem_filter.mpr ⟨hpi,hp,hr,hsmall,h⟩
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,hp'⟩))
    · have hs : m.minFac ∈ sparse n i b c := mem_filter.mpr ⟨hpi,hp,hr,h⟩
      have hq' : q ∈ quotientPrimes n m.minFac := by
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp.pos).mpr ?_,
          (Nat.le_div_iff_mul_le hp.pos).mpr ?_⟩,hq⟩
        · rwa [mul_comm,he]
        · rw [mul_comm,he]
          rw [show (n+1)^2=n^2+2*n+1 by ring] at hu
          omega
      exact mem_union_right _ (mem_biUnion.mpr ⟨m.minFac,hs,mem_image.mpr ⟨q,hq',he⟩⟩)
  have hcard : A.card ≤ X.card + D.card + ∑ p ∈ sparse n i b c, (quotientPrimes n p).card :=
    (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _)
      (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))))
  have hu : 200*i ≤ 89*b := by
    linarith only [hcut.2.2.2,Nat.mul_le_mul_right b hcut.2.2.1,Nat.zero_le b]
  have hb : 0 < b := by have := hcut.1; omega
  have hbase : 2*n ≤ c*t*A.card := (high_coprime_P2 i b j c K hcut hk hpay n ht).1
  have hd : n ≤ 2*c*t*D.card := by
    change c*t*X.card < n at hfew
    have hs := sparse_bound (c:=c) ht hb hexp
    unfold t at *
    linarith only [hfew,hbase,hs,Nat.mul_le_mul_left (2*c*Nat.log 2 n) hcard]
  obtain ⟨B,hB,hcop,hsize⟩ := packet_of_count ht hk (a:=i) (b:=b) (d:=1) (c:=2*c)
    hcut.1 hu (by decide) (A:=D) (filter_subset _ _) (by rwa [one_mul])
  have hBR : B.card ≤ R.card := by
    refine card_le_card_of_injOn Nat.minFac (fun m hm => (mem_filter.mp (hB hm)).2) ?_
    intro m hm w hw h
    by_contra hne
    have hdm := Nat.minFac_dvd m
    have hdw : m.minFac ∣ w := h.symm ▸ Nat.minFac_dvd w
    have hg : m.gcd w = 1 := hcop hm hw hne
    have hdiv := Nat.dvd_gcd hdm hdw
    rw [hg] at hdiv
    have hi := (mem_filter.mp (mem_filter.mp (mem_filter.mp (hB hm)).1).1).1
    have hm' : 1 < m := (Nat.one_le_pow _ _ hn₀).trans_lt (mem_Ioo.mp hi).1
    exact (Nat.minFac_prime hm'.ne').ne_one (Nat.dvd_one.mp hdiv)
  rw [one_pow,one_mul] at hsize
  rw [show 11*(2*c)=22*c by ring] at hsize
  exact hsize.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hBR) b)

private theorem geometry {n i b c K : ℕ} (ht : effective ≤ Nat.log 2 n)
    (hk : Strip.Allowed K) (hib : i ≤ b)
    (p : ℕ) (hp : p ∈ clusterDivisors n i b c K) :
    let h := n/p
    let x := n^2/p
    Strip.radius n (2*n) K ≤ h ∧ h^(2*b-i) < x^(b-i) ∧
      (n^2+2*n)/p ≤ x+2*h+2 ∧ h ≤ 2*c*Nat.log 2 n*(quotientPrimes n p).card := by
  intro h x
  obtain ⟨_,hpr,hpow,hsmall,hcount⟩ := mem_filter.mp hp
  have hc := Strip.radius_two ht hk
  have hmin : Strip.radius n (2*n) K ≤ h := (Nat.le_div_iff_mul_le hpr.pos).mpr hsmall
  have hh : 2 ≤ h := hc.trans hmin
  have hd : h*p ≤ n := Nat.div_mul_le_self n p
  refine ⟨hmin,?_,?_,?_⟩
  · have hl : h^b < n^(b-i) := by
      refine Nat.lt_of_mul_lt_mul_right (show h^b*n^i < n^(b-i)*n^i from ?_)
      refine (Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by omega : 0 < h))).trans_le ?_
      rw [←mul_pow,←pow_add,Nat.sub_add_cancel hib]
      exact Nat.pow_le_pow_left hd b
    have hx : n*h ≤ x := by
      apply (Nat.le_div_iff_mul_le hpr.pos).mpr
      rw [mul_assoc,sq]
      exact Nat.mul_le_mul_left n hd
    calc
      h^(2*b-i) = h^b*h^(b-i) := by rw [←pow_add,show 2*b-i=b+(b-i) by omega]
      _ < n^(b-i)*h^(b-i) := Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos (by omega))
      _ = (n*h)^(b-i) := (mul_pow n h _).symm
      _ ≤ x^(b-i) := Nat.pow_le_pow_left hx _
  · have h₁ : n < h*p+p := Nat.lt_div_mul_add hpr.pos
    have h₂ : n^2 < x*p+p := Nat.lt_div_mul_add hpr.pos
    apply Nat.le_of_lt_succ
    refine Nat.lt_of_mul_lt_mul_right
      (show (n^2+2*n)/p*p < (x+2*h+2+1)*p from ?_)
    linarith only [h₁,h₂,Nat.div_mul_le_self (n^2+2*n) p]
  · apply Nat.le_of_mul_le_mul_right _ hpr.pos
    rw [mul_right_comm]
    exact hd.trans hcount

private theorem separated_quotients {n i b c K : ℕ} (ht : effective ≤ Nat.log 2 n)
    (hk : Strip.Allowed K) (hbi : b ≤ 3*i)
    (p : ℕ) (hp : p ∈ clusterDivisors n i b c K)
    (r : ℕ) (hr : r ∈ clusterDivisors n i b c K) (hpr : p < r) :
    let C := Strip.radius n (2*n) K
    (n^2+2*n)/r + 2*C*(C-1) ≤ n^2/p := by
  intro C
  have hc : 2 ≤ C := Strip.radius_two ht hk
  let y := (n^2+2*n)/r
  obtain ⟨_,hp',hlarge,hpc,_⟩ := mem_filter.mp hp
  obtain ⟨_,hr',_,hrc,_⟩ := mem_filter.mp hr
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h,effective] at ht)
    have h8 : 2^3 ≤ n := Nat.pow_le_of_le_log hn0.ne' (le_trans (by decide) ht)
    apply hlarge.not_ge
    refine (Nat.pow_le_pow_right (by decide) hbi).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left h8 _
  have hsep : p+2 ≤ r := by
    obtain ⟨k,hk⟩ := hp'.odd_of_ne_two hp2
    obtain ⟨l,hl⟩ := hr'.odd_of_ne_two (by have := hp'.two_le; omega)
    omega
  change C*p ≤ n at hpc
  change C*r ≤ n at hrc
  have hy : C*n ≤ y := by
    apply (Nat.le_div_iff_mul_le hr'.pos).mpr
    linarith only [Nat.mul_le_mul_right n hrc,Nat.zero_le n]
  have hb : 2*C*(C-1)*p + 2*n ≤ 2*C*n := by
    linarith only [Nat.mul_le_mul_left (C-1) hpc,
      congrArg (· * n) (Nat.sub_add_cancel (by omega : 1 ≤ C))]
  apply (Nat.le_div_iff_mul_le hp'.pos).mpr
  change (y+2*C*(C-1))*p ≤ n^2
  have hh : y*r ≤ n^2+2*n := Nat.div_mul_le_self _ _
  linarith only [Nat.mul_le_mul_left y hsep,hb,hy,hh]

/-- Every sufficiently large index has many primes in its square
window, or many disjoint prime-rich quotient intervals. Raising the
least-factor exponent i/b increases the guaranteed number of intervals
at fixed c and decreases the exponent (b-i)/(2b-i) controlling h. -/
theorem prime_or_clusters (i b j c K : ℕ) (hcut : HighCut i b j)
    (hexp : 13*b ≤ 30*i) (hk : Strip.Allowed K)
    (hpay : 3789000*K + 1141*j*c*K + 178083000*c ≤ 203220*c*K)
    (n : ℕ) (ht : effective ≤ Nat.log 2 n) :
    let t := Nat.log 2 n
    let C := Strip.radius n (2*n) K
    let P := clusterDivisors n i b c K
    n ≤ c*t*((Ioo (n^2) ((n+1)^2)).filter Nat.Prime).card ∨
      n^i < (22*c*P.card)^b ∧
      (∀ p ∈ P, let h := n/p; let x := n^2/p
        C ≤ h ∧ h^(2*b-i) < x^(b-i) ∧ (n^2+2*n)/p ≤ x+2*h+2 ∧
          h ≤ 2*c*t*(quotientPrimes n p).card) ∧
      ∀ p ∈ P, ∀ r ∈ P, p < r → (n^2+2*n)/r + 2*C*(C-1) ≤ n^2/p := by
  intro t C P
  have hib : i ≤ b := by
    linarith only [hcut.2.2.2,Nat.mul_le_mul_right b hcut.2.2.1,Nat.zero_le b]
  exact or_iff_not_imp_left.mpr fun h =>
    ⟨cluster_count ht hcut hexp hk hpay (lt_of_not_ge h),geometry ht hk hib,
      separated_quotients ht hk hcut.2.1⟩

end Legendre.Two
