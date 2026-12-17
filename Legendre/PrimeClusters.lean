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
interval contains at least n/(4800 p floor(log₂ n)) primes. -/
def clusterDivisors (n : ℕ) :=
  (Ioc 1 n).filter (fun p => p.Prime ∧ n^13 < p^30 ∧ Strip.radius n (2*n)*p ≤ n ∧
    n ≤ 4800 * Nat.log 2 n * p * (quotientPrimes n p).card)

private def sparse (n : ℕ) :=
  (Ioc 1 n).filter (fun p => p.Prime ∧ n^13 < p^30 ∧
    4800 * Nat.log 2 n * p * (quotientPrimes n p).card < n)

private theorem sparse_bound {n : ℕ} (ht : effective ≤ Nat.log 2 n) :
    3600 * Nat.log 2 n * (∑ p ∈ sparse n, (quotientPrimes n p).card) ≤ n := by
  let t := Nat.log 2 n
  let l := 13*t/30
  have ht' : 1000 ≤ t := le_trans (by decide) ht
  have hl : 0 < l := by unfold l;omega
  have hn := (Nat.log_pos_iff.mp (by omega : 0 < Nat.log 2 n)).1
  have hn₀ : 0 < n := by omega
  have hp (p : ℕ) (h : p ∈ sparse n) : p.Prime ∧ 2^l < p ∧ p ≤ 2^(t+1) := by
    obtain ⟨hi,hp,hlarge,_⟩ := mem_filter.mp h
    refine ⟨hp,?_,(mem_Ioc.mp hi).2.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le⟩
    apply (Nat.pow_lt_pow_iff_left (by decide : 30 ≠ 0)).mp
    refine lt_of_le_of_lt (le_trans ?_ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn₀.ne') 13))
      hlarge
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold l t;omega)
  have hmass : (∑ p ∈ sparse n, 1/(p:ℚ)) ≤ 4/3 := by
    refine (FactorShell.reciprocal hl (by unfold l;omega) hp).trans ?_
    rw [div_le_iff₀ (by exact_mod_cast hl : 0 < (l:ℚ))]
    have hh : 3*(t+1-l+2) ≤ 4*l := by unfold l;omega
    have hh' : 3*((t+1-l+2:ℕ):ℚ) ≤ 4*l := by exact_mod_cast hh
    linarith only [hh']
  have hs : (4800:ℚ)*t*(∑ p ∈ sparse n, ((quotientPrimes n p).card:ℚ)) ≤
      n*(∑ p ∈ sparse n, 1/(p:ℚ)) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun p h => ?_
    obtain ⟨_,hp,_,hsize⟩ := mem_filter.mp h
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast hp.pos : 0 < (p:ℚ))]
    have he : 4800*t*(quotientPrimes n p).card*p ≤ n := by
      rw [mul_right_comm]
      exact hsize.le
    exact_mod_cast he
  have hc : (3600:ℚ)*t*(∑ p ∈ sparse n, ((quotientPrimes n p).card:ℚ)) ≤ n := by
    linarith only [hs,mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α:=ℚ) n)]
  exact_mod_cast hc

private theorem cluster_count (n : ℕ) (ht : effective ≤ Nat.log 2 n)
    (hfew : 1800 * Nat.log 2 n * ((Ioo (n^2) ((n+1)^2)).filter Nat.Prime).card < n) :
    n^13 < (39600*(clusterDivisors n).card)^30 := by
  let t := Nat.log 2 n
  let X := (Ioo (n^2) ((n+1)^2)).filter Nat.Prime
  let A := highFloor n 13 30
  let R := clusterDivisors n
  let D := A.filter (fun m => m.minFac ∈ R)
  let F (p : ℕ) := (quotientPrimes n p).image (fun q => p*q)
  have hn := (Nat.log_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < effective) ht)).1
  have hn₀ : 0 < n := by omega
  have hc : 0 < Strip.radius n (2*n) := by unfold Strip.radius; positivity
  have hcov : A ⊆ X ∪ D ∪ (sparse n).biUnion F := by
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
    rcases le_or_gt n (4800*t*m.minFac*(quotientPrimes n m.minFac).card) with h|h
    · have hp' : m.minFac ∈ R := mem_filter.mpr ⟨hpi,hp,hr,hsmall,h⟩
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,hp'⟩))
    · have hs : m.minFac ∈ sparse n := mem_filter.mpr ⟨hpi,hp,hr,h⟩
      have hq' : q ∈ quotientPrimes n m.minFac := by
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp.pos).mpr ?_,
          (Nat.le_div_iff_mul_le hp.pos).mpr ?_⟩,hq⟩
        · rwa [mul_comm,he]
        · rw [mul_comm,he]
          rw [show (n+1)^2=n^2+2*n+1 by ring] at hu
          omega
      exact mem_union_right _ (mem_biUnion.mpr ⟨m.minFac,hs,mem_image.mpr ⟨q,hq',he⟩⟩)
  have hcard : A.card ≤ X.card + D.card + ∑ p ∈ sparse n, (quotientPrimes n p).card :=
    (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _)
      (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))))
  have hbase : 2*n ≤ 1800*t*A.card :=
    (high_coprime_P2 13 30 47 1800 (by decide) (by decide) n ht).1
  have hd : n ≤ 3600*t*D.card := by
    change 1800*t*X.card < n at hfew
    have hs := sparse_bound ht
    unfold t at *
    linarith only [hfew,hbase,hs,Nat.mul_le_mul_left (3600*Nat.log 2 n) hcard]
  obtain ⟨B,hB,hcop,hsize⟩ := packet_of_count ht (a:=13) (b:=30) (d:=1) (c:=3600)
    (by decide) (by decide) (by decide) (A:=D) (filter_subset _ _) (by rwa [one_mul])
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
  exact hsize.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left 39600 hBR) 30)

private theorem geometry {n : ℕ} (ht : effective ≤ Nat.log 2 n)
    (p : ℕ) (hp : p ∈ clusterDivisors n) :
    let h := n/p
    let x := n^2/p
    Strip.radius n (2*n) ≤ h ∧ h^47 < x^17 ∧
      (n^2+2*n)/p ≤ x+3*h ∧ h ≤ 4800*Nat.log 2 n*(quotientPrimes n p).card := by
  intro h x
  obtain ⟨_,hpr,hpow,hsmall,hcount⟩ := mem_filter.mp hp
  have hn := (Nat.log_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < effective) ht)).1
  have hn₀ : 0 < n := by omega
  have hc : 2 ≤ Strip.radius n (2*n) := by
    rw [Strip.full_radius hn₀]
    have := le_trans (by decide : 10000 ≤ effective) ht
    exact Nat.le_self_pow (by omega) _
  have hmin : Strip.radius n (2*n) ≤ h := (Nat.le_div_iff_mul_le hpr.pos).mpr hsmall
  have hh : 2 ≤ h := hc.trans hmin
  have hd : h*p ≤ n := Nat.div_mul_le_self n p
  refine ⟨hmin,?_,?_,?_⟩
  · have hl : h^30 < n^17 := by
      refine Nat.lt_of_mul_lt_mul_right (show h^30*n^13 < n^17*n^13 from ?_)
      refine (Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by omega : 0 < h))).trans_le ?_
      rw [←mul_pow,←pow_add]
      exact Nat.pow_le_pow_left hd 30
    have hx : n*h ≤ x := by
      apply (Nat.le_div_iff_mul_le hpr.pos).mpr
      rw [mul_assoc,sq]
      exact Nat.mul_le_mul_left n hd
    calc
      h^47 = h^30*h^17 := by rw [←pow_add]
      _ < n^17*h^17 := Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos (by omega))
      _ = (n*h)^17 := (mul_pow n h _).symm
      _ ≤ x^17 := Nat.pow_le_pow_left hx _
  · have h₁ : n < h*p+p := Nat.lt_div_mul_add hpr.pos
    have h₂ : n^2 < x*p+p := Nat.lt_div_mul_add hpr.pos
    refine le_trans (b:=x+2*h+2) (Nat.le_of_lt_succ ?_) (by omega)
    refine Nat.lt_of_mul_lt_mul_right
      (show (n^2+2*n)/p*p < (x+2*h+2+1)*p from ?_)
    linarith only [h₁,h₂,Nat.div_mul_le_self (n^2+2*n) p]
  · apply Nat.le_of_mul_le_mul_right _ hpr.pos
    rw [mul_right_comm]
    exact hd.trans hcount

private theorem separated_quotients {n : ℕ} (ht : effective ≤ Nat.log 2 n)
    (p : ℕ) (hp : p ∈ clusterDivisors n) (r : ℕ) (hr : r ∈ clusterDivisors n) (hpr : p < r) :
    let C := Strip.radius n (2*n)
    (n^2+2*n)/r + C*(C-2) ≤ n^2/p := by
  intro C
  have hn := (Nat.log_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < effective) ht)).1
  have hc : 2 ≤ C := by
    unfold C
    rw [Strip.full_radius (by omega)]
    have := le_trans (by decide : 10000 ≤ effective) ht
    exact Nat.le_self_pow (by omega) _
  let y := (n^2+2*n)/r
  obtain ⟨_,hp',_,hpc,_⟩ := mem_filter.mp hp
  obtain ⟨_,hr',_,hrc,_⟩ := mem_filter.mp hr
  change C*p ≤ n at hpc
  change C*r ≤ n at hrc
  have hy : C*n ≤ y := by
    apply (Nat.le_div_iff_mul_le hr'.pos).mpr
    linarith only [Nat.mul_le_mul_right n hrc,Nat.zero_le n]
  have hb : C*(C-2)*p + 2*n ≤ C*n := by
    linarith only [Nat.mul_le_mul_left (C-2) hpc,
      congrArg (· * n) (Nat.sub_add_cancel hc)]
  apply (Nat.le_div_iff_mul_le hp'.pos).mpr
  change (y+C*(C-2))*p ≤ n^2
  have hh : y*r ≤ n^2+2*n := Nat.div_mul_le_self _ _
  linarith only [Nat.mul_le_mul_left y (show p+1 ≤ r from hpr),hb,hy,hh]

/-- Every sufficiently large index has many primes in its square
window, or many disjoint prime-rich quotient intervals. The length
scale h in each of the latter is strictly less than x^(17/47), where
x is the left endpoint. This does not assert which alternative holds. -/
theorem prime_or_clusters (n : ℕ) (ht : effective ≤ Nat.log 2 n) :
    let t := Nat.log 2 n
    let C := Strip.radius n (2*n)
    let P := clusterDivisors n
    n ≤ 1800*t*((Ioo (n^2) ((n+1)^2)).filter Nat.Prime).card ∨
      n^13 < (39600*P.card)^30 ∧
      (∀ p ∈ P, let h := n/p; let x := n^2/p
        C ≤ h ∧ h^47 < x^17 ∧ (n^2+2*n)/p ≤ x+3*h ∧
          h ≤ 4800*t*(quotientPrimes n p).card) ∧
      ∀ p ∈ P, ∀ r ∈ P, p < r → (n^2+2*n)/r + C*(C-2) ≤ n^2/p := by
  intro t C P
  exact or_iff_not_imp_left.mpr fun h =>
    ⟨cluster_count n ht (lt_of_not_ge h),geometry ht,separated_quotients ht⟩

end Legendre.Two
