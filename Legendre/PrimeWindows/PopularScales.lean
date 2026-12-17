import Legendre.PrimeWindows.PopularWindows

/-! Scale structure of the real cofactor primes forced by a prime-poor
square window, with explicit densities at both nodes. -/
namespace Legendre.Atlas.R126
open Finset LinearSieve Rough WeightedLabels PrimeTransfer.Graded
open scoped Classical
variable {k n a x j : ℕ}

def decade (p : ℕ) := Nat.log 2 (p-1)
def cohort (k n a x j : ℕ) := (popular k n a x (1/100)).filter (decade · =j)
def filled (k n a x : ℕ) := (range (Nat.log 2 n)).filter
  (fun j => (1:ℚ) ≤ 400*(Nat.log 2 n:ℚ)*(∑ p∈cohort k n a x j,reci p))

theorem cohort_geo (b : Band k n a x) {p : ℕ} (h : p∈cohort k n a x j) :
    p.Prime ∧ 2^j<p ∧ p≤2^(j+1) ∧ 1801*k≤j ∧ j<Nat.log 2 n ∧
    (x:ℚ) ≤ 100*p*(Nat.log 2 n:ℚ)*hits a x p := by
  obtain ⟨hpop,hj⟩ := mem_filter.mp h
  obtain ⟨sm,thresh⟩ := mem_filter.mp hpop
  obtain ⟨ab,pP⟩ := mem_filter.mp sm
  obtain ⟨bot,top⟩ := mem_Ioc.mp ab
  have pm : 0<p-1 := by have := pP.two_le; omega
  have botj := Nat.pow_log_le_self 2 pm.ne'
  have topj := Nat.lt_pow_succ_log_self (by decide : 1<2) (p-1)
  change Nat.log 2 (p-1)=j at hj
  rw [hj] at botj topj
  have base : 1801*k ≤ j := hj ▸ Nat.le_log_of_pow_le (by decide : 1<2) (show 2^(1801*k)≤p-1 by omega)
  have lim : j<9000*k := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (by omega)
  have high := b.high
  have grid := b.grid
  refine ⟨pP,by omega,by omega,base,by omega,?_⟩
  change (1/100:ℚ)*x ≤ p*(Nat.log 2 n:ℚ)*hits a x p at thresh
  linarith only [thresh]

theorem cohort_capacity (b : Band k n a x) (j : ℕ) :
    (Nat.log 2 n:ℚ)*(∑ p∈cohort k n a x j,reci p) ≤ 17 := by
  let G := cohort k n a x j
  rcases G.eq_empty_or_nonempty with h|h
  · change (Nat.log 2 n:ℚ)*(∑ p∈G,reci p) ≤ 17
    simp [h]
  obtain ⟨p,hp⟩ := h
  have geom := cohort_geo b hp
  have j0 : 0<j := by have := b.pos; have := geom.2.2.2.1; omega
  have top := FactorShell.reciprocal j0 (Nat.le_succ j) (P:=G)
    (fun p h => ⟨(cohort_geo b h).1,(cohort_geo b h).2.1,(cohort_geo b h).2.2.1⟩)
  have jp : (0:ℚ)<j := by exact_mod_cast j0
  have one : ((j+1-j+2:ℕ):ℚ)=3 := by simp
  rw [one] at top
  have C := mul_le_mul_of_nonneg_left top (Nat.cast_nonneg (α:=ℚ) (Nat.log 2 n))
  change (Nat.log 2 n:ℚ)*(∑ p∈G,1/(p:ℚ)) ≤ _
  refine C.trans ?_
  rw [←mul_div_assoc,div_le_iff₀ jp]
  exact_mod_cast (show Nat.log 2 n*3 ≤ 17*j by
    have := geom.2.2.2.1; have := b.grid; have := b.large; omega)

theorem populated (b : Band k n a x) (hj : j∈filled k n a x) :
    2^j ≤ 400*Nat.log 2 n*(cohort k n a x j).card := by
  have charge := (mem_filter.mp hj).2
  have cap (p : ℕ) (hp : p∈cohort k n a x j) : (2:ℚ)^j*reci p ≤ 1 := by
    have geom := cohort_geo b hp
    dsimp [reci]
    rw [mul_one_div,div_le_iff₀ (by exact_mod_cast geom.1.pos : (0:ℚ)<p),one_mul]
    exact_mod_cast geom.2.1.le
  have H := sum_le_sum cap
  rw [←mul_sum,sum_const,nsmul_eq_mul,mul_one] at H
  have A := mul_le_mul_of_nonneg_left charge (show 0≤(2:ℚ)^j by positivity)
  have B := mul_le_mul_of_nonneg_left H (show 0≤400*(Nat.log 2 n:ℚ) by positivity)
  exact_mod_cast (show (2:ℚ)^j ≤ 400*(Nat.log 2 n:ℚ)*(cohort k n a x j).card by linarith only [A,B])

/-- Either plentiful actual primes in place, or >t/4300 distinct factor
octaves, each carrying ≥2^j/(400t) actual prime factors, with a genuine
prime-rich cofactor interval at *every* such factor in its cohort. -/
theorem prime_or_multiscale (b : Band k n a x) :
    x ≤ 100*Nat.log 2 n*((Ioc a (a+x)).filter Nat.Prime).card ∨
    Nat.log 2 n < 4300*(filled k n a x).card := by
  let t := Nat.log 2 n
  let G := popular k n a x (1/100)
  let C := filled k n a x
  let W := fun j => (t:ℚ)*(∑ p∈cohort k n a x j,reci p)
  have tp : 0<(t:ℚ) := by exact_mod_cast (show 0<t by dsimp [t]; have := b.high; omega)
  rcases prime_or_popular b with win|rich
  · left
    rw [div_le_iff₀ (by positivity : 0<100*(t:ℚ))] at win
    exact_mod_cast (show (x:ℚ) ≤ 100*t*(((Ioc a (a+x)).filter Nat.Prime).card:ℚ) by linarith only [win])
  right
  have full := sum_fiberwise_of_maps_to (s:=G) (t:=range t) (g:=decade)
    (fun p hp => mem_range.mpr (cohort_geo b (show p∈cohort k n a x (decade p) from mem_filter.mpr ⟨hp,rfl⟩)).2.2.2.2.1) reci
  have cover : (∑ j∈range t,W j) = t*(∑ p∈G,reci p) := by
    change (∑ j∈range t,(t:ℚ)*∑ p∈G.filter (decade · =j),reci p) = _
    rw [←mul_sum,full]
  have sub : C ⊆ range t := filter_subset ..
  have H : (∑ j∈range t \ C,W j)+(∑ j∈C,W j)=∑ j∈range t,W j := sum_sdiff sub
  have lite (j : ℕ) (hj : j∈range t \ C) : W j ≤ 1/400 := by
    obtain ⟨r,no⟩ := mem_sdiff.mp hj
    have z : ¬(1:ℚ) ≤ 400*(Nat.log 2 n:ℚ)*(∑ p∈cohort k n a x j,reci p) :=
      fun h => no (mem_filter.mpr ⟨r,h⟩)
    dsimp only [W,t]
    linarith only [lt_of_not_ge z]
  have lo := sum_le_sum lite
  rw [sum_const,nsmul_eq_mul] at lo
  have N : (((range t) \ C).card:ℚ) ≤ t := by exact_mod_cast ((card_le_card (sdiff_subset (s:=range t) (t:=C))).trans_eq (card_range t))
  have hi := sum_le_sum (s:=C) (fun j _ => cohort_capacity b j)
  change (∑ j∈C,W j) ≤ _ at hi
  rw [sum_const,nsmul_eq_mul] at hi
  change 1/153 < ∑ p∈G,reci p at rich
  have positive := mul_lt_mul_of_pos_left rich tp
  exact_mod_cast (show (t:ℚ)<4300*C.card by linarith only [cover,H,lo,hi,N,positive,Nat.cast_nonneg (α:=ℚ) C.card])

end Legendre.Atlas.R126
