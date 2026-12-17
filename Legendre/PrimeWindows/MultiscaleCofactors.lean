import Legendre.PrimeWindows.PopularScales

/-! A literal public statement of the joint prime/quotient-window theorem.
Every count appearing here counts actual primes, not sifted integers. -/
namespace Legendre
open Finset Atlas Atlas.R126

private theorem cofactor_intervals_ordered {k n a x p r : ℕ} (b : Atlas.Band k n a x)
    (sm : p∈Atlas.Switch.smalls k) (lt : p<r) : (a+x)/r ≤ a/p := by
  have P := (mem_filter.mp sm).2
  have two : 2≤(2:ℕ)^(1000*k) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=2) (by decide)
      (by have := b.pos; omega : 1≤1000*k)
  have hn := b.seg.low
  rw [add_zero] at hn
  have small : 2*p≤n := calc
    _ ≤ 2^(1000*k)*2^(9000*k) := Nat.mul_le_mul two (mem_Ioc.mp (mem_filter.mp sm).1).2
    _ = 2^(10000*k) := by rw [←pow_add]; congr 1; omega
    _ ≤ n := hn
  have wx : x≤2*n := by have := b.left; have := b.right; omega
  have room : x*p≤a := calc
    _ ≤ (2*n)*p := Nat.mul_le_mul_right p wx
    _ = n*(2*p) := by ring
    _ ≤ n*n := Nat.mul_le_mul_left n small
    _ ≤ a := by simpa [sq] using b.left
  have left : (a+x)*p ≤ a*r := calc
    _ = a*p+x*p := Nat.add_mul ..
    _ ≤ a*p+a := Nat.add_le_add_left room _
    _ = a*(p+1) := by ring
    _ ≤ a*r := Nat.mul_le_mul_left _ lt
  apply (Nat.le_div_iff_mul_le P.pos).mpr
  apply Nat.le_of_mul_le_mul_right _ (by have := P.pos; omega : 0<r)
  calc
    _ = ((a+x)/r*r)*p := by ring
    _ ≤ (a+x)*p := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ _ := left

/-- At every prescribed square slice at least as wide as n, either the slice
itself is rich in primes, or linearly many dyadic scales each carry a positive
density of prime p with prime-rich, pairwise disjoint quotient intervals.
The prime-rich alternative for the original square slice is not asserted
unconditionally on its own. -/
theorem primes_or_multiscale_cofactors {n a x : ℕ}
    (ht : 11000000000000 ≤ Nat.log 2 n) (ha : n^2≤a)
    (hb : a+x≤n^2+2*n) (hx : n≤x) :
    let t := Nat.log 2 n
    x ≤ 100*t*((Ioc a (a+x)).filter Nat.Prime).card ∨
    ∃ (J : Finset ℕ) (P : ℕ→Finset ℕ),
      t < 4300*J.card ∧
      (∀ j∈J, 2^j ≤ 400*t*(P j).card ∧
        ∀ p∈P j, p.Prime ∧ 2^j<p ∧ p≤2^(j+1) ∧ n^9<p^50 ∧ p^10<n^9 ∧
          x ≤ 100*p*t*((Ioc (a/p) ((a+x)/p)).filter Nat.Prime).card ∧
          ∀ q∈(Ioc (a/p) ((a+x)/p)).filter Nat.Prime,
            p<q ∧ n^11<q^10 ∧ a<p*q ∧ p*q≤a+x) ∧
      (∀ j∈J, ∀ i∈J, ∀ p∈P j, ∀ r∈P i, p<r → (a+x)/r ≤ a/p) := by
  intro t
  let k := t/10000
  have b : Atlas.Band k n a x := ⟨ht,rfl,ha,hb,hx⟩
  rcases prime_or_multiscale b with win|rich
  · exact Or.inl win
  right
  refine ⟨filled k n a x,cohort k n a x,rich,?_,?_⟩
  · intro j hj
    refine ⟨populated b hj,?_⟩
    intro p hp
    obtain ⟨pP,lo,up,_,_,charge⟩ := cohort_geo b hp
    have sm : p∈Atlas.Switch.smalls k := (mem_filter.mp (mem_filter.mp hp).1).1
    change (x:ℚ)≤100*p*(t:ℚ)*((Atlas.Switch.cofactors a x p).card:ℚ) at charge
    have count : x≤100*p*t*(Atlas.Switch.cofactors a x p).card := by exact_mod_cast charge
    have xp : 0<x := b.seg.pos.trans_le hx
    have pos : 0<(Atlas.Switch.cofactors a x p).card := by
      by_contra! h
      rw [show (Atlas.Switch.cofactors a x p).card=0 by omega,mul_zero] at count
      omega
    obtain ⟨q,hq⟩ := card_pos.mp pos
    obtain ⟨hold,cap,_,_⟩ := b.small_geometry sm ((Atlas.Switch.mem_cofactors pP.pos).mp hq).1
    refine ⟨pP,lo,up,hold,cap,count,?_⟩
    intro v hv
    have I := ((Atlas.Switch.mem_cofactors pP.pos).mp hv).1
    have geo := b.small_geometry sm I
    exact ⟨geo.2.2.2,geo.2.2.1,mem_Ioc.mp I⟩
  · intro j _ i _ p hp r _ comp
    exact cofactor_intervals_ordered b (mem_filter.mp (mem_filter.mp hp).1).1 comp

end Legendre
