import Legendre.PrimeWindows.PopularTariff

/-! If the original square slice is prime-poor, genuinely prime-rich
cofactor intervals are forced at a definite harmonic mass of distinct
smaller prime factors. -/
namespace Legendre.Atlas.R126
open Finset LinearSieve Rough WeightedLabels PrimeTransfer.Graded
open scoped Classical
variable {k n a x : ℕ}

def hits (a x p : ℕ) : ℚ := (Switch.cofactors a x p).card

def popular (k n a x : ℕ) (level : ℚ) : Finset ℕ :=
  (Switch.smalls k).filter (fun p => level*x ≤ p*(Nat.log 2 n:ℚ)*hits a x p)

theorem low_bill (b : Band k n a x) {level : ℚ} (hz : 0≤level) :
    let t := (Nat.log 2 n:ℚ)
    let L := Switch.smalls k \ popular k n a x level
    t*debt a x k L ≤ (1046/1000)*level*x := by
  intro t L
  have H (p : ℕ) (hp : p∈L) :
      t*(Switch.price k p*hits a x p) ≤ (level*x)*(Switch.price k p*reci p) := by
    obtain ⟨sm,no⟩ := mem_sdiff.mp hp
    have pr := (mem_filter.mp sm).2
    have pp : (0:ℚ)<p := by exact_mod_cast pr.pos
    have missed : (p:ℚ)*t*hits a x p ≤ level*x :=
      le_of_lt (lt_of_not_ge (fun h => no (mem_filter.mpr ⟨sm,h⟩)))
    have div : t*hits a x p ≤ level*x/p := (le_div_iff₀ pp).mpr (by linarith only [missed])
    have prod := mul_le_mul_of_nonneg_left div (Switch.price_pos k p).le
    calc
      _ = Switch.price k p*(t*hits a x p) := by ring
      _ ≤ Switch.price k p*(level*x/p) := prod
      _ = _ := by unfold reci; ring
  have C := sum_le_sum H
  rw [←mul_sum,←mul_sum] at C
  have mono := sum_le_sum_of_subset_of_nonneg (show L⊆Switch.smalls k from sdiff_subset) (fun p _ _ =>
    mul_nonneg (Switch.price_pos k p).le (show 0 ≤ reci p by unfold reci; positivity))
  have tar := mul_le_mul_of_nonneg_left (mono.trans (toll_mass b.large)) (mul_nonneg hz (Nat.cast_nonneg (α:=ℚ) x))
  change t*debt a x k L ≤ level*x*(∑ p∈L, Switch.price k p*reci p) at C
  exact C.trans (tar.trans_eq (by ring))

/-- Uniform cofactor profile. The threshold may be chosen after prescribing
the square slice: mass from all small primes with sparse genuine-prime
cofactors is removed *together*. -/
theorem popular_front (b : Band k n a x) {level : ℚ} (hz : 0≤level) :
    (8685/100000)*(x:ℚ) ≤
      (12999/10000)*(Nat.log 2 n:ℚ)*(((Ioc a (a+x)).filter Nat.Prime).card:ℚ) +
      (1046/1000)*level*x + (968/100)*x*(∑ p∈popular k n a x level,reci p) := by
  let P := popular k n a x level
  let t : ℚ := Nat.log 2 n
  let M := (x:ℚ)*density (through (2^(1801*k)))
  let E := (x:ℚ)/t^5
  let A := (((Ioc a (a+x)).filter Nat.Prime).card:ℚ)
  have t0 : 0<t := by dsimp [t]; exact_mod_cast (show 0<Nat.log 2 n by have := b.high; omega)
  have pop : P ⊆ Switch.smalls k := filter_subset ..
  have parts : debt a x k (Switch.smalls k \ P)+debt a x k P = debt a x k (Switch.smalls k) :=
    sum_sdiff pop
  have whole := mul_le_mul_of_nonneg_left (signed_positive b) t0.le
  change t*(202/10000*M) ≤ t*(12999/10000*A+debt a x k (Switch.smalls k)) at whole
  rw [←parts] at whole
  have C := split_cap b pop
  have D := low_bill b hz
  change t*debt a x k (Switch.smalls k \ P) ≤ 1046/1000*level*x at D
  change t*debt a x k P ≤ 968/100*x*(∑ p∈P,reci p)+11/10*E*t at C
  have S := scale_down b
  change 43/10*x ≤ t*M at S
  have err : 11/10*E*t ≤ (1/100000)*(x:ℚ) := by
    have T : (100:ℚ) ≤ t := by dsimp [t]; exact_mod_cast (show 100≤Nat.log 2 n by have := b.high; omega)
    have T4 : (100:ℚ)^4 ≤ t^4 := pow_le_pow_left₀ (by norm_num) T _
    have fee : (11/10:ℚ)/t^4 ≤ 1/100000 := by
      rw [div_le_iff₀ (by positivity)]
      norm_num at T4
      linarith only [T4]
    have use := mul_le_mul_of_nonneg_right fee (Nat.cast_nonneg (α:=ℚ) x)
    refine le_trans (le_of_eq ?_) use
    dsimp only [E]
    field_simp
  change _ ≤ 12999/10000*t*A+1046/1000*level*x+968/100*x*(∑ p∈P,reci p)
  linarith only [whole,S,C,D,err]

/-- At least x/(100t) actual primes in place, or harmonic mass >1/153 of
actual small prime factors whose cofactor interval contains at least x/(100pt)
actual primes. All those large cofactor primes exceed n^(11/10). -/
theorem prime_or_popular (b : Band k n a x) :
    (x:ℚ)/(100*(Nat.log 2 n:ℚ)) ≤ (((Ioc a (a+x)).filter Nat.Prime).card:ℚ) ∨
    1/153 < ∑ p∈popular k n a x (1/100),reci p := by
  by_cases small : (∑ p∈popular k n a x (1/100),reci p) ≤ 1/153
  · left
    have ht : (0:ℚ)<Nat.log 2 n := by exact_mod_cast (show 0<Nat.log 2 n by have := b.high; omega)
    have x0 : (0:ℚ) < x := by exact_mod_cast (show 0<x from b.seg.pos.trans_le b.width)
    have H := popular_front b (by norm_num : (0:ℚ)≤1/100)
    have C := mul_le_mul_of_nonneg_left small (show 0≤(968/100)*(x:ℚ) by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith only [H,C,x0]
  · exact Or.inr (lt_of_not_ge small)

end Legendre.Atlas.R126
