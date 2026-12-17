import Legendre.Chebyshev

/-!
# A uniform count of prime-rich windows

The Chebyshev factorial ratio bounds the total prime mass of the block.
The quadratic sieve bounds what a single label can contribute, and small
primorial wheels cover the transition range. Low-mass labels are charged
only when they occur; high-mass labels do not also pay this baseline cost.
The large-scale argument weights two families of prefix bounds so that
windows at the expensive end of the band cannot carry too much total mass.
-/

namespace Legendre.Density

open Finset Nat

private lemma wheel6 {x n : ℕ} (hx : 25 ≤ x) (hn : n ∈ Ico x (2 * x)) :
    3 * (windowPrimes n).card ≤ 4 * (x + 1) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hw := window_wheel (n := n) (by decide : 0 < 6) (by nlinarith)
  rw [show (6 : ℕ).totient = 2 by decide] at hw
  omega

private lemma wheel30 {x n : ℕ} (hx : 128 ≤ x) (hn : n ∈ Ico x (2 * x)) :
    15 * (windowPrimes n).card ≤ 16 * x + 120 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hw := window_wheel (n := n) (by decide : 0 < 30) (by nlinarith)
  rw [show (30 : ℕ).totient = 8 by decide] at hw
  omega

private lemma wheel210 {x n : ℕ} (hx : 512 ≤ x) (hn : n ∈ Ico x (2 * x)) :
    35 * (windowPrimes n).card ≤ 32 * x + 1680 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hw := window_wheel (n := n) (by decide : 0 < 210) (by nlinarith)
  have he : (210 : ℕ).totient = 48 := by
    rw [show (210 : ℕ) = 30 * 7 by decide, Nat.totient_mul (by decide : Nat.Coprime 30 7)]
    decide
  rw [he] at hw
  omega

private lemma aggregate_exact {x v : ℕ}
    (hu : ∀ n ∈ Ico x (2 * x),
      12 * (Nat.log 2 x + 2) * (windowPrimes n).card ≤ (v + 3) * x) :
    12 * (Nat.log 2 x + 2) * (bandPrimes x).card ≤
      3 * x ^ 2 + v * x * (richWindows x).card := by
  rw [band_card_eq_sum, mul_sum]
  calc
    _ ≤ ∑ n ∈ Ico x (2 * x), (3 * x +
        if x ≤ 4 * (Nat.log 2 x + 2) * (windowPrimes n).card then v * x else 0) := by
      refine sum_le_sum fun n hn => ?_
      split
      · nlinarith only [hu n hn]
      · rename_i h
        nlinarith only [h]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ico,
        show 2 * x - x = x by omega, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul]
      unfold richWindows
      ring

private lemma from_band {x r v : ℕ} (hx : 2 ≤ x) (hr : Nat.log 2 x + 2 ≤ r)
    (hcost : v * x ^ 2 + 216 * r * (x + 1) ≤ 162 * x ^ 2)
    (hw : ∀ n ∈ Ico x (2 * x), 12 * r * (windowPrimes n).card ≤ (v + 3) * x) :
    x < 18 * (richWindows x).card := by
  have h := band_lower_bound hx
    (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x))
  change x ^ 2 < (Nat.log 2 x + 2) * (1 + x + (bandPrimes x).card) at h
  have hh := Nat.mul_le_mul_right (1 + x) hr
  have hc := aggregate_exact (v := v) (x := x) (fun n hn =>
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 hr)).trans (hw n hn))
  by_contra hb
  have hbad := Nat.mul_le_mul_left (v * x) (le_of_not_gt hb)
  nlinarith only [hbad, hcost, hh, hc, h]

private lemma small_rich {x : ℕ} (hx : 25 ≤ x) (hs : x < 4096) :
    x < 18 * (richWindows x).card := by
  by_cases h : x < 32
  · have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) (by omega : x < 2 ^ 5)
    refine from_band (v := 97) (r := 6) (by omega) (by omega) (by nlinarith) ?_
    intro n hn
    have := wheel6 hx hn
    omega
  by_cases h' : x < 64
  · have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) (by omega : x < 2 ^ 6)
    refine from_band (v := 113) (r := 7) (by omega) (by omega) (by nlinarith) ?_
    intro n hn
    have := wheel6 hx hn
    omega
  by_cases h'' : x < 128
  · have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) (by omega : x < 2 ^ 7)
    refine from_band (v := 129) (r := 8) (by omega) (by omega) (by nlinarith) ?_
    intro n hn
    have := wheel6 hx hn
    omega
  by_cases h''' : x < 512
  · have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) (by omega : x < 2 ^ 9)
    refine from_band (v := 133) (r := 10) (by omega) (by omega) (by nlinarith) ?_
    intro n hn
    have := wheel30 (by omega) hn
    omega
  have hr := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) (by omega : x < 2 ^ 12)
  refine from_band (v := 156) (r := 13) (by omega) (by omega) (by nlinarith) ?_
  intro n hn
  have := wheel210 (by omega) hn
  omega

/-- At least one in eleven windows is prime-rich from index scale 4096 onward. -/
theorem eleventh_prime_rich {x : ℕ} (hx : 4096 ≤ x) :
    x < 11 * (richWindows x).card := by
  have hu := aggregate_exact (v := 201) (x := x) (fun _ hn => by
    nlinarith only [band_pointwise_cap hn])
  have hl := Legendre.Chebyshev.square_block_mass hx (le_refl (2 * x))
  change 465 * (2 * x) ^ 2 ≤ 558 * x ^ 2 + 2300 * x +
    700 * (Nat.log 2 x + 2) * (bandPrimes x).card at hl
  by_contra hb
  have hh := Nat.mul_le_mul_left x (le_of_not_gt hb)
  nlinarith only [hu,hl,hh,Nat.mul_le_mul_left x hx,hx]

private lemma tiny_rich {x : ℕ} (hx : x < 25) :
    x ≤ 18 * (richWindows x).card := by
  by_cases hz : x = 0
  · omega
  have ht : x ≤ 4 * (Nat.log 2 x + 2) := by
    by_cases h : x < 9
    · omega
    by_cases h' : x < 16
    · have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 3 ≤ x)
      omega
    have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 4 ≤ x)
    omega
  have hsub : Ico x (2*x) ⊆ richWindows x := by
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    have hp := holdsAt_up_to_65536 m (by omega) (by omega)
    exact mem_filter.mpr ⟨hm, ht.trans (Nat.le_mul_of_pos_right _
      (card_pos.mpr (holdsAt_iff_windowPrimes_nonempty.mp hp)))⟩
  have hc := card_le_card hsub
  rw [Nat.card_Ico] at hc
  omega

/-- At every scale, at least one eighteenth of the windows indexed by
`x ≤ n < 2x` contain at least `x/(4(⌊log₂ x⌋ + 2))` distinct primes. -/
theorem one_eighteenth_prime_rich (x : ℕ) : x ≤ 18 * (richWindows x).card := by
  by_cases hl : 4096 ≤ x
  · have := eleventh_prime_rich hl
    omega
  by_cases hs : 25 ≤ x
  · exact (small_rich hs (by omega)).le
  exact tiny_rich (by omega)

private lemma prefixes (f : ℕ → ℕ) {x b : ℕ} (hb : b ≤ 2*x) :
    (∑ n ∈ Ico x (2*x), (b-n)*f n) = ∑ y ∈ Ioc x b, ∑ n ∈ Ico x y, f n := by
  have he (y : ℕ) (hy : y ∈ Ioc x b) : Ico x y = {n ∈ Ico x (2*x) | n < y} := by
    rw [Ico_filter_lt, min_eq_right ((mem_Ioc.mp hy).2.trans hb)]
  calc
    _ = ∑ n ∈ Ico x (2*x), ∑ y ∈ Ioc x b, if n < y then f n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      have hs : {y ∈ Ioc x b | n < y} = Ioc n b := by
        have := (mem_Ico.mp hn).1
        ext y
        simp only [mem_filter, mem_Ioc]
        omega
      rw [← sum_filter, hs, sum_const, Nat.card_Ioc, Nat.nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      rw [he y hy, sum_filter]

private lemma triangle {x b : ℕ} (hx : x ≤ b) (hb : b ≤ 2*x) :
    2 * (∑ n ∈ Ico x (2*x), (b-n)) = (b-x)*(b-x+1) := by
  have hh := prefixes (fun _ => 1) hb
  simp only [mul_one,sum_const,Nat.card_Ico,Nat.nsmul_eq_mul] at hh
  rw [hh]
  clear hh hb
  induction b, hx using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ioc_succ_top hb, show b+1-x = b-x+1 by omega]
    nlinarith only [ih]

/-- A nonnegative combination of two families of prefix counts and the
whole band. Equivalently, two linear tangents to a reciprocal envelope. -/
private def ticket (x n : ℕ) := 40*x + 25*(2*x-n) + 24*(3*x/2-n)

private lemma ticket_cap {x n : ℕ} (hn : n ∈ Ico x (2*x)) :
    ticket x n * n ≤ 81*x^2 := by
  have quad (a b : ℕ) : 2*a*b ≤ a^2 + b^2 := by
    have hh : 2*(a:ℤ)*b ≤ (a:ℤ)^2 + (b:ℤ)^2 := by nlinarith only [sq_nonneg ((a:ℤ)-b)]
    exact_mod_cast hh
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  by_cases h : n ≤ 3*x/2
  · have hh : ticket x n + 49*n ≤ 126*x := by unfold ticket; omega
    nlinarith only [Nat.mul_le_mul_right n hh, quad (7*n) (9*x)]
  · have hh : ticket x n + 25*n ≤ 90*x := by unfold ticket; omega
    nlinarith only [Nat.mul_le_mul_right n hh, quad (5*n) (9*x)]

private lemma ticket_total {x : ℕ} (hx : 37 ≤ x) :
    (∑ n ∈ Ico x (2*x), ticket x n) ≤ 56*x^2 := by
  unfold ticket
  rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Ico, Nat.nsmul_eq_mul,
    show 2*x-x = x by omega, ← mul_sum, ← mul_sum]
  have h := triangle (x := x) (b := 2*x) (by omega) le_rfl
  rw [show 2*x-x = x by omega] at h
  have h' := triangle (x := x) (b := 3*x/2) (by omega) (by omega)
  have hc := Nat.mul_le_mul (by omega : 2*(3*x/2-x) ≤ x)
    (by omega : 2*(3*x/2-x+1) ≤ x+2)
  nlinarith only [h,h',hc,Nat.mul_le_mul_right x hx]

private lemma cube_sum {x b : ℕ} (hb : x ≤ b) :
    b^3 ≤ x^3 + 3 * ∑ y ∈ Ioc x b, y^2 := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ioc_succ_top hb]
    nlinarith only [ih,Nat.zero_le b,Nat.zero_le (b^2)]

private lemma prefix_mass {x b : ℕ} (hx : 4096 ≤ x) (hl : x ≤ b) (hb : b ≤ 2*x) :
    155*b^3 ≤ 155*x^3 + (b-x)*(558*x^2 + 2300*x) +
      700*(Nat.log 2 x + 2)*(∑ n ∈ Ico x (2*x), (b-n)*(windowPrimes n).card) := by
  have h := sum_le_sum (s := Ioc x b) (fun y hy =>
    Chebyshev.square_block_mass hx ((mem_Ioc.mp hy).2.trans hb))
  rw [← mul_sum, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, Nat.card_Ioc, ← mul_sum] at h
  simp only [block_card_eq_sum] at h
  rw [prefixes (fun n => (windowPrimes n).card) hb]
  nlinarith only [h,cube_sum hl]

private lemma ticket_mass {x : ℕ} (hx : 4096 ≤ x) :
    67394 * x^3 ≤ 210000*x^2 +
      700*(Nat.log 2 x + 2) * (∑ n ∈ Ico x (2*x), ticket x n * (windowPrimes n).card) := by
  have hm := Chebyshev.square_block_mass hx (le_refl (2*x))
  rw [block_card_eq_sum] at hm
  have h := prefix_mass (b := 2*x) hx (by omega) le_rfl
  rw [show 2*x-x = x by omega] at h
  let b := 3*x/2
  have hb : 2*b ≤ 3*x := by unfold b; omega
  have hb' : 3*x ≤ 2*b+1 := by unfold b; omega
  have hc : 27*x^3 ≤ 8*b^3 + 61*x^2 := by
    nlinarith only [Nat.pow_le_pow_left hb' 3,
      Nat.pow_le_pow_left (by omega : b ≤ 2*x) 2,
      show b ≤ 2*x by omega, Nat.mul_le_mul_right x hx,hx]
  have h' := prefix_mass (b := b) hx (by omega) (by omega)
  have ha := Nat.mul_le_mul_right (558*x^2+2300*x) (show 2*(b-x) ≤ x by omega)
  unfold ticket
  simp only [add_mul, sum_add_distrib]
  rw [← mul_sum]
  simp only [mul_assoc]
  rw [← mul_sum, ← mul_sum]
  nlinarith only [Nat.mul_le_mul_left x hm,h,h',ha,hc,Nat.zero_le (x^2)]


private lemma scale_large {x : ℕ} (hx : 4096 ≤ Nat.log 2 x + 2) : 1048576 ≤ x := by
  have h0 : x ≠ 0 := by intro h; subst x; norm_num at hx
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 20 ≤ Nat.log 2 x)).trans (Nat.pow_log_le_self 2 h0)

private lemma threshold_count {x a k : ℕ} (hx : 4096 ≤ Nat.log 2 x + 2)
    (ha : a*k = 700) (hc : 40*a ≤ 329427) :
    67394*x ≤ 210000 + 56*a*x +
      (329427-40*a) * (Chebyshev.richBlock x (2*x) k).card := by
  let L := Nat.log 2 x + 2
  have h0 := scale_large hx
  have hi : 700*L * (∑ n ∈ Ico x (2*x), ticket x n * (windowPrimes n).card) ≤
      56*a*x^3 + (329427-40*a)*x^2*(Chebyshev.richBlock x (2*x) k).card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ n ∈ Ico x (2*x), (a*x*ticket x n +
          if x ≤ k*L*(windowPrimes n).card then (329427-40*a)*x^2 else 0) := by
        refine sum_le_sum fun n hn => ?_
        split
        · have hw : 100*L*(windowPrimes n).card ≤ 581*n := band_width_cap hx hn
          have ht : 40*x ≤ ticket x n := by unfold ticket; omega
          nlinarith only [Nat.mul_le_mul_right (ticket x n) hw,ticket_cap hn,
            Nat.mul_le_mul_left (a*x) ht,
            congrArg (fun m => m*x^2) (Nat.sub_add_cancel hc)]
        · rename_i h
          have hh := Nat.mul_le_mul_left a (le_of_not_ge h)
          rw [← Nat.mul_assoc, ← Nat.mul_assoc,ha] at hh
          nlinarith only [Nat.mul_le_mul_right (ticket x n) hh]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, Nat.nsmul_eq_mul]
        unfold Chebyshev.richBlock
        change _ ≤ 56*a*x^3 + (329427-40*a)*x^2 * #{n ∈ Ico x (2*x) |
          x ≤ k*L*(windowPrimes n).card}
        nlinarith only [Nat.mul_le_mul_left (a*x) (ticket_total (by omega : 37 ≤ x))]
  have hl := ticket_mass (by omega : 4096 ≤ x)
  change _ ≤ 210000*x^2 + 700*L * _ at hl
  apply Nat.le_of_mul_le_mul_right _ (show 0 < x^2 by positivity)
  nlinarith only [hi,hl]

/-- More than five in twenty-eight square windows in every sufficiently
large dyadic band meet the threshold of `x/(4(⌊log₂ x⌋+2))` primes. -/
theorem prime_rich_fraction {x : ℕ} (hx : 4096 ≤ Nat.log 2 x + 2) :
    5*x < 28*(richWindows x).card := by
  have h := threshold_count hx (by decide : 175*4=700) (by decide)
  change 67394*x ≤ 210000 + 56*175*x + (329427-40*175)*(richWindows x).card at h
  have := scale_large hx
  omega

/-- At the threshold of `x/(25(⌊log₂ x⌋+2))` primes, more than 20.05%
of the square windows qualify in every sufficiently large dyadic band. -/
theorem fifth_prime_rich {x : ℕ} (hx : 4096 ≤ Nat.log 2 x + 2) :
    401*x < 2000*(Chebyshev.richBlock x (2*x) 25).card := by
  have h := threshold_count hx (by decide : 28*25=700) (by decide)
  have := scale_large hx
  omega

/-- Starts of pairs whose two windows both meet the threshold
`x/(k(⌊log₂ x⌋+2))`, at distance d in a single dyadic band. -/
def richPairs (x k d : ℕ) : Finset ℕ :=
  (Chebyshev.richBlock x (2*x) k).filter
    (fun n => n+d ∈ Chebyshev.richBlock x (2*x) k)

private lemma pairs_of_density {s x k B C : ℕ}
    (h : C*(x+B*s)+(B+1)*B*x < C*(B+1)*(Chebyshev.richBlock x (2*x) k).card) :
    ∃ d ∈ Ioc 0 B, x < C * (richPairs x k (s*d)).card := by
  let D := Ioc 0 B
  let U := D.biUnion (fun d => richPairs x k (s*d))
  let T := Chebyshev.richBlock x (2*x) k \ U
  have ht (n : ℕ) (hn : n ∈ T) : x ≤ n ∧ n < 2*x :=
    mem_Ico.mp (mem_filter.mp (mem_sdiff.mp hn).1).1
  let F (z : ℕ × ℕ) := z.1 + s*z.2
  have ordered (z w : ℕ × ℕ) (hz : z ∈ T ×ˢ range (B+1)) (hw : w ∈ T ×ˢ range (B+1))
      (he : F z = F w) : z.2 ≤ w.2 := by
    obtain ⟨hz,hi⟩ := mem_product.mp hz
    obtain ⟨hw,_⟩ := mem_product.mp hw
    by_contra hb
    have hu := mem_range.mp hi
    have h' : z.1 + s*(z.2-w.2) = w.1 := by
      have hh := Nat.mul_sub_left_distrib s z.2 w.2
      have hm := Nat.mul_le_mul_left s (le_of_not_ge hb)
      dsimp [F] at he
      omega
    apply (mem_sdiff.mp hz).2
    exact mem_biUnion.mpr ⟨z.2-w.2,mem_Ioc.mpr (by omega),
      mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h'.symm ▸ (mem_sdiff.mp hw).1⟩⟩
  have hinj : Set.InjOn F (↑(T ×ˢ range (B+1))) := by
    intro z hz w hw he
    have he2 := le_antisymm (ordered _ _ hz hw he) (ordered _ _ hw hz he.symm)
    dsimp [F] at he
    rw [he2] at he
    exact Prod.ext (Nat.add_right_cancel he) he2
  have sub : (T ×ˢ range (B+1)).image F ⊆ Ico x (2*x+B*s) := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨hz,hi⟩ := mem_product.mp hz
    have hb := ht _ hz
    have hu := Nat.mul_le_mul_left s (show z.2 ≤ B from Nat.lt_succ_iff.mp (mem_range.mp hi))
    rw [Nat.mul_comm s B] at hu
    dsimp [F]
    exact mem_Ico.mpr (by omega)
  have hc := card_le_card sub
  rw [Finset.card_image_of_injOn hinj,card_product,card_range,Nat.card_Ico,
    show 2*x+B*s-x = x+B*s by omega] at hc
  have hu : U.card ≤ ∑ d ∈ D, (richPairs x k (s*d)).card := card_biUnion_le
  have hr : (Chebyshev.richBlock x (2*x) k).card ≤ T.card + U.card := card_le_card_sdiff_add_card
  by_contra hb
  have hle : ∀ d ∈ D, C * (richPairs x k (s*d)).card ≤ x :=
    fun d hd => le_of_not_gt (fun h => hb ⟨d,hd,h⟩)
  have hh := sum_le_sum hle
  rw [← mul_sum, sum_const, Nat.nsmul_eq_mul, show D.card = B by simp [D]] at hh
  nlinarith only [h, Nat.mul_le_mul_left C hc, Nat.mul_le_mul_left (C*(B+1)) hr,
    Nat.mul_le_mul_left (C*(B+1)) hu, Nat.mul_le_mul_left (B+1) hh]

/-- For at least one of the first five multiples of `s`, more than
`x/500` pairs clear the `x/(4L)` threshold in the same band. -/
theorem rich_pairs_per_band {s x : ℕ} (hwide : 500*s ≤ x)
    (hx : 4096 ≤ Nat.log 2 x + 2) :
    ∃ d ∈ Ioc 0 5, x < 500 * (richPairs x 4 (s*d)).card := by
  apply pairs_of_density
  change _ < 500*(5+1)*(richWindows x).card
  have := prime_rich_fraction hx
  omega

/-- At the `x/(25L)` threshold, four multiples suffice. -/
theorem close_pairs_per_band {s x : ℕ} (hwide : 8000*s ≤ x)
    (hx : 4096 ≤ Nat.log 2 x + 2) :
    ∃ d ∈ Ioc 0 4, x < 10000 * (richPairs x 25 (s*d)).card := by
  apply pairs_of_density
  have := fifth_prime_rich hx
  omega

end Legendre.Density
