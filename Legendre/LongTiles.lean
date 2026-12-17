import Legendre.PrimeRuns

/-!
# Long tiles with a near-full proportion of prime-rich windows

Rows in the same tile have similar prime counts unless they spend
some of the aggregate deviation budget. A tile with many poor rows
must therefore pay this budget for every prime-rich anchor it contains.
The argument counts disjoint tiles, not overlapping starts.
-/

open Finset
namespace Legendre.Oscillation

private lemma price_change {b i n m x : ℕ} (hx : 0 < x)
    (hb : 4096*b ≤ x) (hi : x ≤ b*i) (hi' : b*(i+1) ≤ 2*x)
    (hn : n ∈ tile b i) (hm : m ∈ tile b i) :
    ((windowPrimes n).card:ℚ) ≤ 101/100*(windowPrimes m).card +
      4*(x:ℚ)^2*(rowError b i n + rowError b i m) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  obtain ⟨hl',hu'⟩ := mem_Ico.mp hm
  have hn' := row_sandwich (show 0 < n by omega)
  have hm' := row_sandwich (show 0 < m by omega)
  have he : cellMass 1 n ≤ cellMass 1 m + (rowError b i n + rowError b i m) := by
    refine sub_le_iff_le_add'.mp ((le_abs_self _).trans ?_)
    exact (abs_sub_le _ (meanMass b i) _).trans_eq (by rw [abs_sub_comm (meanMass b i)]; rfl)
  have hnm : 4096*((n:ℚ)+1) ≤ 4097*(m:ℚ) := by
    rw [Nat.mul_succ] at hu
    exact_mod_cast (show 4096*(n+1) ≤ 4097*m by omega)
  have h₁ : ((n:ℚ)+1)^2 ≤ 101/100*(m:ℚ)^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) hnm 2,sq_nonneg (m:ℚ)]
  have h₂ : ((n:ℚ)+1)^2 ≤ 4*(x:ℚ)^2 :=
    (pow_le_pow_left₀ (by positivity)
      (show (n:ℚ)+1 ≤ 2*x by exact_mod_cast (show n+1 ≤ 2*x by omega)) 2).trans_eq (by ring)
  refine hn'.2.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right h₂
    (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  refine (mul_le_mul_of_nonneg_right h₁ (by unfold cellMass size; positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hm'.1 (by norm_num)

private def charge (x : ℕ) : ℚ := 2000*x*((Nat.log 2 x:ℚ)+2)

private lemma pay {b i x : ℕ} (hx : 0 < x)
    (hb : 4096*b ≤ x) (hi : x ≤ b*i) (hi' : b*(i+1) ≤ 2*x)
    {n m : ℕ} (hn : n ∈ tile b i) (ha : n ∈ anchors x)
    (hm : m ∈ tile b i) (hp : 3*(Nat.log 2 x + 2)*(windowPrimes m).card < x) :
    1 ≤ charge x*rowError b i n ∨ 1 ≤ charge x*rowError b i m := by
  have h₁ : 12*(x:ℚ) ≤ 35*((Nat.log 2 x:ℚ)+2)*(windowPrimes n).card :=
    by exact_mod_cast (mem_filter.mp ha).2
  have h₂ : 3*((Nat.log 2 x:ℚ)+2)*(windowPrimes m).card < x := by exact_mod_cast hp
  have h₃ := mul_le_mul_of_nonneg_left (price_change hx hb hi hi' hn hm)
    (show (0:ℚ) ≤ (Nat.log 2 x:ℚ)+2 by positivity)
  by_contra! h
  unfold charge at h
  have hx' : (0:ℚ) < x := by exact_mod_cast hx
  linarith only [h₁,h₂,h₃,mul_lt_mul_of_pos_left h.1 hx',mul_lt_mul_of_pos_left h.2 hx']

/-- Rows in a tile below the threshold x/(3(⌊log₂ x⌋+2)). -/
def poorRows (x b i : ℕ) := (tile b i).filter
  (fun m => 3*(Nat.log 2 x+2)*(windowPrimes m).card < x)

private lemma pay_card {x b i : ℕ} {S : Finset ℕ}
    (hs : S ⊆ tile b i) (hc : ∀ n ∈ S, 1 ≤ charge x*rowError b i n) :
    (S.card:ℚ) ≤ charge x*tileError b i := by
  have hh := sum_le_sum hc
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _))
    (by unfold charge; positivity))

private lemma anchor_cost {x b i L : ℕ} (hx : 0 < x) (hl : 1 ≤ L)
    (hb : 4096*b ≤ x) (hi : x ≤ b*i) (hi' : b*(i+1) ≤ 2*x) :
    (((tile b i).filter (· ∈ anchors x)).card:ℚ) ≤
      (if L*(poorRows x b i).card ≤ b then (b:ℚ) else 0) +
      L*(charge x*tileError b i) := by
  have hs : (((tile b i).filter (· ∈ anchors x)).card:ℚ) ≤ b := by
    exact_mod_cast (card_filter_le _ _).trans (tile_card b i).le
  have h₀ : 0 ≤ charge x*tileError b i :=
    mul_nonneg (by unfold charge; positivity) (tileError_nonneg _ _)
  split
  · exact hs.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h₀))
  rename_i h
  rw [zero_add]
  by_cases hn : ∀ n ∈ (tile b i).filter (· ∈ anchors x),
      1 ≤ charge x*rowError b i n
  · exact (pay_card (filter_subset _ _) hn).trans
      (le_mul_of_one_le_left h₀ (by exact_mod_cast hl))
  push Not at hn
  obtain ⟨n,hna,hno⟩ := hn
  obtain ⟨hn',ha⟩ := mem_filter.mp hna
  have hm (m : ℕ) (hm : m ∈ poorRows x b i) : 1 ≤ charge x*rowError b i m := by
    obtain ⟨hm',hp⟩ := mem_filter.mp hm
    exact (pay hx hb hi hi' hn' ha hm' hp).resolve_left hno.not_ge
  refine hs.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (pay_card (filter_subset _ _) hm) (Nat.cast_nonneg _)))
  exact_mod_cast (lt_of_not_ge h).le

/-- Tile indices whose proportion of poor rows is at most 1/L. The
tiles have length 2^u and partition [2^j,2^(j+1)) when u ≤ j. -/
def richTiles (j u L : ℕ) :=
  (Ico (2^(j-u)) (2^(j+1-u))).filter
    (fun i => L*(poorRows (2^j) (2^u) i).card ≤ 2^u)

private lemma tile_density {j u L : ℕ} (hj : 4096 ≤ j) (hu : u+12 ≤ j)
    (hl : 1 ≤ L) (h : 100000000*(L:ℚ)*(j+2)*bandDeviation u j ≤ 1) :
    2^j < 4*2^u*(richTiles j u L).card := by
  let x := (2:ℕ)^j
  let b := (2:ℕ)^u
  let a := (2:ℕ)^(j-u)
  let c := (2:ℕ)^(j+1-u)
  let T := Ico a c
  have hx : 0 < x := by unfold x; positivity
  have he : Nat.log 2 x = j := Nat.log_pow (by decide : 1 < 2) _
  have hb : 4096*b ≤ x := by
    change 2^12*2^u ≤ 2^j
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ha : b*a = x := by
    unfold b a x
    rw [← pow_add,show u+(j-u)=j by omega]
  have hc : b*c = 2*x := by
    unfold b c x
    rw [← pow_add,show u+(j+1-u)=j+1 by omega,pow_succ']
  have hh (i : ℕ) (hi : i ∈ T) := anchor_cost (L:=L) hx hl hb
    (ha.ge.trans (Nat.mul_le_mul_left b (mem_Ico.mp hi).1))
    ((Nat.mul_le_mul_left b (mem_Ico.mp hi).2).trans hc.le)
  have hh' := sum_le_sum hh
  have hidx : (Ico x (2*x)).filter (· ∈ anchors x) = anchors x := by
    ext n
    exact mem_filter.trans ⟨fun h => h.2, fun hn => ⟨(mem_filter.mp hn).1,hn⟩⟩
  have hleft : (∑ i ∈ T, (((tile b i).filter (· ∈ anchors x)).card:ℚ)) =
      (anchors x).card := by
    simp_rw [← sum_boole]
    unfold tile T
    rw [partition_cost,ha,hc,sum_boole,hidx]
  have hgood : (∑ i ∈ T, if L*(poorRows x b i).card ≤ b then (b:ℚ) else 0) =
      (richTiles j u L).card*(b:ℚ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [hleft,sum_add_distrib,hgood,← mul_sum,← mul_sum] at hh'
  change ((anchors x).card:ℚ) ≤ _ + (L:ℚ)*(charge x*bandDeviation u j) at hh'
  unfold charge at hh'
  rw [he] at hh'
  have hanc : 2509*(x:ℚ) < 10000*(anchors x).card := by
    exact_mod_cast (show 2509*x < 10000*(anchors x).card from
      Density.anchor_density (by omega))
  have hs : (x:ℚ) < 4*b*(richTiles j u L).card := by
    linarith only [hanc,hh',mul_le_mul_of_nonneg_left h (Nat.cast_nonneg x),
      Nat.cast_nonneg (α:=ℚ) x]
  exact_mod_cast hs

/-- Exceptional exponents: at most a quarter of tiles pass the
within-tile density test. -/
def thinTiles (t u : ℕ) := (Ico t (2*t)).filter
  (fun j => 4*2^u*(richTiles j u (Nat.log 2 t)).card ≤ 2^j)

/-- For each sufficiently large t choose one length 2^u, with u
at least √t / (2^100 (log₂ t)^7). Except for ≤ t/⌊log₂ t⌋ exponents
j in [t,2t), more than one quarter of disjoint 2^u-row tiles have
at least a 1−1/⌊log₂ t⌋ fraction of rows individually prime-rich. -/
theorem long_tiles {t : ℕ} (ht : 4096 ≤ Nat.log 2 t) :
    ∃ u : ℕ, Nat.log 2 t ≤ u ∧ u+12 ≤ t ∧ t ≤ 2^200*u^2*(Nat.log 2 t)^14 ∧
      Nat.log 2 t * (thinTiles t u).card ≤ t := by
  obtain ⟨u,hu,hu',hu'',hc⟩ := calibrated_tiles ht
  refine ⟨u,hu,hu',hu'',?_⟩
  let L := Nat.log 2 t
  have ht' := ht.trans (Nat.log_le_self _ _)
  have hl : 1 ≤ L := by unfold L; omega
  have hp (j : ℕ) : 0 ≤ bandDeviation u j := sum_nonneg fun _ _ => tileError_nonneg _ _
  have he (j : ℕ) (hj : j ∈ thinTiles t u) :
      1 ≤ 300000000*(L:ℚ)*t*bandDeviation u j := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hj
    obtain ⟨hd,hf⟩ := mem_Ico.mp ha
    refine le_of_not_gt fun h' => hb.not_gt (tile_density (by omega) (by omega) hl ?_)
    have h₁ : (j:ℚ)+2 ≤ 3*t := by exact_mod_cast (show j+2 ≤ 3*t by omega)
    linarith only [h',mul_le_mul_of_nonneg_right h₁
      (mul_nonneg (Nat.cast_nonneg L) (hp j))]
  have hcard : ((thinTiles t u).card:ℚ) ≤ 300000000*L*t*
      (∑ j ∈ Ico t (2*t), bandDeviation u j) := by
    have hh := sum_le_sum he
    rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hp j)) (by positivity))
  have he' : (L:ℚ)*(thinTiles t u).card ≤ t := by
    unfold L at *
    linarith only [mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg (Nat.log 2 t)),
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg t)]
  exact_mod_cast he'

end Legendre.Oscillation
