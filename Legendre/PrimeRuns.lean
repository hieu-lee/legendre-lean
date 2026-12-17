import Legendre.PrimeScales
import Legendre.Translated
import Legendre.BandDensity

/-!
# Consecutive runs with primes in every long enough subinterval

An anchor row sends equal weight from each of its g cells to the weakest
reachable cell. Summing this loss over the anchor's cells controls every
cell in each following row at once. The run can then be cut at arbitrary
integer endpoints, not just at squares or points of the mesh.
-/

open Finset
namespace Legendre.Oscillation
open Density

/-- Starts in [x,2x) of K consecutive rows entirely in the band, every
one containing at least x / (3 (⌊log₂ x⌋ + 2)) primes. -/
def runStarts (x K : ℕ) :=
  {n ∈ Ico x (2*x) | n+K ≤ 2*x ∧ ∀ i ∈ range K,
    x ≤ 3*(Nat.log 2 x+2)*(windowPrimes (n+i)).card}

/-- Starts of prime-rich runs with a simultaneous lower bound on
*all* translated intervals contained in the run. -/
noncomputable def translatedStarts (x g K : ℕ) := by
  classical
  exact (runStarts x K).filter (fun n => ∀ z y : ℕ, n^2 ≤ z → 0 < y →
    z+y ≤ (n+K)^2 →
      g*y < 8*x+12*g*(Nat.log 2 x+2)*((Ioo z (z+y)).filter Nat.Prime).card ∧
      (8*x ≤ g*y → y ≤ 36*(Nat.log 2 x+2)*((Ioo z (z+y)).filter Nat.Prime).card))

private noncomputable def loss (g D n : ℕ) :=
  ∑ i ∈ Ico (g*n) (g*(n+1)), drop g (2*D) i

private lemma loss_nonneg (g D n : ℕ) : 0 ≤ loss g D n :=
  sum_nonneg fun _ _ => drop_nonneg _ _ _

private lemma mass_lower (n : ℕ) :
    ((windowPrimes n).card:ℚ) ≤ ((n:ℚ)+1)^2 * size (windowPrimes n) := by
  unfold size
  rw [mul_sum]
  calc
    _ = ∑ _ ∈ windowPrimes n, (1:ℚ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hl,hu⟩ := mem_filter.mp hp
      have hh := (mem_Ioo.mp hl).2
      rw [mul_one_div,le_div_iff₀ (by exact_mod_cast hu.pos : (0:ℚ)<p),one_mul]
      exact_mod_cast hh.le

private lemma mass_upper {g n u : ℕ} (hg : 0 < g) (hu : g*(n+1) ≤ u) :
    ((n:ℚ)+1)^2 * cellMass g u ≤ (cellPrimes g u).card := by
  have he : 0 < u := (Nat.mul_pos hg (Nat.succ_pos n)).trans_le hu
  unfold cellMass size
  rw [mul_sum]
  calc
    _ ≤ ∑ _ ∈ cellPrimes g u, (1:ℚ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hl,hh⟩ := mem_filter.mp hp
      have ht := (Nat.pow_le_pow_left hu 2).trans ((mem_cell hg he).mp hl).1
      rw [mul_pow] at ht
      rw [mul_one_div,div_le_iff₀ (by exact_mod_cast hh.pos : (0:ℚ)<p),one_mul]
      exact_mod_cast (Nat.le_of_mul_le_mul_left ht (by positivity))
    _ = _ := by simp

/-- The reciprocal mass of a square row brackets its prime count
after multiplication by the appropriate square endpoint. -/
theorem row_sandwich {n : ℕ} (hn : 0 < n) :
    (n:ℚ)^2 * cellMass 1 n ≤ (windowPrimes n).card ∧
      ((windowPrimes n).card:ℚ) ≤ ((n:ℚ)+1)^2 * cellMass 1 n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hc : (cellPrimes 1 (m+1)).card = (windowPrimes (m+1)).card := by
    simpa using card_partition (g:=1) (by decide) hn
  have he : cellMass 1 (m+1) = size (windowPrimes (m+1)) := by
    simpa [cellMass,size] using sum_partition (fun p => 1/(p:ℚ)) (g:=1) (by decide) hn
  constructor
  · have hh := mass_upper (n:=m) (g:=1) (u:=m+1) (by decide) (by simp)
    rw [hc] at hh
    simpa only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one] using hh
  · rw [Nat.succ_eq_add_one,he]
    exact mass_lower _

private lemma mass_transfer {g D K n u : ℕ} (hg : 0 < g) (hg' : g ≤ D)
    (hK : g*K ≤ D) (hn : 0 < n) (hu : u ∈ Ico (g*(n+1)) (g*(n+1+K))) :
    size (windowPrimes n) ≤ g*cellMass g u + loss g D n := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hu
  have hh (i : ℕ) (hi : i ∈ Ico (g*n) (g*(n+1))) :
      cellMass g i ≤ cellMass g u + drop g (2*D) i := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    have hu' : u-i < 2*D := by
      rw [Nat.mul_add,Nat.mul_succ] at h₂
      omega
    have hh := le_drop g hu' i
    rw [Nat.add_sub_of_le (hr.le.trans h₁)] at hh
    exact sub_le_iff_le_add'.mp hh
  have h := sum_le_sum hh
  rw [sum_add_distrib,sum_const,Nat.card_Ico,Nat.mul_succ,Nat.add_sub_cancel_left,
    nsmul_eq_mul] at h
  have he : (∑ i ∈ Ico (g*n) (g*(n+1)), cellMass g i) = size (windowPrimes n) :=
    sum_partition (fun p => 1/(p:ℚ)) hg hn
  rw [Nat.mul_succ] at he
  rw [he] at h
  unfold loss
  rw [Nat.mul_succ]
  exact h

private lemma card_transfer {g D K n u x : ℕ} (hg : 0 < g) (hg' : g ≤ D)
    (hK : g*K ≤ D) (hn : 0 < n) (hx : n < 2*x)
    (hu : u ∈ Ico (g*(n+1)) (g*(n+1+K))) :
    ((windowPrimes n).card:ℚ) ≤ g*(cellPrimes g u).card + 4*(x:ℚ)^2*loss g D n := by
  have hu' : (n:ℚ)+1 ≤ 2*x := by exact_mod_cast hx
  calc
    _ ≤ ((n:ℚ)+1)^2*size (windowPrimes n) := mass_lower n
    _ ≤ ((n:ℚ)+1)^2*(g*cellMass g u + loss g D n) :=
      mul_le_mul_of_nonneg_left (mass_transfer hg hg' hK hn hu) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_add,mul_left_comm _ (g:ℚ)]
      refine add_le_add (mul_le_mul_of_nonneg_left (mass_upper hg (mem_Ico.mp hu).1)
        (Nat.cast_nonneg _)) ?_
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hu' 2).trans_eq
        (by ring)) (loss_nonneg _ _ _)

def anchors (x : ℕ) :=
  {n ∈ Ico x (2*x) | 12*x ≤ 35*(Nat.log 2 x+2)*(windowPrimes n).card}

private lemma cell_to_row {g x m : ℕ} (hg : 0 < g) (hm : 0 < m)
    (hc : ∀ i ∈ Ico (g*m) (g*(m+1)),
      x ≤ 3*g*(Nat.log 2 x+2)*(cellPrimes g i).card) :
    x ≤ 3*(Nat.log 2 x+2)*(windowPrimes m).card := by
  have hh := sum_le_sum hc
  rw [← mul_sum,card_partition hg hm,sum_const,Nat.card_Ico,Nat.mul_succ,
    Nat.add_sub_cancel_left,smul_eq_mul] at hh
  apply Nat.le_of_mul_le_mul_left _ hg
  exact hh.trans_eq (by ring)

private lemma anchor_run {n x g D K : ℕ} (hx : 0 < x)
    (hg : 0 < g) (hg' : g ≤ D) (hK : g*K ≤ D)
    (hn : n ∈ anchors x) (hD : n+2*D < 2*x)
    (hc : 500*(x:ℚ)*(Nat.log 2 x+2)*loss g D n ≤ 1) :
    n+1 ∈ translatedStarts x g K := by
  classical
  obtain ⟨ha,hb⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Ico.mp ha
  have hn' := hx.trans_le hl
  have hk : K ≤ D := (Nat.le_mul_of_pos_left K hg).trans hK
  have hs (u : ℕ) (hu' : u ∈ Ico (g*(n+1)) (g*(n+1+K))) :
      x ≤ 3*g*(Nat.log 2 x+2)*(cellPrimes g u).card := by
    have h₁ : 12*(x:ℚ) ≤ 35*((Nat.log 2 x:ℚ)+2)*(windowPrimes n).card := by exact_mod_cast hb
    have h₂ := mul_le_mul_of_nonneg_left (card_transfer hg hg' hK hn' hu hu')
      (show (0:ℚ) ≤ (Nat.log 2 x:ℚ)+2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg x)
    have h : (x:ℚ) ≤ 3*g*((Nat.log 2 x:ℚ)+2)*(cellPrimes g u).card := by
      linarith only [h₁,h₂,h₃]
    exact_mod_cast h
  have hend : n+1+K ≤ 2*x := by omega
  unfold translatedStarts
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hend,?_⟩,
    fun z y hz hy hu' => translated hg hend hs hz hy hu'⟩
  intro i hi
  have hi' := mem_range.mp hi
  refine cell_to_row hg (by omega) fun u hu' => hs u ?_
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hu'
  exact mem_Ico.mpr ⟨(Nat.mul_le_mul_left g (Nat.le_add_right _ _)).trans h₁,
    h₂.trans_le (Nat.mul_le_mul_left g (by omega))⟩

private lemma total_loss {x g D : ℕ} (hg : 0 < g) {S : Finset ℕ}
    (hs : ∀ n ∈ S, x ≤ n ∧ n+2*D < 2*x) :
    (∑ n ∈ S, loss g D n) ≤ ∑ i ∈ Ico (g*x) (g*(2*x)-2*D), drop g (2*D) i := by
  have hsub : S ⊆ Ico x (2*x-2*D) := fun n hn => by
    obtain ⟨hl,hu⟩ := hs n hn
    exact mem_Ico.mpr ⟨hl,by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => loss_nonneg _ _ _)).trans ?_
  unfold loss
  rw [partition_cost]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => drop_nonneg _ _ _)
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  rw [Nat.mul_sub] at hu
  exact mem_Ico.mpr ⟨hl,hu.trans_le (Nat.sub_le_sub_left (Nat.le_mul_of_pos_left _ hg) _)⟩

private lemma many_starts {x g D K : ℕ} (hx : 4096 ≤ Nat.log 2 x+2)
    (hk : 10000*(2*D) ≤ x) (hg : 0 < g) (hg' : g ≤ D) (hK : g*K ≤ D)
    (h : 100000000*((Nat.log 2 x:ℚ)+2)*
      (∑ i ∈ Ico (g*x) (g*(2*x)-2*D), drop g (2*D) i) ≤ 3) :
    x < 4*(translatedStarts x g K).card := by
  let S := anchors x
  let C := S.filter (fun n => n+2*D < 2*x)
  let a := 500*(x:ℚ)*((Nat.log 2 x:ℚ)+2)
  let G := C.filter (fun n => a*loss g D n ≤ 1)
  have h₁ : 2509*x < 10000*S.card := anchor_density hx
  have h₂ : (S \ C).card ≤ 2*D := by
    have hsub : S \ C ⊆ Ico (2*x-2*D) (2*x) := by
      intro n hn
      obtain ⟨hm,hc⟩ := mem_sdiff.mp hn
      have hu := (mem_Ico.mp (mem_filter.mp hm).1).2
      have hl : ¬n+2*D < 2*x := fun hh => hc (mem_filter.mpr ⟨hm,hh⟩)
      exact mem_Ico.mpr ⟨by omega,hu⟩
    exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  have h₃ : 10000*(C \ G).card ≤ x := by
    have hs (n : ℕ) (hn : n ∈ C \ G) : x ≤ n ∧ n+2*D < 2*x := by
      obtain ⟨ha,hb⟩ := mem_filter.mp (mem_sdiff.mp hn).1
      exact ⟨(mem_Ico.mp (mem_filter.mp ha).1).1,hb⟩
    have he (n : ℕ) (hn : n ∈ C \ G) : 1 ≤ a*loss g D n := by
      obtain ⟨hh,hno⟩ := mem_sdiff.mp hn
      exact le_of_not_gt fun h' => hno (mem_filter.mpr ⟨hh,h'.le⟩)
    have ht : ((C \ G).card:ℚ) ≤ a*
        (∑ i ∈ Ico (g*x) (g*(2*x)-2*D), drop g (2*D) i) := by
      have hh := sum_le_sum he
      rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (total_loss hg hs) (by unfold a; positivity))
    have hd : 10000*((C \ G).card:ℚ) ≤ x := by
      unfold a at ht
      linarith only [ht,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg x),Nat.cast_nonneg (α:=ℚ) x]
    exact_mod_cast hd
  have h₄ : S.card ≤ (S \ C).card + C.card :=
    (card_le_card (show S ⊆ (S \ C) ∪ C by
      intro n hn; simp only [mem_union,mem_sdiff]; tauto)).trans (card_union_le _ _)
  have h₅ : C.card ≤ (C \ G).card + G.card :=
    (card_le_card (show C ⊆ (C \ G) ∪ G by
      intro n hn; simp only [mem_union,mem_sdiff]; tauto)).trans (card_union_le _ _)
  have h₆ : G.card ≤ (translatedStarts x g K).card := by
    refine card_le_card_of_injOn (·+1) ?_ (fun _ _ _ _ he => Nat.add_right_cancel he)
    intro n hn
    change n ∈ G at hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact anchor_run (by omega) hg hg' hK hc hd hb
  omega

/-- Dyadic scales with at most a quarter of starts giving a full run
with all translated subinterval bounds. -/
noncomputable def thinBands (t g K : ℕ) :=
  {j ∈ Ico t (2*t) | 4*(translatedStarts (2^j) g K).card ≤ 2^j}

/-- For every sufficiently large t, the same near-linear budget D
serves any positive resolution g and number of rows K with g*K ≤ D.
For each such choice, there are at most t/⌊log₂ t⌋ exceptional
exponents j in [t,2t). At every other exponent more than a quarter of
the starts give K consecutive rich rows satisfying *all* translated
subinterval bounds at that resolution. The exceptions may depend on
g and K. -/
theorem almost_all_bands {t : ℕ} (ht : 4096 ≤ Nat.log 2 t) :
    ∃ D : ℕ, Nat.log 2 t ≤ D ∧ t ≤ 2^201*D*(Nat.log 2 t)^12 ∧
      ∀ g K : ℕ, 0 < g → 0 < K → g*K ≤ D →
        Nat.log 2 t * (thinBands t g K).card ≤ t := by
  obtain ⟨D,hD,hs,hl,h⟩ := calibrated_drop ht
  refine ⟨D,hD,hl,?_⟩
  intro g K hg hK hprod
  have hg' := (Nat.le_mul_of_pos_right g hK).trans hprod
  specialize h g hg hg'
  let V (j : ℕ) := ∑ n ∈ Ico (g*2^j) (g*2^(j+1)-2*D), drop g (2*D) n
  have ht' := ht.trans (Nat.log_le_self _ _)
  have hp (j : ℕ) : 0 ≤ V j := sum_nonneg fun _ _ => drop_nonneg _ _ _
  have he (j : ℕ) (hj : j ∈ thinBands t g K) : 1 ≤ 300000000*(t:ℚ)*V j := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hj
    obtain ⟨hc,hd⟩ := mem_Ico.mp ha
    refine le_of_not_gt fun h' => hb.not_gt (many_starts ?_
      (hs.trans (Nat.pow_le_pow_right (by decide) hc)) hg hg' hprod ?_)
    · rw [Nat.log_pow (by decide : 1 < 2)]
      omega
    · have h₁ : (j:ℚ)+2 ≤ 3*t := by exact_mod_cast (show j+2 ≤ 3*t by omega)
      rw [Nat.log_pow (by decide : 1 < 2)]
      unfold V at h' hp
      rw [pow_succ' 2 j] at h'
      have h₂ := mul_le_mul_of_nonneg_right h₁ (hp j)
      rw [pow_succ' 2 j] at h₂
      linarith only [h',h₂]
  have hcard : ((thinBands t g K).card:ℚ) ≤ 300000000*t*(∑ j ∈ Ico t (2*t), V j) := by
    have hh := sum_le_sum he
    rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hp j)) (by positivity))
  have he' : (Nat.log 2 t:ℚ)*(thinBands t g K).card ≤ t := by
    unfold V at hcard
    linarith only [mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg (Nat.log 2 t)),
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg t)]
  exact_mod_cast he'

private lemma some_band {t : ℕ} (ht : 4096 ≤ Nat.log 2 t) :
    ∃ j K : ℕ, j ∈ Ico t (2*t) ∧ Nat.log 2 t ≤ K ∧
      t ≤ 2^201*K*(Nat.log 2 t)^12 ∧ 2^j < 4*(runStarts (2^j) K).card := by
  classical
  obtain ⟨K,hk,hl,he⟩ := almost_all_bands ht
  specialize he 1 K (by decide) (by omega) (by rw [one_mul])
  have h : (thinBands t 1 K).card < (Ico t (2*t)).card := by
    have hh := Nat.mul_le_mul_right (thinBands t 1 K).card ht
    have ht' := ht.trans (Nat.log_le_self _ _)
    rw [Nat.card_Ico]
    omega
  obtain ⟨j,hj,hno⟩ := exists_mem_notMem_of_card_lt_card h
  have H := lt_of_not_ge (show ¬4*(translatedStarts (2^j) 1 K).card ≤ 2^j from
    fun hu => hno (mem_filter.mpr ⟨hj,hu⟩))
  exact ⟨j,K,hj,hk,hl,H.trans_le (Nat.mul_le_mul_left _
    (card_le_card (filter_subset _ _)))⟩

private lemma exp_square {n : ℕ} (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

/-- On arbitrarily high bands the same length K works for more than a
quarter of starts and grows at least as (log₂ x + 2)^(d/(d+1)). -/
theorem power_runs (d N : ℕ) :
    ∃ j K : ℕ, N < j ∧ N < K ∧ (j+2)^d ≤ K^(d+1) ∧
      2^j < 4*(runStarts (2^j) K).card := by
  let b := 4096+300*d+N
  let L := (2:ℕ)^b
  let t := (2:ℕ)^L
  have hb : 4096 ≤ b := by unfold b; omega
  have hn : N < b := by unfold b; omega
  have hlog : Nat.log 2 t = L := Nat.log_pow (by decide : 1 < 2) L
  have hL : b < L := Nat.lt_two_pow_self
  obtain ⟨j,K,hj,hk,ht,hc⟩ := some_band (t:=t) (by rw [hlog]; omega)
  rw [hlog] at hk ht
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have hT : L < t := Nat.lt_two_pow_self
  refine ⟨j,K,by omega,by omega,?_,hc⟩
  have hk' : (2:ℕ)^L ≤ 2^(201+12*b)*K := by
    rw [pow_add,Nat.mul_comm 12 b,pow_mul 2 b]
    exact ht.trans_eq (Nat.mul_right_comm _ _ _)
  have hd : (203+12*b)*d + (201+12*b) ≤ L := by
    have h₁ : 203+12*b ≤ 13*b := by omega
    have h₂ : 13*(d+1) ≤ b := by unfold b; omega
    refine le_trans ?_ (exp_square (show 4 ≤ b by omega))
    nlinarith only [Nat.mul_le_mul_right d h₁,Nat.mul_le_mul_left b h₂,h₁]
  have hk'' : (2:ℕ)^((203+12*b)*d) ≤ K := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(201+12*b) by positivity)
    rw [← pow_add,Nat.mul_comm K]
    exact (Nat.pow_le_pow_right (by decide) hd).trans hk'
  have hj' : j+2 ≤ (2:ℕ)^(203+12*b)*K := by
    rw [show 203+12*b = 2+(201+12*b) by omega,pow_add, Nat.mul_assoc]
    exact (show j+2 ≤ 2^2*t by omega).trans (Nat.mul_le_mul_left _ hk')
  refine (Nat.pow_le_pow_left hj' d).trans ?_
  rw [mul_pow,← pow_mul,pow_succ' K d]
  exact Nat.mul_le_mul_right _ hk''

/-- Arbitrarily long runs of *consecutive* square windows with arbitrarily
many primes in every window, arbitrarily far out. -/
theorem consecutive_many_primes (M N k : ℕ) :
    ∃ n : ℕ, N < n ∧ ∀ i < M, k < (windowPrimes (n+i)).card := by
  obtain ⟨j,K,hj,hK,_,hc⟩ := power_runs 1 (M+N+10*k+4)
  have hcard : 0 < (runStarts (2^j) K).card :=
    Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hc.le)
  obtain ⟨n,hn⟩ := card_pos.mp hcard
  obtain ⟨hx,_,hp⟩ := mem_filter.mp hn
  refine ⟨n,((show N < j by omega).trans Nat.lt_two_pow_self).trans_le (mem_Ico.mp hx).1,?_⟩
  intro i hi
  have hh := hp i (mem_range.mpr (by omega))
  rw [Nat.log_pow (by decide : 1 < 2)] at hh
  have hs : j^2 ≤ 2^j := exp_square (by omega)
  have hb : 3*(j+2)*k < 2^j := by
    refine lt_of_lt_of_le ?_ hs
    nlinarith only [Nat.mul_le_mul_right (j+2) hj, Nat.zero_le (M*(j+2)), Nat.zero_le (N*(j+2)),
      Nat.zero_le (j*j), Nat.zero_le (k*j), Nat.zero_le k, Nat.zero_le j]
  exact Nat.lt_of_mul_lt_mul_left (hb.trans_le hh)

end Legendre.Oscillation
