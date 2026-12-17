import Legendre.Mesh

/-!
# Every translated subinterval

If all cells in a run meet the same prime-count threshold, every
translated interval inside the run satisfies a lower bound. Restrict
to the whole cells between its endpoints. At most two cells are lost,
which gives a uniform additive loss, independent of how many original
square windows the interval crosses.
-/

open Finset
namespace Legendre.Oscillation

private lemma cell_count {g x z y : ℕ} (hg : 0 < g) (hy : 0 < y)
    (hu : z+y ≤ (2*x)^2) :
    g*y < 4*x*((Ico ((g^2*z).sqrt+1) (g^2*(z+y)).sqrt).card + 2) := by
  let a := (g^2*z).sqrt
  let b := (g^2*(z+y)).sqrt
  let d := b+1-a
  have ha : a^2 ≤ g^2*z := Nat.sqrt_le' _
  have hb : g^2*(z+y) < (b+1)^2 := Nat.lt_succ_sqrt' _
  have hab : a ≤ b := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have hd : b+1 = a+d := by unfold d; omega
  have he : (b+1)^2 = a^2+d*(b+1+a) := by rw [hd]; ring
  have hw : g^2*y < d*(b+1+a) := by
    rw [Nat.mul_add,he] at hb
    omega
  have hl : a < g*(2*x) := Nat.sqrt_lt'.mpr (by
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_pos_left (show z < (2*x)^2 by omega) (by positivity))
  have hh : b ≤ g*(2*x) := by
    have hh' := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left (g^2) hu)
    rw [← mul_pow,sq (g*(2*x)),Nat.sqrt_eq] at hh'
    exact hh'
  apply Nat.lt_of_mul_lt_mul_left (a := g)
  change g*(g*y) < g*(4*x*((Ico (a+1) b).card+2))
  rw [← Nat.mul_assoc,← sq,Nat.card_Ico]
  refine hw.trans_le ?_
  have hd' : d ≤ b-(a+1)+2 := by omega
  have hu' : b+1+a ≤ 2*(g*(2*x)) := by omega
  exact (Nat.mul_le_mul hd' hu').trans_eq (by ring)

private lemma inner_sum {g x L z y : ℕ} (hg : 0 < g)
    (hs : ∀ i ∈ Ico ((g^2*z).sqrt+1) (g^2*(z+y)).sqrt,
      x ≤ 3*g*L*(cellPrimes g i).card) :
    (Ico ((g^2*z).sqrt+1) (g^2*(z+y)).sqrt).card*x ≤
      3*g*L*((Ioo z (z+y)).filter Nat.Prime).card := by
  let I := Ico ((g^2*z).sqrt+1) (g^2*(z+y)).sqrt
  let F := (Ioo z (z+y)).filter Nat.Prime
  let f (p : ℕ) := (g^2*p).sqrt
  have hi (i : ℕ) (h : i ∈ I) : cellPrimes g i = F.filter (fun p => f p = i) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp h
    have hi' : 0 < i := by omega
    ext p
    rw [cellPrimes,mem_filter,mem_cell_sqrt hg hi',mem_filter]
    constructor
    · rintro ⟨h₁,h₂⟩
      have hh : g^2*z < g^2*p ∧ g^2*p < g^2*(z+y) := by
        have h₃ := (Nat.lt_succ_sqrt' (g^2*z)).trans_le (Nat.pow_le_pow_left hl 2)
        have h₄ := (Nat.pow_le_pow_left hu 2).trans (Nat.sqrt_le' _)
        obtain ⟨ha,hb⟩ := Nat.eq_sqrt'.mp h₁.symm
        exact ⟨h₃.trans_le ha,hb.trans_le h₄⟩
      exact ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨Nat.lt_of_mul_lt_mul_left hh.1,
        Nat.lt_of_mul_lt_mul_left hh.2⟩,h₂⟩,h₁⟩
    · exact fun h => ⟨h.2,(mem_filter.mp h.1).2⟩
  have H := sum_le_sum hs
  rw [sum_const,smul_eq_mul,← mul_sum] at H
  refine H.trans (Nat.mul_le_mul_left _ ?_)
  rw [sum_congr rfl (fun i h => congrArg card (hi i h))]
  have h := sum_fiberwise_eq_sum_filter F I f (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at h
  exact h.le.trans (card_le_card (filter_subset _ _))

/-- The subinterval is open at each end. The strict additive bound
already forces a prime when g*y ≥ 8*x. The second clause supplies a
uniform number of primes proportional to the interval length. -/
theorem translated {g x L n K z y : ℕ} (hg : 0 < g) (hn : n+K ≤ 2*x)
    (hs : ∀ i ∈ Ico (g*n) (g*(n+K)), x ≤ 3*g*L*(cellPrimes g i).card)
    (hz : n^2 ≤ z) (hy : 0 < y) (hu : z+y ≤ (n+K)^2) :
    g*y < 8*x+12*g*L*((Ioo z (z+y)).filter Nat.Prime).card ∧
    (8*x ≤ g*y → y ≤ 36*L*((Ioo z (z+y)).filter Nat.Prime).card) := by
  let I := Ico ((g^2*z).sqrt+1) (g^2*(z+y)).sqrt
  let C := ((Ioo z (z+y)).filter Nat.Prime).card
  have hh : I ⊆ Ico (g*n) (g*(n+K)) := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    have h₁ : g*n ≤ (g^2*z).sqrt :=
      Nat.le_sqrt'.mpr (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hz)
    have h₂ : (g^2*(z+y)).sqrt ≤ g*(n+K) := by
      have h := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left (g^2) hu)
      rw [← mul_pow,sq (g*(n+K)),Nat.sqrt_eq] at h
      exact h
    exact mem_Ico.mpr ⟨by omega,hb.trans_le h₂⟩
  have ha : g*y < 4*x*(I.card+2) :=
    cell_count hg hy (hu.trans (Nat.pow_le_pow_left hn _))
  have hb : I.card*x ≤ 3*g*L*C := inner_sum hg (fun i hi => hs i (hh hi))
  constructor
  · change g*y < 8*x+12*g*L*C
    nlinarith only [ha,hb]
  · intro hm
    have hi : 1 ≤ I.card := by
      by_contra h
      rw [show I.card = 0 by omega] at ha
      omega
    change y ≤ 36*L*C
    apply Nat.le_of_mul_le_mul_left _ hg
    nlinarith only [Nat.mul_le_mul_right x hi,ha,hb]

end Legendre.Oscillation
