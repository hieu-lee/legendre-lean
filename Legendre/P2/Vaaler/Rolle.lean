-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Vaaler/Rolle.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Vaaler.CriticalBound
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic

/-!
# Rolle's theorem for the Vaaler interpolation contacts

This module formalizes the sign argument in the pointwise error section of
R4/VAALER_PROOF.md, including the multiplicity issue at the interpolation nodes.
-/

namespace Legendre.P2.Vaaler

open Set Filter
open scoped Topology


/-- Consecutive zeros of a continuous function contribute a critical point between
them. Prescribed stationary members of the zero set count a second time. -/
private theorem count_contacts (f : ℝ → ℝ) (hcont : Continuous f)
    (s nodes stationary : Finset ℝ)
    (hcrit : ∀ x ∈ Ioo (0 : ℝ) 1, deriv f x = 0 → x ∈ s)
    (hint : ∀ x ∈ nodes, x ∈ Icc (0 : ℝ) 1)
    (hval : ∀ x ∈ nodes, f x = 0)
    (hsub : stationary ⊆ nodes) (hs : stationary ⊆ s) :
    nodes.card + stationary.card ≤ s.card + 1 := by
  classical
  have hbetween : nodes.card ≤ (s \ nodes).card + 1 := by
    apply Finset.card_le_sdiff_of_interleaved
    intro x hx y hy hxy _
    obtain ⟨z, hz, hdz⟩ := exists_deriv_eq_zero hxy hcont.continuousOn
      ((hval x hx).trans (hval y hy).symm)
    exact ⟨z, hcrit z ⟨(hint x hx).1.trans_lt hz.1, hz.2.trans_le (hint y hy).2⟩ hdz, hz⟩
  have hcap : stationary ⊆ s ∩ nodes :=
    fun x hx => Finset.mem_inter.mpr ⟨hs hx, hsub hx⟩
  have hcards := Finset.card_le_card hcap
  have hsum := Finset.card_sdiff_add_card_inter s nodes
  omega

/-- Local extrema at all zeros prevent a sign change across a connected interval,
provided none of the zeros has vanishing second derivative. -/
private theorem nonneg_of_simple_contacts (f : ℝ → ℝ) (hcont : Continuous f)
    (h0 : f 0 = 0) (h1 : 0 < f 1)
    (hcrit : ∀ x ∈ Ioo (0 : ℝ) 1, f x = 0 →
      deriv f x = 0 ∧ deriv (deriv f) x ≠ 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := by
  let pos := interior {t | 0 ≤ f t}
  let neg := interior {t | f t ≤ 0}
  have hcover : Ioc 0 1 ⊆ pos ∪ neg := by
    intro x hx
    rcases lt_trichotomy 0 (f x) with h | h | h
    · left
      exact mem_interior_iff_mem_nhds.mpr <|
        (hcont.continuousAt.eventually (Ioi_mem_nhds h)).mono (fun _ h' => le_of_lt h')
    · have hx1 : x < 1 := lt_of_le_of_ne hx.2 (by rintro rfl; linarith)
      obtain ⟨hd, hdd⟩ := hcrit x ⟨hx.1, hx1⟩ h.symm
      rcases lt_or_gt_of_ne hdd with hn | hp
      · right
        apply mem_interior_iff_mem_nhds.mpr
        have hm := isLocalMax_of_deriv_deriv_neg hn hd (hcont.continuousAt (x := x))
        change ∀ᶠ t in 𝓝 x, f t ≤ 0
        simpa [IsLocalMax, IsMaxFilter, h.symm] using hm
      · left
        apply mem_interior_iff_mem_nhds.mpr
        have hm := isLocalMin_of_deriv_deriv_pos hp hd (hcont.continuousAt (x := x))
        change ∀ᶠ t in 𝓝 x, 0 ≤ f t
        simpa [IsLocalMin, IsMinFilter, h.symm] using hm
    · right
      exact mem_interior_iff_mem_nhds.mpr <|
        (hcont.continuousAt.eventually (Iio_mem_nhds h)).mono (fun _ h' => le_of_lt h')
  have hdis : Ioc 0 1 ∩ (pos ∩ neg) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x ⟨hx, hp, hn⟩
    have heq : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hp, mem_interior_iff_mem_nhds.mp hn]
        with t ht ht' using le_antisymm ht' ht
    have hz := heq.self_of_nhds
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 (by rintro rfl; linarith)
    apply (hcrit x ⟨hx.1, hx1⟩ hz).2
    simpa using heq.deriv.deriv_eq
  rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Ioc pos neg
      isOpen_interior isOpen_interior hcover hdis with hpos | hneg
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx'
    · exact h0.ge
    · exact interior_subset (s := {t | 0 ≤ f t}) (hpos ⟨hx', hx.2⟩)
  · have hn : f 1 ≤ 0 := interior_subset (s := {t | f t ≤ 0}) <|
      hneg (show (1 : ℝ) ∈ Ioc 0 1 from ⟨by norm_num, le_rfl⟩)
    linarith

/-- Nonnegativity of the lower-envelope error from its grid interpolation data
and the sharp bound on the critical points of a trigonometric polynomial. -/
theorem nonneg_of_grid_contacts (K : ℕ) (f : ℝ → ℝ) (hcont : Continuous f)
    (h0 : f 0 = 0) (h1 : 0 < f 1)
    (hval : ∀ j : ℕ, 1 ≤ j → j ≤ K → f ((j : ℝ) / ((K : ℝ) + 1)) = 0)
    (hder : ∀ j : ℕ, 1 ≤ j → j ≤ K → deriv f ((j : ℝ) / ((K : ℝ) + 1)) = 0)
    (hc : CriticalBound K f) : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := by
  classical
  obtain ⟨s, hcrit, hcard, hsimple⟩ := hc
  let gridPoint (j : ℕ) := (j : ℝ) / ((K : ℝ) + 1)
  let g := (Finset.Icc 1 K).image gridPoint
  have hden : 0 < (K : ℝ) + 1 := by positivity
  have hginj : Function.Injective gridPoint := by
    intro i j hij
    dsimp [gridPoint] at hij
    exact_mod_cast (div_left_inj' hden.ne').mp hij
  have hgcard : g.card = K := by
    rw [Finset.card_image_of_injective _ hginj, Nat.card_Icc]
    omega
  have hgrid (x : ℝ) (hx : x ∈ g) :
      x ∈ Ioo (0 : ℝ) 1 ∧ f x = 0 ∧ deriv f x = 0 := by
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hjpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hjle : (j : ℝ) ≤ K := by exact_mod_cast hj2
    exact ⟨⟨div_pos hjpos hden, (div_lt_one hden).mpr (by linarith)⟩,
      hval j hj1 hj2, hder j hj1 hj2⟩
  have hg0 : 0 ∉ g := fun h => (lt_irrefl (0 : ℝ)) (hgrid 0 h).1.1
  let nodes := insert (0 : ℝ) g
  have hncard : nodes.card = K + 1 := by simp [nodes, hg0, hgcard]
  have hsub : g ⊆ nodes := Finset.subset_insert _ _
  have hs : g ⊆ s := fun x hx => hcrit x (hgrid x hx).1 (hgrid x hx).2.2
  have hnodes (x : ℝ) (hx : x ∈ nodes) : x ∈ Icc (0 : ℝ) 1 ∧ f x = 0 := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨⟨le_rfl, zero_le_one⟩, h0⟩
    · exact ⟨Ioo_subset_Icc_self (hgrid x hx).1, (hgrid x hx).2.1⟩
  have hcount := count_contacts f hcont s nodes g hcrit
    (fun x hx => (hnodes x hx).1) (fun x hx => (hnodes x hx).2) hsub hs
  have hfull : s.card = 2 * K := by omega
  apply nonneg_of_simple_contacts f hcont h0 h1
  intro x hx hz
  have hxn : x ∈ nodes := by
    by_contra hn
    have hc' := count_contacts f hcont s (insert x nodes) g hcrit
      (by intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Ioo_subset_Icc_self hx
          · exact (hnodes y hy).1)
      (by intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hz
          · exact (hnodes y hy).2)
      (hsub.trans (Finset.subset_insert _ _)) hs
    rw [Finset.card_insert_of_notMem hn] at hc'
    omega
  have hxg : x ∈ g := (Finset.mem_insert.mp hxn).resolve_left hx.1.ne'
  exact ⟨(hgrid x hxg).2.2, hsimple hfull x (hs hxg)⟩

end Legendre.P2.Vaaler

