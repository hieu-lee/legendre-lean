import Legendre.APLoss
import Legendre.SliceCost

/-!
# Simultaneous costs in every reduced arithmetic progression

Use one translation of the index interval to capture every divisibility
test at once. For primes dividing the step the actual hit is impossible;
for all other primes, a single Chinese-remainder calculation aligns the
entire progression. Second-layer losses are charged only after transport.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough

/-- A common translation for all prime labels, uniform in the residue,
the step, the interval location and the length. -/
theorem progression_lift {a q : ℕ} (x r z : ℕ) (hq : 0 < q)
    (hqa : q ≤ a) (hr : Nat.Coprime r q) :
    ∃ (b : ℕ) (f : ℕ → ℕ), Set.InjOn f (↑(Ioc b (b+x)) : Set ℕ) ∧
      ∀ u ∈ Ioc b (b+x), f u ∈ Ioc a (a+x*q) ∧ f u ≡ r [MOD q] ∧
        ∀ p : ℕ, p.Prime → p ≤ z → p ∣ f u → p ∣ u := by
  let c := r % q + (a - r % q) / q * q
  have hc : c ≤ a ∧ a < c + q := by
    have h₀ := Nat.mod_lt r hq
    have h₁ := Nat.div_mul_le_self (a - r % q) q
    have h₂ := Nat.lt_div_mul_add (a := a-r%q) hq
    unfold c
    omega
  have hcr : c ≡ r [MOD q] := by
    unfold c Nat.ModEq
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  let P := (through z).filter (fun p => ¬ p ∣ q)
  let M := ∏ p ∈ P, p
  have hMP : ∀ p ∈ P, p.Prime :=
    fun p h => (mem_filter.mp (mem_filter.mp h).1).2
  have hzero : 0 < M := prod_pos (fun p h => (hMP p h).pos)
  have hcM : Nat.Coprime q M := by
    apply Nat.Coprime.prod_right
    intro p h
    exact ((hMP p h).coprime_iff_not_dvd.mpr (mem_filter.mp h).2).symm
  obtain ⟨b,_,hsol⟩ := Nat.exists_mul_mod_eq_of_coprime c hcM hzero.ne'
  let f := fun u : ℕ => c + (u-b)*q
  refine ⟨b, f, ?_, ?_⟩
  · intro u hu v hv he
    have h₁ := (mem_Ioc.mp (mem_coe.mp hu)).1
    have h₂ := (mem_Ioc.mp (mem_coe.mp hv)).1
    have h₃ := Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel he)
    omega
  intro u hu
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hu
  have hmod : f u ≡ r [MOD q] := by
    unfold f Nat.ModEq
    rw [Nat.add_mul_mod_self_right]
    exact hcr
  refine ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hmod, ?_⟩
  · have h := Nat.mul_le_mul_right q (show 1 ≤ u-b by omega)
    rw [one_mul] at h
    unfold f
    omega
  · exact Nat.add_le_add hc.1 (Nat.mul_le_mul_right _ (by omega))
  intro p hp hlu hd
  have hnd : ¬p ∣ q := by
    intro hq'
    have hpr := (hmod.dvd_iff hq').mp hd
    exact hp.not_dvd_one (hr.gcd_eq_one ▸ Nat.dvd_gcd hpr hq')
  have hpP : p ∈ P := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hlu⟩,hp⟩,hnd⟩
  have hpm : p ∣ M := dvd_prod_of_mem id hpP
  have hmod' : q * u ≡ f u [MOD M] := by
    have h := (show q * b ≡ c [MOD M] from hsol).add_right ((u-b)*q)
    rw [mul_comm (u-b), ← mul_add, Nat.add_sub_of_le hl.le] at h
    simpa only [f, mul_comm (u-b)] using h
  exact (hp.dvd_mul.mp ((hmod'.dvd_iff hpm).mpr hd)).resolve_left hnd

/-- Simultaneous adaptive prices on every reduced arithmetic progression
in a square window. The lower bound charges the complete squarefree loss. -/
theorem adaptive_class_cost : ∃ H : ℕ, ∀ k n a x q r : ℕ, 1000000000 ≤ k →
    2^(H+202*k) ≤ x → n^2 ≤ a → a+x*q ≤ n^2+2*n → n ≤ x*2^(76*k) →
    0 < q → Nat.Coprime r q → ∃ A : Finset ℕ,
    let S := through (2^(40*k))
    let M := (x:ℚ)*density S
    (∀ m ∈ A, m ∈ Ioc a (a+x*q) ∧ m ≡ r [MOD q] ∧ Squarefree m ∧ ∀ p ∈ S, ¬p ∣ m) ∧
    (997/1000:ℚ)*M ≤ A.card ∧ ∀ j p : ℕ, j ≤ 30 → p.Prime →
      p ≤ 2^((195-5*j)*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤ sliceRate j * M / p := by
  obtain ⟨H,h⟩ := adaptive_slice_cost
  refine ⟨H, ?_⟩
  intro k n a x q r hk hx hlo hhi hn hq hr
  have hx' : 2^(202*k) ≤ x :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hx
  have hxl : 2 ≤ x :=
    (show (2:ℕ)^1 ≤ 2^(202*k) from Nat.pow_le_pow_right (by decide) (by omega)).trans hx'
  have hqa : q ≤ a := by
    have := Nat.mul_le_mul_right q hxl
    have := Nat.le_self_pow (by decide : 2 ≠ 0) n
    omega
  have hz : (2:ℕ)^(40*k) ≤ 2^(195*k) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨b,f,hf,hs⟩ := progression_lift x r (2^(195*k)) hq hqa hr
  obtain ⟨hroot,hchild⟩ := h k b x (by omega) hx
  let S := through (2^(40*k))
  let L := sift S b (b+x)
  let B := L.image f
  let A := B.filter Squarefree
  have hB : ∀ m ∈ B, m ∈ Ioc a (a+x*q) ∧ m ≡ r [MOD q] ∧ ∀ p ∈ S, ¬p ∣ m := by
    intro m hm
    obtain ⟨u,h,rfl⟩ := mem_image.mp hm
    obtain ⟨hu,hn⟩ := mem_filter.mp h
    obtain ⟨hpos,hmod,hdiv⟩ := hs u hu
    refine ⟨hpos,hmod,?_⟩
    intro p hp hd
    exact hn p hp (hdiv p (mem_filter.mp hp).2
      ((mem_Ioc.mp (mem_filter.mp hp).1).2.trans hz) hd)
  have he : B.card = L.card := by
    refine card_image_of_injOn ?_
    intro u hu v hv
    exact hf (mem_coe.mpr (mem_filter.mp (mem_coe.mp hu)).1)
      (mem_coe.mpr (mem_filter.mp (mem_coe.mp hv)).1)
  refine ⟨A,?_,?_,?_⟩
  · intro m hm
    obtain ⟨hm,hsq⟩ := mem_filter.mp hm
    obtain ⟨hi,hmod,hp⟩ := hB m hm
    exact ⟨hi,hmod,hsq,hp⟩
  · have hloss := ap_squarefree_loss hk hx' hlo hhi hn hq hr hB
    rw [he] at hloss
    have hm : 0 ≤ (x:ℚ)*density S := mul_nonneg (Nat.cast_nonneg x)
      (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
    dsimp only [A,L,S] at hloss hm ⊢
    linarith only [hroot,hloss,hm]
  · intro j p hj hp hu
    have hle : (195-5*j)*k ≤ 195*k := Nat.mul_le_mul_right k (Nat.sub_le _ _)
    have hP := hu.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
    have hh : A.filter (p ∣ ·) ⊆ (L.filter (p ∣ ·)).image f := by
      intro m hm
      obtain ⟨hA,hdiv⟩ := mem_filter.mp hm
      obtain ⟨u,h,rfl⟩ := mem_image.mp (mem_filter.mp hA).1
      have hl' := (hs u (mem_filter.mp h).1).2.2 p hp hP hdiv
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨h,hl'⟩,rfl⟩
    refine le_trans ?_ (hchild j p hj hp hu)
    exact_mod_cast (card_le_card hh).trans card_image_le

end Legendre.LinearSieve

