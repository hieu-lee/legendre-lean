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
theorem adaptive_class_cost : ∃ H : ℕ, ∀ k s n a x q r : ℕ, 1000000000 ≤ k → 202 ≤ s →
    2^(H+s*k) ≤ x → n^2 ≤ a → a+x*q ≤ n^2+2*n → n ≤ x*2^(76*k) →
    0 < q → Nat.Coprime r q → ∃ A : Finset ℕ,
    let S := through (2^(40*k))
    let M := (x:ℚ)*density S
    (∀ m ∈ A, m ∈ Ioc a (a+x*q) ∧ m ≡ r [MOD q] ∧ Squarefree m ∧ ∀ p ∈ S, ¬p ∣ m) ∧
    (1 - fee true s - 1/10000)*M ≤ A.card ∧ ∀ t p : ℕ, t+2 ≤ s → p.Prime →
      p ≤ 2^(t*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤ (1+fee false (s-t)) * M / p := by
  obtain ⟨H,h⟩ := adaptive_slice_cost
  refine ⟨H, ?_⟩
  intro k s n a x q r hk hs0 hx hlo hhi hn hq hr
  have hs2 := Nat.mul_le_mul_right k hs0
  have hx' : 2^(202*k) ≤ x :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hx
  have hxl : 2 ≤ x :=
    (show (2:ℕ)^1 ≤ 2^(202*k) from Nat.pow_le_pow_right (by decide) (by omega)).trans hx'
  have hqa : q ≤ a := by
    have := Nat.mul_le_mul_right q hxl
    have := Nat.le_self_pow (by decide : 2 ≠ 0) n
    omega
  have hz : (2:ℕ)^(40*k) ≤ 2^(s*k) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨b,f,hf,hs⟩ := progression_lift x r (2^(s*k)) hq hqa hr
  obtain ⟨hroot,hchild⟩ := h k s b x (by omega) (by omega) hx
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
    dsimp only [A,L,S] at hloss ⊢
    linarith only [hroot,hloss]
  · intro t p ht hp hu
    have hle : t*k ≤ s*k := Nat.mul_le_mul_right k (by omega)
    have hP := hu.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
    have hh : A.filter (p ∣ ·) ⊆ (L.filter (p ∣ ·)).image f := by
      intro m hm
      obtain ⟨hA,hdiv⟩ := mem_filter.mp hm
      obtain ⟨u,h,rfl⟩ := mem_image.mp (mem_filter.mp hA).1
      have hl' := (hs u (mem_filter.mp h).1).2.2 p hp hP hdiv
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨h,hl'⟩,rfl⟩
    refine le_trans ?_ (hchild t p ht hp hu)
    exact_mod_cast (card_le_card hh).trans card_image_le

/-- The window threshold for using `s` precision steps with overhead `H`. -/
def scaleThreshold (H s : ℕ) := 2^(2*(H+s*(1000000000+1000*(H+s))))

/-- Choose one scale for the main sieve, its quotient estimates, and the
squarefree correction. The available number of positions has logarithm in
the range [s k, (s + 1/1000) k]; the window index has logarithm below b k. -/
theorem choose_scale {n x H s b u v : ℕ} (hs : 0 < s) (hv : 0 < v) (hw : v ≤ 2*u)
    (hmax : (1000*s+1)*v ≤ 1000*b*u) (hb : b ≤ s+76)
    (hn : scaleThreshold H s ≤ n) (hx : n^u ≤ x^v) :
    ∃ k T : ℕ, 1000000000 ≤ k ∧ 2^(H+s*k) ≤ x ∧ s*k ≤ Nat.log 2 x ∧
      n ≤ x * 2^(76*k) ∧ n < 2^(b*k) ∧ x < 2^T ∧ 1000*T ≤ (1000*s+1)*k := by
  let B := H+s*(1000000000+1000*(H+s))
  have hl : 2^B ≤ x := by
    apply (Nat.pow_le_pow_iff_left hv.ne').mp
    rw [← pow_mul]
    apply le_trans _ ((Nat.pow_le_pow_left hn u).trans hx)
    change 2^(B*v) ≤ (2^(2*B))^u
    rw [← pow_mul, mul_comm 2 B, mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hw)
  let k := (Nat.log 2 x - H)/s
  have hB : B ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hl
  have hk : 1000000000 + 1000*(H+s) ≤ k := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    rw [mul_comm]
    unfold B at hB
    omega
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hl
  have hkl : H+s*k ≤ Nat.log 2 x := by
    have hm : k*s ≤ Nat.log 2 x-H := Nat.div_mul_le_self _ _
    rw [mul_comm] at hm
    unfold B at hB
    omega
  let T := H+s*k+s
  have hku : Nat.log 2 x + 1 ≤ T := by
    have hm : Nat.log 2 x-H < k*s+s := Nat.lt_div_mul_add hs
    rw [mul_comm] at hm
    dsimp [T]
    omega
  have ht : 1000*T ≤ (1000*s+1)*k := by
    dsimp only [T]
    rw [add_mul,one_mul,mul_assoc]
    omega
  have hlo : 2^(H+s*k) ≤ x := Nat.pow_le_of_le_log hp.ne' hkl
  have hhi : x < 2^T := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).trans_le
    (Nat.pow_le_pow_right (by decide) hku)
  have hr : n < 2^(b*k) := by
    apply (Nat.pow_lt_pow_iff_left (by omega : u ≠ 0)).mp
    apply lt_of_lt_of_le (hx.trans_lt (Nat.pow_lt_pow_left hhi hv.ne'))
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000)
    calc
      _ = 1000*T*v := by ring
      _ ≤ (1000*s+1)*k*v := Nat.mul_le_mul_right _ ht
      _ = (1000*s+1)*v*k := by ring
      _ ≤ 1000*b*u*k := Nat.mul_le_mul_right _ hmax
      _ = _ := by ring
  refine ⟨k,T,by omega,hlo,by omega,?_,hr,hhi,ht⟩
  apply hr.le.trans
  refine le_trans ?_ (Nat.mul_le_mul_right (2^(76*k)) hlo)
  rw [← pow_add]
  have hbk := Nat.mul_le_mul_right k hb
  rw [add_mul] at hbk
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Turn a lower count relative to the sieve density into an absolute count. -/
theorem count_of_cost {s k x d c : ℕ} {B : Finset ℕ}
    (hk : 1000000000 ≤ k) (hlog : s*k ≤ Nat.log 2 x)
    (hd : 139*40*d ≤ 100*c*s)
    (hcost : (x:ℚ)*density (through (2^(40*k))) ≤ d * (B.card : ℚ)) :
    x ≤ c * Nat.log 2 x * B.card := by
  have he : 1 ≤ (139/100:ℚ) * (40*(k:ℚ)) * density (through (2^(40*k))) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      Mertens.euler_lower (by omega : 1000000000 ≤ 40*k)
  have hq : (100:ℚ)*x ≤ 139*40*d*k*B.card := by
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg x),
      mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg k)]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 100)
  calc
    _ ≤ 139*40*d*k*B.card := by exact_mod_cast hq
    _ ≤ 100*c*s*k*B.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
    _ = 100 * (c * (s*k) * B.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog))

end Legendre.LinearSieve

