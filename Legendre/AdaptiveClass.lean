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

/-- Use one CRT translation for all divisors coprime to the step.
The representative c is the last point of the class at or before a.
The shifted index b also aligns the endpoints of every quotient sum. -/
theorem progression_grid {a q : ℕ} (x r z : ℕ) (hq : 0 < q)
    (hqa : q ≤ a) (hr : Nat.Coprime r q) :
    ∃ (c b : ℕ) (f : ℕ → ℕ), c ≤ a ∧ a < c + q ∧ c ≤ q*b ∧
      (∀ d : ℕ, 0 < d → d ≤ z → Nat.Coprime d q → d ∣ q*b-c) ∧
      Set.InjOn f (↑(Ioc b (b+x)) : Set ℕ) ∧
      ∀ u ∈ Ioc b (b+x), f u ∈ Ioc a (a+x*q) ∧ f u ≡ r [MOD q] ∧
        ∀ p : ℕ, p.Prime → p ≤ z → (p ∣ f u ↔ Nat.Coprime p q ∧ p ∣ u) := by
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
  let P := (Icc 1 z).filter (fun d => Nat.Coprime d q)
  let M := ∏ d ∈ P, d
  have hzero : 0 < M := prod_pos (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).1)
  have hcM : Nat.Coprime q M :=
    Nat.Coprime.prod_right (fun _ h => (mem_filter.mp h).2.symm)
  obtain ⟨b₀,_,hsol⟩ := Nat.exists_mul_mod_eq_of_coprime c hcM hzero.ne'
  let b := b₀ + c*M
  have hcb : c ≤ q*b := (Nat.le_mul_of_pos_right c hzero).trans
    ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left b hq))
  have hsol' : q*b ≡ c [MOD M] := by
    unfold b Nat.ModEq
    rw [mul_add, ←mul_assoc q c,Nat.add_mul_mod_self_right]
    exact hsol
  have hdM : ∀ d : ℕ, 0 < d → d ≤ z → Nat.Coprime d q → d ∣ M := fun d hd hz hcop =>
    dvd_prod_of_mem id (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hz⟩,hcop⟩ : d ∈ P)
  let f := fun u : ℕ => c + (u-b)*q
  refine ⟨c,b,f,hc.1,hc.2,hcb,?_,?_,?_⟩
  · intro d hd hz hcop
    exact dvd_trans (hdM d hd hz hcop) ((Nat.modEq_iff_dvd' hcb).mp hsol'.symm)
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
  intro p hp hlu
  have hmod' : q * u ≡ f u [MOD M] := by
    have h := hsol'.add_right ((u-b)*q)
    rw [mul_comm (u-b), ← mul_add, Nat.add_sub_of_le hl.le] at h
    simpa only [f, mul_comm (u-b)] using h
  constructor
  · intro hd
    have hnd : ¬p ∣ q := by
      intro hq'
      have hpr := (hmod.dvd_iff hq').mp hd
      exact hp.not_dvd_one (hr.gcd_eq_one ▸ Nat.dvd_gcd hpr hq')
    have hcop := hp.coprime_iff_not_dvd.mpr hnd
    exact ⟨hcop,(hp.dvd_mul.mp ((hmod'.dvd_iff (hdM p hp.pos hlu hcop)).mpr hd)).resolve_left hnd⟩
  · rintro ⟨hcop,hd⟩
    exact (hmod'.dvd_iff (hdM p hp.pos hlu hcop)).mp (dvd_mul_of_dvd_right hd _)

/-- A common translation for all prime labels, uniform in the residue,
the step, the interval location and the length. -/
theorem progression_lift {a q : ℕ} (x r z : ℕ) (hq : 0 < q)
    (hqa : q ≤ a) (hr : Nat.Coprime r q) :
    ∃ (b : ℕ) (f : ℕ → ℕ), Set.InjOn f (↑(Ioc b (b+x)) : Set ℕ) ∧
      ∀ u ∈ Ioc b (b+x), f u ∈ Ioc a (a+x*q) ∧ f u ≡ r [MOD q] ∧
        ∀ p : ℕ, p.Prime → p ≤ z → p ∣ f u → p ∣ u := by
  obtain ⟨_,b,f,_,_,_,_,hi,h⟩ := progression_grid x r z hq hqa hr
  refine ⟨b,f,hi,fun u hu => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h u hu
  exact ⟨h₁,h₂,fun p hp hz hd => ((h₃ p hp hz).mp hd).2⟩

/-- Simultaneous adaptive prices on every reduced arithmetic progression
in a square window. The lower bound charges the complete squarefree loss. -/
theorem adaptive_class_cost : ∀ k s n a x q r : ℕ, 20000000 ≤ k → 176 ≤ s → s ≤ 500 →
    2^(1000000+s*k+k/1000000) ≤ x → n^2 ≤ a → a+x*q ≤ n^2+2*n → n ≤ x*2^(79*k) →
    0 < q → Nat.Coprime r q → ∃ A : Finset ℕ,
    let S := through (2^(40*k))
    let M := (x:ℚ)*density S
    (∀ m ∈ A, m ∈ Ioc a (a+x*q) ∧ m ≡ r [MOD q] ∧ Squarefree m ∧ ∀ p ∈ S, ¬p ∣ m) ∧
    (1 - coarseFee true s - 1/10000)*M ≤ A.card ∧ ∀ t p : ℕ, t+2 ≤ s → p.Prime →
      p ≤ 2^(t*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤ (1+coarseFee false (s-t)) * M / p := by
  have h := adaptive_slice_cost
  intro k s n a x q r hk hs0 hs1 hx hlo hhi hn hq hr
  have hs2 := Nat.mul_le_mul_right k hs0
  have hx' : 2^(176*k) ≤ x :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hx
  have hxl : 2 ≤ x :=
    (show (2:ℕ)^1 ≤ 2^(176*k) from Nat.pow_le_pow_right (by decide) (by omega)).trans hx'
  have hqa : q ≤ a := by
    have := Nat.mul_le_mul_right q hxl
    have := Nat.le_self_pow (by decide : 2 ≠ 0) n
    omega
  have hz : (2:ℕ)^(40*k) ≤ 2^(s*k) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨b,f,hf,hs⟩ := progression_lift x r (2^(s*k)) hq hqa hr
  obtain ⟨hroot,hchild⟩ := h k s b x (by omega) (by omega) hs1 hx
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

/-- Choose one scale for the main sieve, its quotient estimates, and the
squarefree correction. The available number of positions has logarithm in
the range [s k + k/10^6, (s + 1/20) k]; the window index has logarithm below b k. -/
theorem choose_scale {n x s b u v : ℕ} (hs : 0 < s) (hcap : s ≤ 500) (hv : 0 < v)
    (hw : (1000000+20020000*s)*v ≤ 10000000000*u)
    (hmax : (20*s+1)*v ≤ 20*b*u) (hb : b ≤ s+79)
    (hn : 10^10 ≤ Nat.log 2 n) (hx : n^u ≤ x^v) :
    ∃ k T : ℕ, 20000000 ≤ k ∧ 2^(1000000+s*k+k/1000000) ≤ x ∧ s*k ≤ Nat.log 2 x ∧
      n ≤ x * 2^(79*k) ∧ n < 2^(b*k) ∧ x < 2^T ∧ 20*T ≤ (20*s+1)*k := by
  let B := 1000000+20020000*s
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : u ≠ 0 := by
    have : 0 < (1000000+20020000*s)*v := by positivity
    omega
  have hl : 2^B ≤ x := by
    -- work with E = ⌊log₂ n⌋ itself: the kernel will not evaluate 2^(10^10)
    obtain ⟨E, hE, hEn⟩ : ∃ E, 10^10 ≤ E ∧ 2^E ≤ n :=
      ⟨Nat.log 2 n, hn, Nat.pow_log_le_self 2 hn0⟩
    apply (Nat.pow_le_pow_iff_left hv.ne').mp
    rw [← pow_mul]
    apply le_trans _ ((Nat.pow_le_pow_left hEn u).trans hx)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (hw.trans (Nat.mul_le_mul_right u hE))
  -- keep k/10^6 bits of the logarithm for the logarithmic reserve of the profile
  let k := (Nat.log 2 x - 1000000)*1000000/(1000000*s+1)
  have hB : B ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hl
  have hd : 0 < 1000000*s+1 := by omega
  have hk : 20019979 ≤ k := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    unfold B at hB
    omega
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hl
  have hm1 : k*(1000000*s+1) ≤ (Nat.log 2 x - 1000000)*1000000 := Nat.div_mul_le_self _ _
  have hm2 : (Nat.log 2 x - 1000000)*1000000 < (k+1)*(1000000*s+1) := by
    rw [Nat.add_mul, one_mul]
    exact Nat.lt_div_mul_add hd
  have e1 : k*(1000000*s+1) = 1000000*(s*k) + k := by ring
  have e2 : (k+1)*(1000000*s+1) = 1000000*(s*k) + 1000000*s + k + 1 := by ring
  rw [e1] at hm1
  rw [e2] at hm2
  have hkl : 1000000+s*k+k/1000000 ≤ Nat.log 2 x := by
    unfold B at hB
    omega
  let T := 1000000+s*k+s+k/1000000+1
  have hku : Nat.log 2 x + 1 ≤ T := by
    dsimp [T]
    unfold B at hB
    omega
  have ht : 20*T ≤ (20*s+1)*k := by
    dsimp only [T]
    rw [add_mul,one_mul,mul_assoc]
    omega
  have hlo : 2^(1000000+s*k+k/1000000) ≤ x := Nat.pow_le_of_le_log hp.ne' hkl
  have hhi : x < 2^T := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).trans_le
    (Nat.pow_le_pow_right (by decide) hku)
  have hr : n < 2^(b*k) := by
    apply (Nat.pow_lt_pow_iff_left hu).mp
    apply lt_of_lt_of_le (hx.trans_lt (Nat.pow_lt_pow_left hhi hv.ne'))
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 20)
    calc
      _ = 20*T*v := by ring
      _ ≤ (20*s+1)*k*v := Nat.mul_le_mul_right _ ht
      _ = (20*s+1)*v*k := by ring
      _ ≤ 20*b*u*k := Nat.mul_le_mul_right _ hmax
      _ = _ := by ring
  refine ⟨k,T,by omega,hlo,by omega,?_,hr,hhi,ht⟩
  apply hr.le.trans
  refine le_trans ?_ (Nat.mul_le_mul_right (2^(79*k)) hlo)
  rw [← pow_add]
  have hbk := Nat.mul_le_mul_right k hb
  rw [add_mul] at hbk
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Legendre.LinearSieve
