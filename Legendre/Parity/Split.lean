import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
A one-crossing decomposition of the **prime indicator**.
Expand the least-prime-factor recursion only while the extracted product
is at most D. The frontier carries a single rank comparison and unit-size
coefficients. In particular this identity introduces no divisor-count loss.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Legendre.PrimeTransfer

/-- At the root the next factor is capped at z; the empty quotient is
assigned a sentinel rank above every possible prime. -/
def rank (z d : ℕ) := if d = 1 then z+1 else d.minFac

def trunk (D : ℕ) := (Icc 1 D).filter Squarefree

private def layer (D z : ℕ) := (Ioc 1 (D*z)).filter fun d =>
  Squarefree d ∧ d/d.minFac ≤ D ∧ d.minFac ≤ z

def frontier (D z : ℕ) := (layer D z).filter (D < ·)

private def region (A : Finset ℕ) (B : ℕ) :=
  (A ×ˢ Icc 1 B).filter fun x => x.1 * x.2 ≤ B

private noncomputable def fee (F : ℕ → ℝ) (x : ℕ × ℕ) := (μ x.1 : ℝ) * F (x.1*x.2)

private theorem region_iff {d b B : ℕ} {A : Finset ℕ} (hd : 0 < d) :
    (d,b) ∈ region A B ↔ d ∈ A ∧ 0 < b ∧ d*b ≤ B := by
  simp only [region,mem_filter,mem_product,mem_Icc]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,
    fun h => ⟨⟨h.1,h.2.1,(Nat.le_mul_of_pos_left _ hd).trans h.2.2⟩,h.2.2⟩⟩

private theorem first {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (h : d = 1 ∨ p ≤ d.minFac) : (p*d).minFac = p := by
  have hn : 1 < p*d := hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hd)
  have hr := Nat.minFac_prime hn.ne'
  have hu := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p d)
  rcases hr.dvd_mul.mp (Nat.minFac_dvd _) with h₁ | h₂
  · exact (Nat.dvd_prime hp).mp h₁ |>.resolve_left hr.ne_one
  · rcases h with rfl | hl
    · exact (hr.ne_one (Nat.eq_one_of_dvd_one h₂)).elim
    · exact hu.antisymm (hl.trans (Nat.minFac_le_of_dvd hr.two_le h₂))

private def shift (x : ℕ × ℕ) := (x.2.minFac*x.1,x.2/x.2.minFac)
private def pull (x : ℕ × ℕ) := (x.1/x.1.minFac,x.1.minFac*x.2)

private theorem step {B D z : ℕ} (hD : D ≤ z) (hz : z ≤ B) (F : ℕ → ℝ)
    (x : ℕ × ℕ) (hx : x ∈ (region (trunk D) B).filter fun y => rank B y.2 < rank z y.1) :
    shift x ∈ ((region (layer D z) B).filter fun y => rank z y.1 ≤ rank B y.2) ∧
      pull (shift x) = x ∧ fee F x = -fee F (shift x) := by
  rcases x with ⟨d,b⟩
  obtain ⟨h,hlt⟩ := mem_filter.mp hx
  have h0 := (mem_product.mp (mem_filter.mp h).1).1
  obtain ⟨hd,hds⟩ := mem_filter.mp h0
  obtain ⟨hd0,hdD⟩ := mem_Icc.mp hd
  obtain ⟨_,hb,hprod⟩ := (region_iff hd0).mp h
  change rank B b < rank z d at hlt
  have htop : rank z d ≤ z+1 := by
    unfold rank
    split
    · exact le_rfl
    · exact (Nat.minFac_le hd0).trans (by omega)
  have hb1 : b ≠ 1 := by
    intro he
    rw [he,rank,ite_eq_left rfl] at hlt
    omega
  rw [rank,ite_eq_right hb1] at hlt
  let p := b.minFac
  have hp : p.Prime := Nat.minFac_prime hb1
  have hpz : p ≤ z := Nat.le_of_lt_succ (hlt.trans_le htop)
  have hdsplit : d = 1 ∨ p < d.minFac := by
    by_cases h : d = 1
    · exact Or.inl h
    · rw [rank,ite_eq_right h] at hlt
      exact Or.inr hlt
  have hf : (p*d).minFac = p := first hp hd0 (hdsplit.imp_right LT.lt.le)
  have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr fun hdiv =>
    hdsplit.elim (fun h => hp.ne_one (Nat.eq_one_of_dvd_one (h ▸ hdiv)))
      (fun h => h.not_ge (Nat.minFac_le_of_dvd hp.two_le hdiv))
  have hpd : 1 < p*d := hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hd0)
  have hpdiv : p*d/p = d := Nat.mul_div_cancel_left _ hp.pos
  have hpc : p*(b/p) = b := Nat.mul_div_cancel' (Nat.minFac_dvd b)
  have hpbc : p*d*(b/p) = d*b := by rw [mul_comm p d,mul_assoc,hpc]
  have hq : 0 < b/p := Nat.div_pos (Nat.minFac_le hb) hp.pos
  have hchild : p*d ∈ layer D z := by
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpd,?_⟩, (Nat.squarefree_mul hcop).mpr
      ⟨hp.squarefree,hds⟩,?_,?_⟩
    · rw [mul_comm]
      exact Nat.mul_le_mul hdD hpz
    · rwa [hf,hpdiv]
    · rwa [hf]
  change ((p*d,b/p) ∈ _) ∧ pull (p*d,b/p) = (d,b) ∧ fee F (d,b) = -fee F (p*d,b/p)
  refine ⟨mem_filter.mpr ⟨(region_iff (by omega)).mpr ⟨hchild,hq,hpbc.le.trans hprod⟩,?_⟩,?_,?_⟩
  · change rank z (p*d) ≤ rank B (b/p)
    rw [rank, ite_eq_right hpd.ne',hf,rank]
    split
    · omega
    · rename_i hne
      exact Nat.minFac_le_of_dvd (Nat.minFac_prime hne).two_le
        ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd b)))
  · simp only [pull,hf,hpdiv,hpc]
  · simp only [fee,hpbc,isMultiplicative_moebius.map_mul_of_coprime hcop,
      moebius_apply_prime hp,one_mul,Int.cast_neg,neg_mul,neg_neg]

private theorem back {B D z : ℕ}
    (x : ℕ × ℕ) (hx : x ∈ (region (layer D z) B).filter fun y => rank z y.1 ≤ rank B y.2) :
    pull x ∈ ((region (trunk D) B).filter fun y => rank B y.2 < rank z y.1) ∧
      shift (pull x) = x := by
  rcases x with ⟨e,c⟩
  obtain ⟨h,hle⟩ := mem_filter.mp hx
  obtain ⟨he,hs,hD,hz'⟩ := mem_filter.mp (mem_product.mp (mem_filter.mp h).1).1
  have he1 := (mem_Ioc.mp he).1
  obtain ⟨_,hc,hprod⟩ := (region_iff (by omega)).mp h
  let p := e.minFac
  let d := e/p
  have hp : p.Prime := Nat.minFac_prime he1.ne'
  have hd : 0 < d := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
  have heq : p*d = e := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hs' : Squarefree (p*d) := by rwa [heq]
  have ht : d ∈ trunk D := mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hD⟩,hs'.of_mul_right⟩
  have hf : (p*c).minFac = p := by
    change rank z e ≤ rank B c at hle
    apply first hp hc
    by_cases h1 : c = 1
    · exact Or.inl h1
    · rw [rank,ite_eq_right he1.ne',rank,ite_eq_right h1] at hle
      exact Or.inr hle
  have hpc : 1 < p*c := hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hc)
  have hpid : d*(p*c) ≤ B := by rw [←mul_assoc,mul_comm d p,heq]; exact hprod
  have hl : p < rank z d := by
    rw [rank]
    split
    · exact Nat.lt_succ_of_le hz'
    · rename_i hne
      have hpd : p ≤ d.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hne).two_le
        ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd e)))
      have hdvd := hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hs')
      exact lt_of_le_of_ne hpd fun he' => hdvd (he'.symm ▸ Nat.minFac_dvd d)
  change ((d,p*c) ∈ _) ∧ shift (d,p*c) = (e,c)
  refine ⟨mem_filter.mpr ⟨(region_iff hd).mpr ⟨ht,by omega,hpid⟩,?_⟩,?_⟩
  · change rank B (p*c) < rank z d
    rwa [rank,ite_eq_right hpc.ne',hf]
  · simp only [shift,hf,heq,Nat.mul_div_cancel_left _ hp.pos]


private theorem unpack (A : Finset ℕ) (B : ℕ) (hA : ∀ d ∈ A, 0 < d)
    (G : ℕ → ℕ → ℝ) :
    (∑ x ∈ region A B, G x.1 x.2) = ∑ d ∈ A, ∑ b ∈ Icc 1 (B/d), G d b := by
  rw [region,sum_filter,sum_product]
  refine sum_congr rfl fun d hd => ?_
  have h : (Icc 1 B).filter (fun b => d*b ≤ B) = Icc 1 (B/d) := by
    ext b
    rw [mem_filter,mem_Icc,mem_Icc,Nat.le_div_iff_mul_le (hA d hd),mul_comm b d]
    have := Nat.le_mul_of_pos_left b (hA d hd)
    omega
  rw [← h, sum_filter]

private noncomputable def admitted (B z : ℕ) (F : ℕ → ℝ) (d : ℕ) :=
  (μ d : ℝ) * ∑ b ∈ Icc 1 (B/d), if rank z d ≤ rank B b then F (d*b) else 0

private theorem sum_admitted (A : Finset ℕ) (B z : ℕ) (hA : ∀ d ∈ A, 0 < d) (F : ℕ → ℝ) :
    (∑ x ∈ region A B with rank z x.1 ≤ rank B x.2, fee F x) =
      ∑ d ∈ A, admitted B z F d := by
  rw [sum_filter]
  refine (unpack A B hA (fun d b => if rank z d ≤ rank B b then (μ d:ℝ)*F (d*b)
    else 0)).trans ?_
  simp only [admitted,mul_sum,mul_ite,mul_zero]

private theorem branches {D z : ℕ} (h0 : 1 ≤ D) (hD : D ≤ z) (f : ℕ → ℝ) :
    (∑ d ∈ trunk D, f d) + (∑ d ∈ frontier D z, f d) =
      f 1 + ∑ d ∈ layer D z, f d := by
  have h1 : 1 ∈ trunk D := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,squarefree_one⟩
  have he : (layer D z).filter (fun d => ¬D < d) = (trunk D).erase 1 := by
    ext d
    simp only [mem_filter,mem_erase,trunk,layer,mem_Ioc,mem_Icc]
    constructor
    · rintro ⟨⟨⟨hd,_⟩,hs,_⟩,h⟩
      exact ⟨hd.ne',⟨hd.le,by omega⟩,hs⟩
    · rintro ⟨h,⟨ha,hb⟩,hs⟩
      exact ⟨⟨⟨by omega,hb.trans (Nat.le_mul_of_pos_right _ (by omega))⟩,hs,
        (Nat.div_le_self _ _).trans hb,(Nat.minFac_le ha).trans (hb.trans hD)⟩,by omega⟩
  have hh := sum_filter_add_sum_filter_not (layer D z) (D < ·) f
  rw [he] at hh
  rw [← hh,← add_sum_erase _ _ h1,frontier]
  abel

private theorem root {B z : ℕ} (hz : 1 ≤ z) (hB : z ≤ B) (hZ : B ≤ z^2) (F : ℕ → ℝ) :
    admitted B z F 1 = F 1 + ∑ p ∈ Ioc z B with p.Prime, F p := by
  have he : (Icc 1 B).filter (fun b => rank z 1 ≤ rank B b) =
      insert 1 ((Ioc z B).filter Nat.Prime) := by
    ext p
    rw [mem_filter,mem_Icc,mem_insert,mem_filter,mem_Ioc,rank,ite_eq_left rfl,rank]
    by_cases h : p = 1
    · subst p
      simp [hB,hz.trans hB]
    rw [ite_eq_right h]
    constructor
    · rintro ⟨⟨hp,hp'⟩,hle⟩
      have hpP : p.Prime := by
        by_contra hn
        have hsq := Nat.minFac_sq_le_self hp hn
        exact (Nat.pow_lt_pow_left (show z < p.minFac from hle)
          (by decide : (2:ℕ) ≠ 0)).not_ge (hsq.trans (hp'.trans hZ))
      rw [hpP.minFac_eq] at hle
      exact Or.inr ⟨⟨hle,hp'⟩,hpP⟩
    · rintro (he | ⟨⟨ha,hb⟩,hp⟩)
      · exact (h he).elim
      · exact ⟨⟨hp.pos,hb⟩,hp.minFac_eq.symm ▸ ha⟩
  simp only [admitted, moebius_apply_one, Int.cast_one, one_mul, Nat.div_one]
  rw [←sum_filter,he,sum_insert]
  intro h
  have := (mem_Ioc.mp (mem_filter.mp h).1).1
  omega

/-- Truncated least-prime-factor expansion, grouped by the first
squarefree prefix which crosses D. The child coefficient is still μ. -/
theorem crossing {B D z : ℕ} (h0 : 1 ≤ D) (hD : D ≤ z) (hB : z ≤ B)
    (hZ : B ≤ z^2) (F : ℕ → ℝ) :
    F 1 + (∑ p ∈ Ioc z B with p.Prime, F p) =
      (∑ d ∈ trunk D, (μ d : ℝ) * ∑ b ∈ Icc 1 (B/d), F (d*b)) +
      ∑ d ∈ frontier D z, (μ d : ℝ) * ∑ b ∈ Icc 1 (B/d),
        if d.minFac ≤ rank B b then F (d*b) else 0 := by
  have htr : ∀ d ∈ trunk D, 0 < d := fun _ h => (mem_Icc.mp (mem_filter.mp h).1).1
  have hly : ∀ d ∈ layer D z, 0 < d := fun _ h =>
    (Nat.zero_lt_one.trans (mem_Ioc.mp (mem_filter.mp h).1).1)
  have he :
      (∑ x ∈ region (trunk D) B with rank B x.2 < rank z x.1, fee F x) =
      -(∑ x ∈ region (layer D z) B with rank z x.1 ≤ rank B x.2, fee F x) := by
    rw [←sum_neg_distrib]
    refine sum_nbij' shift pull (fun x hx => (step hD hB F x hx).1)
      (fun x hx => (back x hx).1) (fun x hx => (step hD hB F x hx).2.1)
      (fun x hx => (back x hx).2) (fun x hx => (step hD hB F x hx).2.2)
  have hh := sum_filter_add_sum_filter_not (region (trunk D) B)
    (fun x => rank z x.1 ≤ rank B x.2) (fee F)
  simp only [not_le] at hh
  rw [he,sum_admitted _ _ _ htr,sum_admitted _ _ _ hly,
    show (∑ x ∈ region (trunk D) B, fee F x) =
      ∑ d ∈ trunk D, (μ d:ℝ)*∑ b ∈ Icc 1 (B/d), F (d*b) from by
        simp only [mul_sum]
        exact unpack _ _ htr (fun d b => (μ d:ℝ)*F (d*b))] at hh
  have hx : (∑ d ∈ frontier D z, (μ d:ℝ)*∑ b ∈ Icc 1 (B/d),
        if d.minFac ≤ rank B b then F (d*b) else 0) =
      ∑ d ∈ frontier D z, admitted B z F d := by
    refine sum_congr rfl fun d hd => ?_
    have hd' := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    simp only [admitted,rank,ite_eq_right hd'.ne']
    rfl
  rw [hx,← hh,←root (h0.trans hD) hB hZ]
  have hb := branches h0 hD (admitted B z F)
  linarith only [hb]

theorem frontier_bounds {D z d : ℕ} (hd : d ∈ frontier D z) :
    D < d ∧ d ≤ D*z := ⟨(mem_filter.mp hd).2,
      (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hd).1).1).2⟩

/-- A crossing after the first factor has size at most D², since its
last factor is the smallest extracted prime. -/
theorem frontier_sharp {D z d : ℕ} (hD : D^2 ≤ z) (hd : d ∈ frontier D z) :
    d ≤ z := by
  obtain ⟨hl,_,h₁,h₂⟩ := mem_filter.mp (mem_filter.mp hd).1
  have hn := (mem_Ioc.mp hl).1
  have hdiv := Nat.minFac_dvd d
  have hq : 0 < d/d.minFac :=
    Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_prime hn.ne').pos
  have he := Nat.mul_div_cancel' hdiv
  by_cases h : d/d.minFac = 1
  · rw [h,mul_one] at he
    exact he ▸ h₂
  have hp := Nat.minFac_le_of_dvd (show 2 ≤ d/d.minFac by omega)
    (Nat.div_dvd_of_dvd hdiv)
  exact he.symm.le.trans ((Nat.mul_le_mul (hp.trans h₁) h₁).trans (by rwa [←sq]))

end Legendre.PrimeTransfer
