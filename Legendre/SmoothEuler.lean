import Legendre.Mertens

/-! A finite reciprocal decomposition for the absolute Euler price. Only
the analytic constants are evaluated; no square indices are enumerated. -/
open Finset
namespace Legendre.LinearSieve.Factor.Switch.Euler
open Legendre.Rough

def H (N : ℕ) : ℚ := ∑ m ∈ Ioc 0 N, 1/(m:ℚ)

def part (j N : ℕ) : Finset ℕ :=
  (Ioc 0 N).filter (fun m => ∀p ∈ m.primeFactors, p ∈ through (2^j))

def largePrimes (j N : ℕ) := (Ioc (2^j) N).filter Nat.Prime

theorem H_mono : Monotone H := fun _ _ h => sum_le_sum_of_subset_of_nonneg
  (Ioc_subset_Ioc_right h) (fun _ _ _ => by positivity)

private theorem div_weight {p : ℕ} (hp : 0 < p) (N : ℕ) :
    (∑ m ∈ Ioc 0 N with p ∣ m, 1/(m:ℚ)) = (1/(p:ℚ))*H (N/p) := by
  let I := Ioc 0 (N/p)
  have he : I.image (p * ·) = (Ioc 0 N).filter (p ∣ ·) := by
    ext m
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      obtain ⟨hd0,hdN⟩ := mem_Ioc.mp hd
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp hd0,(Nat.mul_comm d p) ▸
        (Nat.le_div_iff_mul_le hp).mp hdN⟩,dvd_mul_right _ _⟩
    · intro hm
      obtain ⟨hi,hd⟩ := mem_filter.mp hm
      obtain ⟨d,rfl⟩ := hd
      obtain ⟨hd0,hdN⟩ := mem_Ioc.mp hi
      exact mem_image.mpr ⟨d,mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hd0,
        (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_comm p d) ▸ hdN)⟩,rfl⟩
  have inj : Set.InjOn (p * ·) (↑I : Set ℕ) := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  rw [←he,sum_image inj,H,mul_sum]
  exact sum_congr rfl fun d _ => by rw [Nat.cast_mul]; ring

/-- Only one charge is needed for each nonsmooth integer; overcounting
large prime divisors is in the favorable direction. -/
theorem split (j N : ℕ) :
    H N ≤ (∑ m ∈ part j N, 1/(m:ℚ)) +
      ∑ p ∈ largePrimes j N, (1/(p:ℚ))*H (N/p) := by
  let A := Ioc 0 N
  let G := part j N
  let R := largePrimes j N
  have sub : G ⊆ A := filter_subset _ _
  have missing {m : ℕ} (hm : m ∈ A \ G) : ∃ p ∈ R, p ∣ m := by
    obtain ⟨inA,notG⟩ := mem_sdiff.mp hm
    have h : ¬ ∀p ∈ m.primeFactors, p ∈ through (2^j) := fun h =>
      notG (mem_filter.mpr ⟨inA,h⟩)
    push_neg at h
    obtain ⟨p,hp,hn⟩ := h
    obtain ⟨pr,div,mpos⟩ := Nat.mem_primeFactors.mp hp
    have pm := Nat.le_of_dvd (by omega : 0 < m) div
    have pl : 2^j < p := lt_of_not_ge (fun q => hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,q⟩,pr⟩))
    exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨pl,pm.trans (mem_Ioc.mp inA).2⟩,pr⟩,div⟩
  have unpaid (m : ℕ) (hm : m ∈ A \ G) :
      1/(m:ℚ) ≤ ∑ p ∈ R, if p ∣ m then 1/(m:ℚ) else 0 := by
    obtain ⟨p,hp,div⟩ := missing hm
    have hh := single_le_sum (f:=fun d => if d ∣ m then 1/(m:ℚ) else 0)
      (fun _ (_h : _ ∈ R) => by dsimp only; split <;> positivity) hp
    simpa only [if_pos div] using hh
  have upper (p : ℕ) (hp : p ∈ R) :
      (∑ m ∈ A \ G, if p ∣ m then 1/(m:ℚ) else 0) ≤ (1/(p:ℚ))*H (N/p) := by
    rw [← div_weight (mem_filter.mp hp).2.pos, sum_filter]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by split <;> positivity)
  have bound : (∑ m ∈ A \ G, 1/(m:ℚ)) ≤ ∑ p ∈ R, (1/(p:ℚ))*H (N/p) := by
    apply (sum_le_sum unpaid).trans
    rw [sum_comm]
    exact sum_le_sum upper
  have he : (∑ m ∈ A \ G, 1/(m:ℚ))+(∑ m ∈ G, 1/(m:ℚ)) = H N := sum_sdiff sub
  dsimp only [H] at *
  linarith only [he,bound]

end Legendre.LinearSieve.Factor.Switch.Euler

/-! A short exact rational quadrature for the absolute Euler price. -/
open Finset
namespace Legendre.LinearSieve.Factor.Switch.Euler
open Legendre.Rough

private def bin (m i : ℕ) := (Ioc (2^(i*m)) (2^((i+1)*m))).filter Nat.Prime
private def cost (i : ℕ) : ℚ := (100001/100000)*((347/500)*(172-i:ℕ)+1/100000)/i

private theorem cell {m i : ℕ} (hm : 1000000 ≤ m) (hlo : 64 ≤ i) (hi : i < 172) :
    (∑ p ∈ bin m i, (1/(p:ℚ))*H (2^(172*m)/p)) ≤ cost i*m := by
  let R := bin m i
  have hr (p : ℕ) (h : p ∈ R) : p.Prime ∧ 2^(i*m)<p ∧ p≤2^((i+1)*m) :=
    ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩
  have h₀ : 0 < i*m := Nat.mul_pos (by omega) (by omega)
  have h₁ : i*m ≤ (i+1)*m := Nat.mul_le_mul_right _ (by omega)
  have hs := FactorShell.reciprocal h₀ h₁ hr
  have diff : (i+1)*m-i*m+2 = m+2 := by rw [add_mul,one_mul]; omega
  rw [diff] at hs
  have mpos : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have ipos : 0 < (i:ℚ) := by exact_mod_cast (show 0 < i by omega)
  have mf : (1000000:ℚ) ≤ m := by exact_mod_cast hm
  have hs' : (∑ p ∈ R, 1/(p:ℚ)) ≤ (100001/100000)/i := by
    refine hs.trans ?_
    push_cast
    rw [div_le_div_iff₀ (mul_pos ipos mpos) ipos]
    nlinarith only [mul_le_mul_of_nonneg_right mf ipos.le]
  let K : ℚ := (347/500)*(172-i:ℕ)+1/100000
  have cap (p : ℕ) (hp : p ∈ R) : H (2^(172*m)/p) ≤ K*m := by
    have d : 2^(172*m)/p ≤ 2^((172-i)*m) := by
      have hh : 2^(172*m)/p ≤ 2^(172*m)/2^(i*m) := Nat.div_le_div_left (hr p hp).2.1.le (by positivity)
      apply hh.trans
      rw [show 172*m = (172-i)*m+i*m by rw [←add_mul,Nat.sub_add_cancel hi.le],
        pow_add,Nat.mul_div_cancel _ (by positivity : 0<(2:ℕ)^(i*m))]
    have h := (H_mono d).trans (Mertens.harmonic_dyadic_upper _)
    change H _ ≤ _
    refine h.trans ?_
    dsimp only [K]
    push_cast
    linarith only [mf]
  have pay : (∑ p ∈ R, (1/(p:ℚ))*H (2^(172*m)/p)) ≤
      (∑ p ∈ R,1/(p:ℚ))*(K*m) := by
    rw [sum_mul]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (cap p hp) (by positivity)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  exact pay.trans ((mul_le_mul_of_nonneg_right hs' (mul_nonneg hK mpos.le)).trans_eq (by
    unfold K cost; ring))

private theorem cum (m L : ℕ) (f : ℕ → ℚ) :
    (∑ p ∈ largePrimes (64*m) (2^((64+L)*m)), f p) =
      ∑ i ∈ range L, ∑ p ∈ bin m (64+i), f p := by
  induction L with
  | zero => simp [largePrimes]
  | succ L ih =>
    let a := 2^(64*m)
    let b := 2^((64+L)*m)
    let c := 2^((64+L.succ)*m)
    have hab : a ≤ b := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right m (by omega))
    have hbc : b ≤ c := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right m (by omega))
    have eq : largePrimes (64*m) c = (largePrimes (64*m) b) ∪ bin m (64+L) := by
      ext p
      simp only [largePrimes,bin,mem_union,mem_filter,mem_Ioc]
      change (a<p ∧ p≤c) ∧ p.Prime ↔ ((a<p ∧ p≤b) ∧ p.Prime) ∨ ((b<p ∧ p≤c) ∧ p.Prime)
      constructor
      · rintro ⟨⟨h0,h1⟩,hp⟩
        rcases le_or_gt p b with h | h <;> aesop
      · rintro (⟨⟨h0,h1⟩,hp⟩|⟨⟨h0,h1⟩,hp⟩)
        · exact ⟨⟨h0,h1.trans hbc⟩,hp⟩
        · exact ⟨⟨hab.trans_lt h0,h1⟩,hp⟩
    have dis : Disjoint (largePrimes (64*m) b) (bin m (64+L)) := by
      refine disjoint_left.mpr fun p hp h => ?_
      exact (mem_Ioc.mp (mem_filter.mp h).1).1.not_ge (mem_Ioc.mp (mem_filter.mp hp).1).2
    rw [show 2^((64+L.succ)*m)=c from rfl,eq,sum_union dis,sum_range_succ,←ih]

private theorem quadrature : (∑ i ∈ range 108,cost (64+i)) ≤ 4365/100 := by decide +kernel

/-- A bound for the reciprocal contribution of all nonsmooth terms. -/
theorem charge {m : ℕ} (hm : 1000000 ≤ m) :
    (∑ p ∈ largePrimes (64*m) (2^(172*m)), (1/(p:ℚ))*H (2^(172*m)/p)) ≤ (4365/100)*m := by
  rw [show 172*m = (64+108)*m from rfl, cum]
  apply le_trans (sum_le_sum (g:=fun i => cost (64+i)*m) (fun i hi =>
    cell hm (by omega) (by have := mem_range.mp hi; omega)))
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right quadrature (Nat.cast_nonneg _)

end Legendre.LinearSieve.Factor.Switch.Euler
