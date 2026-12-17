import Legendre.MaxShift.Strip
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

/-- Integer reciprocal denominator at signed offset `s` from tangent `ℓ`.
The truncation at zero has no effect on a positive retained dyadic box. -/
def ordinate (A : ℝ) (ℓ : ℕ) (s : ℤ) (k : ℕ) : ℕ :=
  (⌊Real.sqrt (A/ℓ)*Real.sqrt k⌋ + s).toNat

private lemma ordinate_mono (A : ℝ) (ℓ : ℕ) (s : ℤ) : Monotone (ordinate A ℓ s) := by
  intro i j hij
  apply Int.toNat_le_toNat
  apply add_le_add_left
  apply Int.floor_mono
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hij)) (Real.sqrt_nonneg _)

lemma ordinate_round (A : ℝ) (ℓ : ℕ) (s : ℤ) (k : ℕ) (h : 0 < ordinate A ℓ s k) :
    |(ordinate A ℓ s k:ℝ)-Real.sqrt (A/ℓ)*Real.sqrt k-s| ≤ 1 := by
  let x := Real.sqrt (A/ℓ)*Real.sqrt k
  have h₀ : 0 ≤ ⌊x⌋+s := (Int.pos_iff_toNat_pos.mpr h).le
  have h₁ : ((ordinate A ℓ s k:ℕ):ℤ) = ⌊x⌋+s := Int.toNat_of_nonneg h₀
  have h₂ : (ordinate A ℓ s k:ℝ) = (⌊x⌋:ℝ)+s := by exact_mod_cast h₁
  change |(ordinate A ℓ s k:ℝ)-x-s| ≤ 1
  rw [h₂,abs_le]
  constructor <;> linarith only [Int.lt_floor_add_one x,Int.floor_le x]

private theorem cut_interval {f : ℕ → ℕ} (hm : Monotone f) (lo hi U : ℕ) :
    ∃ a z, z ≤ hi ∧ (Ioc lo hi).filter (fun k => U < f k ∧ f k ≤ 2*U) = Ioc a z := by
  classical
  let S := (Ioc lo hi).filter (fun k => U < f k ∧ f k ≤ 2*U)
  by_cases hs : S.Nonempty
  · let m := S.min' hs
    let M := S.max' hs
    have hmin : m ∈ S := min'_mem S hs
    have hmax : M ∈ S := max'_mem S hs
    obtain ⟨hl,hu⟩ := mem_filter.mp hmin
    obtain ⟨hl',hu'⟩ := mem_filter.mp hmax
    obtain ⟨hm0,hm1⟩ := mem_Ioc.mp hl
    obtain ⟨hM0,hM1⟩ := mem_Ioc.mp hl'
    refine ⟨m-1,M,hM1,?_⟩
    change S = Ioc (m-1) M
    ext k
    constructor
    · intro hk
      have hm' : m ≤ k := min'_le S k hk
      exact mem_Ioc.mpr ⟨by omega,le_max' S k hk⟩
    · intro hk
      obtain ⟨hk0,hk1⟩ := mem_Ioc.mp hk
      have hmk : m ≤ k := by omega
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm0.trans_le hmk,hk1.trans hM1⟩,
        hu.1.trans_le (hm hmk),(hm hk1).trans hu'.2⟩
  · exact ⟨0,0,Nat.zero_le _,(not_nonempty_iff_eq_empty.mp hs).trans (by simp)⟩

/-- No user-supplied interval or error hypotheses: filter precisely the
fixed integral tangent offset in a dyadic denominator block. -/
theorem stationary_cell {A W θ L Q : ℝ} {a z ℓ U g : ℕ} (s : ℤ)
    (hA : 0 < A) (hl : 0 < ℓ) (hU : 0 < U) (hL1 : 1 ≤ L)
    (hscale : 4*(A/ℓ)*L = (U:ℝ)^2) (hs : |(s:ℝ)| ≤ W) (hwidth : 20*(W+1) ≤ U)
    (hQ : 0 < Q) (hcap : L ≤ (2:ℝ)^g) (hlength : L^3 ≤ Q^4)
    (hflow : Q^2 ≤ (ℓ:ℝ)*U) (hfhigh : 2*((ℓ:ℝ)*U)*L^3 ≤ Q^6) :
    ‖∑ k ∈ (Ioc a z).filter (fun k => U < ordinate A ℓ s k ∧ ordinate A ℓ s k ≤ 2*U),
      e (A*k/(ordinate A ℓ s k)-θ*k)‖ ≤ 10000*Q*(g+1) +
      z*(8*ℓ*((2*W+1)/U+(2*W^2*(W+1))/(U:ℝ)^2)) := by
  obtain ⟨a',z',hz,he⟩ := cut_interval (ordinate_mono A ℓ s) a z U
  rw [he]
  have hud (k : ℕ) (hk : k ∈ Ioc a' z') := (mem_filter.mp (he ▸ hk :
    k ∈ (Ioc a z).filter (fun k => U < ordinate A ℓ s k ∧ ordinate A ℓ s k ≤ 2*U))).2
  have hcell := stationary_strip (a:=a') (z:=z') (θ:=θ) (ordinate A ℓ s) hA hl
    (show 0 < (U:ℝ) by exact_mod_cast hU) hL1 hscale hs hwidth (fun k hk =>
      ⟨by exact_mod_cast (hud k hk).1.le, by exact_mod_cast (hud k hk).2,
        ordinate_round A ℓ s k (hU.trans (hud k hk).1)⟩) hQ hcap hlength hflow hfhigh
  have hW := (abs_nonneg (s:ℝ)).trans hs
  refine hcell.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) _)
  exact_mod_cast (Nat.sub_le z' a').trans hz

end
end Legendre.SquareShift
