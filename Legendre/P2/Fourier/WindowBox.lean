import Legendre.P2.Fourier.NormalizedBox
import Legendre.P2.Fourier.OddBoxes

/-! Specialize a dyadic rectangle to the actual translate average. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

theorem lattice_card_le_full {M : ℝ} (hM : 0 ≤ M) :
    ((lattice (by decide : 0 < (1 : ℕ)) 0 M).card : ℝ) ≤ M := by
  unfold lattice
  simp only [Nat.cast_one, Nat.cast_zero, sub_zero, div_one, card_map, Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hM)

private theorem window_box_normalized (n : ℕ) (ge : Bool) (C : ℝ)
    (I J : Finset ℕ) (a b : ℕ → ℝ) (M N η x y a₀ b₀ : ℝ)
    (hL : 200 ≤ Real.log ((n : ℝ)^2))
    (hM : 0 < M) (hN : 1 ≤ N) (hC : 0 < C) (hη : 0 ≤ η)
    (hx : 0 ≤ x) (hy₀ : 0 ≤ y) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hmod : ge = false → C = 2)
    (hL' : 1+Real.log N ≤ Real.log ((n : ℝ)^2))
    (hI : ∀ u ∈ I, M/2 < (u : ℝ) ∧ (u : ℝ) ≤ M ∧ (ge = false → u % 2 = 1))
    (hJ : ∀ v ∈ J, N/2 < (v : ℝ) ∧ (v : ℝ) ≤ N)
    (hM' : ge = false → 128 ≤ M)
    (hη' : ge = true → η = 1) (hη'' : ge = false → η = 0.26)
    (hy : (J.card : ℝ) ≤ y*N)
    (ha : ∑ u ∈ I, (a u)^2 ≤ a₀^2*x*M)
    (hb : ∑ v ∈ J, (b v)^2 ≤ b₀^2*y*N) :
    let θ : ℝ := if ge then 0 else -1/2
    let L := Real.log ((n : ℝ)^2)
    |∑ u ∈ I, ∑ v ∈ J, a u*b v *
      residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) (C*u*v) (-(C*u*v)*θ)| / (2*n) ≤
      a₀*b₀ * normalizedBoxPrice ge L M N (if ge then C else 1) η x y := by
  let s : ℕ := if ge then 1 else 2
  let t : ℕ := if ge then 0 else 1
  let θ : ℝ := if ge then 0 else -1/2
  let L := Real.log ((n : ℝ)^2)
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  let r : FourierBox :=
    ⟨I, J, M/2, M, N/2, N, half_pos hM, half_pos hNpos, by linarith,
      by linarith, fun u hu => ⟨(hI u hu).1.le, (hI u hu).2.1⟩,
      fun v hv => ⟨(hJ v hv).1.le, (hJ v hv).2⟩⟩
  have hs : 0 < s := by cases ge <;> decide
  have ht : (t : ℝ) ≤ M/2 := by
    cases ge
    · simp [t]
      linarith [hM' rfl]
    · simp [t]
      exact (half_pos hM).le
  have hIL : I ⊆ lattice hs t M := by
    intro i hi
    apply (mem_lattice hs ht).2
    refine ⟨⟨(hI i hi).1, (hI i hi).2.1⟩, ?_⟩
    cases ge
    · refine ⟨i/2, ?_⟩
      have he := (hI i hi).2.2 rfl
      simp [s, t]
      omega
    · exact ⟨i, by simp [s,t]⟩
  have hηL : ((lattice hs t M).card : ℝ) ≤ η*M := by
    cases ge
    · simpa [s, t, hη'' rfl] using odd_lattice_card_le (hM' rfl)
    · simpa [s, t, hη' rfl] using lattice_card_le_full hM.le
  obtain ⟨hn, hB, hA⟩ := windowScale_bounds hL
  have hn' : (0 : ℝ) < n := by linarith
  have hJ' : 1 ≤ 4*shortLength n/shiftLength n := by
    apply (le_div_iff₀ hB).2
    norm_num [shortLength, shiftLength]
    linarith
  have h := residue_box_le r hs a b ((n : ℝ)^2) (shortLength n) (shiftLength n) C θ
    L η x y a₀ b₀ (by positivity) hA.le hB hC hJ' rfl rfl hN hL' hη hx hy₀ ha₀ hb₀
    ht hIL (fun v hv => (hJ v hv).1) hηL hy ha hb
  have hs' : (s : ℝ) = if ge then 1 else 2 := by cases ge <;> norm_num [s]
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2*(n : ℝ))).trans ?_
  rw [hs']
  exact integrated_box_normalize n ge M N C η x y a₀ b₀ hL hM hNpos
    hC hη hx hy₀ ha₀ hb₀ hmod

theorem odd_window_box_le (n : ℕ) (I J : Finset ℕ) (a b : ℕ → ℝ)
    (M N x y a₀ b₀ : ℝ)
    (hL : 200 ≤ Real.log ((n : ℝ)^2)) (hM : 128 ≤ M) (hN : 128 ≤ N)
    (hx : 0 ≤ x) (hy₀ : 0 ≤ y) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hL' : 1+Real.log N ≤ Real.log ((n : ℝ)^2))
    (hI : ∀ u ∈ I, M/2 < (u : ℝ) ∧ (u : ℝ) ≤ M ∧ u % 2 = 1)
    (hJ : ∀ v ∈ J, N/2 < (v : ℝ) ∧ (v : ℝ) ≤ N)
    (hy : (J.card : ℝ) ≤ y*N)
    (ha : ∑ u ∈ I, (a u)^2 ≤ a₀^2*x*M)
    (hb : ∑ v ∈ J, (b v)^2 ≤ b₀^2*y*N) :
    |∑ u ∈ I, ∑ v ∈ J, a u*b v *
      residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) (2*u*v) (u*v)| / (2*n) ≤
      a₀*b₀ * normalizedBoxPrice false (Real.log ((n : ℝ)^2)) M N 1 0.26 x y := by
  have h := window_box_normalized n false 2 I J a b M N 0.26 x y a₀ b₀ hL
    (by linarith) (by linarith) (by norm_num) (by norm_num) hx hy₀ ha₀ hb₀
    (fun _ => rfl) hL' (fun u hu => ⟨(hI u hu).1, (hI u hu).2.1, fun _ => (hI u hu).2.2⟩)
    hJ (fun _ => hM) (by simp) (by simp) hy ha hb
  have he (u v : ℕ) : -(2*(u : ℝ)*v)*(-1/2) = u*v := by ring
  simpa [he] using h

theorem ge_window_box_le (n : ℕ) (I J : Finset ℕ) (a b : ℕ → ℝ)
    (M N C x a₀ b₀ : ℝ)
    (hL : 200 ≤ Real.log ((n : ℝ)^2)) (hM : 0 < M) (hN : 1 ≤ N)
    (hC : 0 < C) (hx : 0 ≤ x) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hL' : 1+Real.log N ≤ Real.log ((n : ℝ)^2))
    (hI : ∀ u ∈ I, M/2 < (u : ℝ) ∧ (u : ℝ) ≤ M)
    (hJ : ∀ v ∈ J, N/2 < (v : ℝ) ∧ (v : ℝ) ≤ N)
    (ha : ∑ u ∈ I, (a u)^2 ≤ a₀^2*x*M)
    (hb : ∑ v ∈ J, (b v)^2 ≤ b₀^2*N) :
    |∑ u ∈ I, ∑ v ∈ J, a u*b v *
      residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) (C*u*v) 0| / (2*n) ≤
      a₀*b₀ * normalizedBoxPrice true (Real.log ((n : ℝ)^2)) M N C 1 x 1 := by
  have hcard : (J.card : ℝ) ≤ N := by
    have hsub : J ⊆ lattice (by decide : 0 < (1 : ℕ)) 0 N := by
      intro v hv
      exact (mem_lattice (by decide : 0 < (1 : ℕ)) (r := 0) (by norm_num; linarith)).2
        ⟨hJ v hv, v, by simp⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (lattice_card_le_full (by linarith))
  have h := window_box_normalized n true C I J a b M N 1 x 1 a₀ b₀ hL hM hN hC
    (by norm_num) hx (by norm_num) ha₀ hb₀ (by simp) hL'
    (fun u hu => ⟨(hI u hu).1, (hI u hu).2, by simp⟩) hJ
    (by simp) (by simp) (by simp) (by simpa using hcard) ha (by simpa using hb)
  simpa using h

end
end Legendre.P2.Fourier
