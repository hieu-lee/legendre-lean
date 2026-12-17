import Legendre.MaxShift.Discrepancy
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

private lemma budgets {k : ℕ} (hk : 1000000000 ≤ k) :
  204*(2^(k/3))^2*(5250*k+1)^5 ≤ (2:ℕ)^k ∧
  10000*(5250*k+1) ≤ (2:ℕ)^k ∧ 48*(5250*k+1)*2^(k/3) ≤ (2:ℕ)^k := by
  have grow (q : ℕ) (hq : 40 ≤ q) : 1000000000*(q+1) ≤ 2^q := by
    induction q,hq using Nat.le_induction with
    | base => norm_num
    | succ q _ ih => rw [pow_succ]; omega
  let q := k/32
  have hg : 5250*k+1 ≤ 2^q := (show 5250*k+1 ≤ 1000000000*(q+1) by dsimp [q]; omega).trans (grow q (by dsimp [q]; omega))
  constructor
  · calc
      _ ≤ 2^8*(2^(k/3))^2*(2^q)^5 := by gcongr; decide
      _ = 2^(8+(k/3)*2+q*5) := by rw [pow_add,pow_add,pow_mul,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [q]; omega)
  constructor
  · calc
      _ ≤ 2^14*2^q := Nat.mul_le_mul (by decide) hg
      _ ≤ _ := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by dsimp [q]; omega)
  · calc
      _ ≤ 2^6*2^q*2^(k/3) := by gcongr; decide
      _ ≤ _ := by rw [←pow_add,←pow_add]; exact Nat.pow_le_pow_right (by decide) (by dsimp [q]; omega)

/-- The clean dyadic endpoint theorem for the extended critical box. Its
error uniformly saves 2^(k/3) over every translated interval of width at
least N/2^k, with no numerical verification or implied constants. -/
theorem dyadic_critical {k t i j : ℕ} {X Y : ℝ} (a b : ℕ→ℝ) (hk : 1000000000 ≤ k)
    (ht₀ : 10000*k ≤ t) (ht₁ : t ≤ 10130*k) (hX : ((2:ℝ)^t)^2 ≤ X) (hY : Y ≤ 32*((2:ℝ)^t)^2)
    (hwidth : (2:ℝ)^t ≤ (Y-X)*(2:ℝ)^k) (hi₀ : 9800*k ≤ i) (hi₁ : i ≤ 9997*k)
    (hj₀ : 2490*k ≤ j) (hj₁ : j ≤ 2620*k)
    (ha : ∀u∈Ioc (2^i) (2*2^i), |a u| ≤ 1) (hb : ∀v∈Ioc (2^j) (2*2^j), |b v| ≤ 1) :
    |∑ u ∈ Ioc (2^i) (2*2^i), ∑ v ∈ Ioc (2^j) (2*2^j), a u*b v*
      (Int.fract (Y/((u:ℝ)*v)) - Int.fract (X/((u:ℝ)*v)))| ≤ 3*(Y-X)/(2:ℝ)^(k/3) := by
  let P := (2:ℝ)^k
  let N := (2:ℝ)^t
  let U := (2:ℕ)^i
  let V := (2:ℕ)^j
  let J := (2:ℝ)^(k/3)
  let g := 5250*k
  have d2 {i j : ℕ} (h : i ≤ j) : (2:ℝ)^i ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) h
  have hP : (64:ℝ) ≤ P := by dsimp [P]; exact (show (64:ℝ)=(2:ℝ)^6 by norm_num).le.trans (d2 (by omega))
  have hp : 0 < P := by linarith
  have hp' : 1 ≤ P := by linarith
  have hJ' : 1 ≤ J := one_le_pow₀ (by norm_num)
  have hJ : 0 < J := by linarith
  have hN : 0 < N := by dsimp [N]; positivity
  have hU : 0 < (U:ℝ) := by dsimp [U]; positivity
  have hV : 0 < (V:ℝ) := by dsimp [V]; positivity
  have hN₀ : P^10000 ≤ N := by dsimp [P,N]; rw [←pow_mul,Nat.mul_comm k]; exact d2 ht₀
  have hN₁ : N ≤ P^10130 := by dsimp [P,N]; rw [←pow_mul,Nat.mul_comm k]; exact d2 ht₁
  have hU₀ : P^9800 ≤ (U:ℝ) := by dsimp [P,U]; push_cast; rw [←pow_mul,Nat.mul_comm k]; exact d2 hi₀
  have hU₁ : (U:ℝ) ≤ P^9997 := by dsimp [P,U]; push_cast; rw [←pow_mul,Nat.mul_comm k]; exact d2 hi₁
  have hV₀ : P^2490 ≤ (V:ℝ) := by dsimp [P,V]; push_cast; rw [←pow_mul,Nat.mul_comm k]; exact d2 hj₀
  have hV₁ : (V:ℝ) ≤ P^2620 := by dsimp [P,V]; push_cast; rw [←pow_mul,Nat.mul_comm k]; exact d2 hj₁
  have hg : P^5250 ≤ (2:ℝ)^g := by dsimp [P,g]; rw [←pow_mul,Nat.mul_comm k]
  obtain ⟨hl,hm,hw⟩ := budgets hk
  have hsave : 204*J^2*((g:ℝ)+1)^5 ≤ P := by dsimp [J,g,P]; exact_mod_cast hl
  have hg1 : 10000*((g:ℝ)+1) ≤ P := by dsimp [g,P]; exact_mod_cast hm
  have hg2 : 48*((g:ℝ)+1)*J ≤ P := by dsimp [g,J,P]; exact_mod_cast hw
  have hg' : 10000*((g:ℝ)+1) ≤ P^2 := hg1.trans (by simpa only [pow_one] using pow_le_pow_right₀ hp' (by decide : 1 ≤ 2))
  let T := P^2*U*V/N
  let F := ⌊T⌋₊
  have hT : 2 ≤ T := by
    apply (le_div_iff₀ hN).mpr
    calc
      2*N ≤ P*P^10130 := mul_le_mul (by linarith) hN₁ hN.le hp.le
      _ ≤ P^2*P^9800*P^2490 := by rw [←pow_succ',←pow_add,←pow_add]; exact pow_le_pow_right₀ hp' (by decide)
      _ ≤ _ := by gcongr
  have htF : (F:ℝ) ≤ T := Nat.floor_le (by linarith)
  have htF' : T < (F:ℝ)+1 := Nat.lt_floor_add_one T
  have hF : 0 < F := Nat.floor_pos.mpr (by linarith)
  have hF' : 0 < (F:ℝ) := by exact_mod_cast hF
  have hT' : T ≤ 2*(F:ℝ) := by linarith
  have hFmax : (F:ℝ)*N ≤ P^2*U*V := (le_div_iff₀ hN).mp htF
  have hXY : X ≤ Y := sub_nonneg.mp (nonneg_of_mul_nonneg_left (hN.le.trans hwidth) hp)
  have hmain := critical_discrepancy a b hP hN₀ hN₁ hX hY hXY hU₀ hU₁ hV₀ hV₁ hF hFmax hJ hg hg' hsave ha hb
  have hFg : F ≤ 2^g := by
    apply Nat.cast_le (α:=ℝ) |>.mp; push_cast
    refine htF.trans ?_
    apply (div_le_iff₀ hN).mpr
    calc
      _ ≤ P^2*P^9997*P^2620 := by gcongr
      _ ≤ P^5250*P^10000 := by rw [←pow_add,←pow_add,←pow_add]; exact pow_le_pow_right₀ hp' (by decide)
      _ ≤ _ := mul_le_mul hg hN₀ (by positivity) (by positivity)
  have hf : harmonic F ≤ (g:ℝ)+1 := (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hFg) (by intros; positivity)).trans (harmonic_dyadic g)
  have he : (((U:ℝ)*V)/F)*P ≤ 2*(Y-X) := by
    apply le_of_mul_le_mul_right ?_ hF'
    have hb : (P^2*U*V) ≤ (2*(F:ℝ))*N := (div_le_iff₀ hN).mp hT'
    have hbu := le_trans hb (mul_le_mul_of_nonneg_left hwidth (show 0 ≤ 2*(F:ℝ) by positivity))
    have hc : P*((U:ℝ)*V) ≤ 2*(Y-X)*F := by
      apply le_of_mul_le_mul_left ?_ hp
      change P^2*U*V ≤ _*( (Y-X)*P) at hbu
      linarith only [hbu]
    calc
      _ = P*((U:ℝ)*V) := by field_simp
      _ ≤ _ := hc
  have hUV := div_le_self (show 0 ≤ (U:ℝ)*V by positivity) hJ'
  have hr : 8/F*((U:ℝ)*V+2*(U*V/J))*harmonic F ≤ (Y-X)/J := by
    apply (le_div_iff₀ hJ).mpr
    calc
      _ ≤ 8/F*((U:ℝ)*V+2*(U*V))*((g:ℝ)+1)*J := by gcongr; unfold harmonic; positivity
      _ = (((U:ℝ)*V)/F)*(48*((g:ℝ)+1)*J)/2 := by ring
      _ ≤ (((U:ℝ)*V)/F)*P/2 := by gcongr
      _ ≤ _ := by linarith only [he]
  exact hmain.trans ((add_le_add_left hr _).trans_eq (by ring))

end
end Legendre.SquareShift
