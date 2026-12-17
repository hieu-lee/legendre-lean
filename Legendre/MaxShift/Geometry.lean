import Legendre.MaxShift.Pair
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

/-- One geometry suffices simultaneously for both directions in the full
dyadic pair shell; the Fourier budget is at most P² U V/N. -/
theorem shell_price {P N Z : ℝ} {U V H v w g : ℕ}
    (hP : 64 ≤ P) (hN₀ : P^10000 ≤ N) (hN₁ : N ≤ P^10130)
    (hZ₀ : N^2 ≤ Z) (hZ₁ : Z ≤ 32*N^2)
    (hU₀ : P^9800 ≤ (U:ℝ)) (hU₁ : (U:ℝ) ≤ P^9997)
    (hV₀ : P^2490 ≤ (V:ℝ)) (hV₁ : (V:ℝ) ≤ P^2620)
    (hH : (H:ℝ)*N ≤ P^2*U*V) (hv : v ∈ Ioc V (2*V)) (hw : w ∈ Ioc V (2*V))
    (hg : P^5250 ≤ (2:ℝ)^g) (hg' : 10000*((g:ℝ)+1) ≤ P^2) :
    ‖pairKernel (Z/((v:ℝ)*w)) v w H U‖ ≤ 50*(v.gcd w)*harmonic v*harmonic w*(U/P^48)+U*collisionCount v w H := by
  have hp : 0 < P := by linarith
  have hP' : 1 ≤ P := by linarith
  have pm {i j : ℕ} (h : i ≤ j) : P^i ≤ P^j := pow_le_pow_right₀ hP' h
  have hN : 0 < N := (pow_pos hp _).trans_le hN₀
  have hZ : 0 < Z := (sq_pos_of_pos hN).trans_le hZ₀
  have hU : 0 < (U:ℝ) := (pow_pos hp _).trans_le hU₀
  have hV : 0 < (V:ℝ) := (pow_pos hp _).trans_le hV₀
  have vv : (V:ℝ) < v := by exact_mod_cast (mem_Ioc.mp hv).1
  have ww : (V:ℝ) < w := by exact_mod_cast (mem_Ioc.mp hw).1
  have vz : (v:ℝ) ≤ 2*V := by exact_mod_cast (mem_Ioc.mp hv).2
  have wz : (w:ℝ) ≤ 2*V := by exact_mod_cast (mem_Ioc.mp hw).2
  have hvp : 0 < (v:ℝ) := hV.trans vv
  have hwp : 0 < (w:ℝ) := hV.trans ww
  have hlo : (V:ℝ)^2 ≤ (v:ℝ)*w := by simpa [sq] using mul_le_mul vv.le ww.le hV.le hvp.le
  have hhi : (v:ℝ)*w ≤ 4*(V:ℝ)^2 := by nlinarith only [mul_le_mul vz wz hwp.le (show 0 ≤ 2*(V:ℝ) by positivity)]
  let D := 2*H*V
  let B := (Z/(V:ℝ)^2)*D/U^2
  let R := ⌊B⌋₊+1
  let A := Z/((v:ℝ)*w)
  have hd : (D:ℝ)=2*H*V := by simp [D]
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hbU : B*(U:ℝ)^2*(V:ℝ)^2=Z*D := by dsimp [B]; field_simp
  have hR : B ≤ R := (Nat.lt_floor_add_one B).le.trans_eq (by simp [R])
  have hRb : (R:ℝ) ≤ B+1 := by dsimp [R]; push_cast; linarith only [Nat.floor_le hb]
  have hAD : A*D ≤ (R:ℝ)*U^2 := by
    have he : A ≤ Z/(V:ℝ)^2 := div_le_div_of_nonneg_left hZ.le (sq_pos_of_pos hV) hlo
    calc
      _ ≤ (Z/(V:ℝ)^2)*D := mul_le_mul_of_nonneg_right he (by positivity)
      _ = B*U^2 := (div_mul_cancel₀ _ (sq_pos_of_pos hU).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hR (sq_nonneg _)
  have hsm : (H:ℝ)*P ≤ V := by
    apply le_of_mul_le_mul_right ?_ hN
    calc
      _ = ((H:ℝ)*N)*P := by ring
      _ ≤ (P^2*U*V)*P := mul_le_mul_of_nonneg_right hH hp.le
      _ ≤ (P^2*P^9997*V)*P := by gcongr
      _ = (V:ℝ)*P^10000 := by rw [show (10000:ℕ)=2+9997+1 by decide,pow_add,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hN₀ (by positivity)
  have hsmall : 4*(H:ℝ)<V := by
    by_cases h : H=0
    · simpa only [h,Nat.cast_zero,mul_zero] using hV
    have hh : 0 < (H:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    nlinarith only [hsm,mul_pos hh (show 0 < P-4 by linarith)]
  have hD₀ : (D:ℝ) ≤ P^5240 := by
    rw [hd]; calc
      _ ≤ (V:ℝ)*V := mul_le_mul_of_nonneg_right (by linarith only [hsmall,Nat.cast_nonneg (α:=ℝ) H]) hV.le
      _ ≤ P^2620*P^2620 := mul_le_mul hV₁ hV₁ hV.le (by positivity)
      _ = _ := (pow_add P 2620 2620).symm
  have hAb : P^14757 ≤ A := by
    apply (le_div_iff₀ (mul_pos hvp hwp)).mpr
    calc
      _ ≤ P^14757*(4*(P^2620)^2) := mul_le_mul_of_nonneg_left (hhi.trans (by gcongr)) (by positivity)
      _ = 4*P^(14757+2620*2) := by rw [pow_add,pow_mul]; ring
      _ ≤ P*P^(14757+2620*2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (P^10000)^2 := by rw [←pow_succ',←pow_mul]; exact pm (by decide)
      _ ≤ Z := (pow_le_pow_left₀ (by positivity) hN₀ 2).trans hZ₀
  have hAt : A ≤ P^15290 := by
    apply (div_le_iff₀ (mul_pos hvp hwp)).mpr
    calc
      Z ≤ 32*(P^10130)^2 := hZ₁.trans (by gcongr)
      _ ≤ P*(P^10130)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ P^15290*(P^2490)^2 := by rw [←pow_mul,←pow_succ',←pow_mul,←pow_add]; exact pm (by decide)
      _ ≤ P^15290*(V:ℝ)^2 := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  have hBU : B*U ≤ 64*P^2*N := by
    apply le_of_mul_le_mul_right ?_ (show 0 < (U:ℝ)*(V:ℝ)^2 by positivity)
    calc
      _ = Z*D := by rw [←hbU]; ring
      _ ≤ 32*N^2*(2*H*V) := by rw [hd]; gcongr
      _ = (64*N*V)*((H:ℝ)*N) := by ring
      _ ≤ (64*N*V)*(P^2*U*V) := mul_le_mul_of_nonneg_left hH (by positivity)
      _ = _ := by ring
  have hBcap : B ≤ P^333 := by
    apply le_of_mul_le_mul_right ?_ hU
    calc
      _ ≤ 64*P^2*N := hBU
      _ ≤ P*P^2*P^10130 := by gcongr
      _ = P^333*P^9800 := by rw [←pow_succ',←pow_add,←pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left hU₀ (by positivity)
  have hRcap : (R:ℝ) ≤ P^350 := by
    refine hRb.trans ?_
    have he := one_le_pow₀ (n:=333) hP'
    calc
      _ ≤ 2*P^333 := by linarith
      _ ≤ P^333*P := by nlinarith only [mul_nonneg (pow_nonneg hp.le 333) (show 0 ≤ P-2 by linarith)]
      _ ≤ _ := by rw [←pow_succ]; exact pm (by decide)
  have hDB : (D:ℝ)*B ≤ 128*P^4*(V:ℝ)^2 := by
    apply le_of_mul_le_mul_right ?_ hU
    calc
      _ = D*(B*U) := by ring
      _ ≤ D*(64*P^2*N) := mul_le_mul_of_nonneg_left hBU (by positivity)
      _ = (128*P^2*V)*((H:ℝ)*N) := by rw [hd]; ring
      _ ≤ (128*P^2*V)*(P^2*U*V) := mul_le_mul_of_nonneg_left hH (by positivity)
      _ = _ := by ring
  have hDR : (D:ℝ)*R ≤ P^5250 := by
    calc
      _ ≤ D*(B+1) := mul_le_mul_of_nonneg_left hRb (by positivity)
      _ = (D:ℝ)*B+D := by ring
      _ ≤ 128*P^4*(P^2620)^2+P^5240 := add_le_add (hDB.trans (by gcongr)) hD₀
      _ = 128*P^(4+2620*2)+P^5240 := by ring
      _ ≤ P^2*P^(4+2620*2)+P^5246 := by
        apply add_le_add _ (pm (by decide))
        exact mul_le_mul_of_nonneg_right (by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) hP 2]) (by positivity)
      _ = 2*P^5246 := by rw [←pow_add]; ring
      _ ≤ P^5246*P := by nlinarith only [mul_nonneg (pow_nonneg hp.le 5246) (show 0 ≤ P-2 by linarith)]
      _ ≤ _ := by rw [←pow_succ]; exact pm (by decide)
  have hM : 2*D<v*w := by
    have h := mul_lt_mul_of_pos_right hsmall hV
    have he : 2*(D:ℝ)<(v:ℝ)*w := by rw [hd]; nlinarith only [h,hlo]
    exact_mod_cast he
  have hH' : H ≤ V := by exact_mod_cast (show (H:ℝ) ≤ V by linarith only [hsmall,Nat.cast_nonneg (α:=ℝ) H])
  exact pair_price hP hAb hAt (show 0 < R by dsimp [R]; omega) hU₀ (hU₁.trans (pm (by decide))) hRcap hD₀ hDR hAD hg hg'
    (Nat.zero_lt_of_lt (mem_Ioc.mp hv).1) (Nat.zero_lt_of_lt (mem_Ioc.mp hw).1)
    (by dsimp [D]; nlinarith only [Nat.mul_le_mul_left H (mem_Ioc.mp hv).2])
    (by dsimp [D]; nlinarith only [Nat.mul_le_mul_left H (mem_Ioc.mp hw).2]) hM (hH'.trans (mem_Ioc.mp hv).1.le) (hH'.trans (mem_Ioc.mp hw).1.le)

end
end Legendre.SquareShift
