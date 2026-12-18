import Legendre.PrimeWindows.FaceSimplex
import Legendre.PairLevel

namespace Legendre.Atlas.R126
open Finset LinearSieve Rough WeightedLabels PrimeTransfer.Graded

def bin (k w i : ℕ) : Finset ℕ :=
  shell ((1801+i*w)*k) ((1801+(i+1)*w)*k)

def idx (k w p : ℕ) : ℕ := (Nat.log 2 (p-1)-1801*k)/(w*k)

theorem mem_bin {k w i p : ℕ} (hk : 0<k) (hw : 0<w) :
    p ∈ bin k w i ↔ p.Prime ∧ 2^(1801*k)<p ∧ idx k w p=i := by
  let L := 1801*k
  let W := w*k
  have pos : 0<W := Nat.mul_pos hw hk
  have ij (i : ℕ) : (1801+i*w)*k = L+i*W := by dsimp [L,W]; ring
  simp only [bin,shell,mem_filter,mem_Ioc,ij]
  constructor
  · rintro ⟨⟨lo,hi⟩,hp⟩
    have low : (2:ℕ)^L<p := (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)).trans_lt lo
    have mpos : 0<p-1 := by have := hp.two_le; omega
    have A := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^(L+i*W) ≤p-1 by omega)
    have B : Nat.log 2 (p-1) < L+(i+1)*W := by
      apply lt_of_not_ge
      intro stop
      have := (Nat.pow_le_pow_right (by decide : 0<2) stop).trans (Nat.pow_log_le_self 2 mpos.ne')
      omega
    refine ⟨hp,low,le_antisymm ?_ ?_⟩
    · change (Nat.log 2 (p-1)-L)/W ≤ i
      have lt' := (Nat.div_lt_iff_lt_mul pos).mpr (show Nat.log 2 (p-1)-L < (i+1)*W by
        have := Nat.mul_pos (Nat.succ_pos i) pos; omega)
      omega
    · exact (Nat.le_div_iff_mul_le pos).mpr (by change i*W ≤ Nat.log 2 (p-1)-L; omega)
  · rintro ⟨hp,lo,whereat⟩
    have apos := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^L ≤p-1 by change 2^L<p at lo; omega)
    change (Nat.log 2 (p-1)-L)/W=i at whereat
    have left := (Nat.le_div_iff_mul_le pos).mp whereat.ge
    have right := (Nat.div_lt_iff_lt_mul pos).mp (show (Nat.log 2 (p-1)-L)/W < i+1 by omega)
    have mpos : 0<p-1 := by have := hp.two_le; omega
    have A : 2^(L+i*W) ≤ p-1 :=
      (Nat.pow_le_pow_right (by decide) (show L+i*W≤Nat.log 2 (p-1) by omega)).trans (Nat.pow_log_le_self 2 mpos.ne')
    have B := (Nat.lt_pow_succ_log_self (by decide : 1<2) (p-1)).trans_le
      (Nat.pow_le_pow_right (by decide) (show Nat.log 2 (p-1)+1 ≤ L+(i+1)*W by omega))
    exact ⟨⟨by omega,by omega⟩,hp⟩

theorem bin_wt {k w i p : ℕ} (hk : 0<k) (hp : p∈bin k w i) :
    ((1801+i*w:ℕ):ℚ) ≤ wt k p ∧ wt k p ≤ ((1801+(i+1)*w:ℕ):ℚ) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  have H := Nat.le_log_of_pow_le (by decide : 1<2) hl.le
  have K := Nat.log_mono_right (b:=2) hu
  rw [Nat.log_pow (by decide)] at K
  unfold wt
  have pos : (0:ℚ)<k := by exact_mod_cast hk
  rw [le_div_iff₀ pos,div_le_iff₀ pos]
  exact ⟨by exact_mod_cast H,by exact_mod_cast K⟩

theorem cells126 {k n a x e : ℕ} (b : Band k n a x) (cap : e≤9997)
    (G : Finset (Finset ℕ)) (v : Finset ℕ → ℚ)
    (hp : ∀ F ∈ G, (∀ p ∈ F, p.Prime ∧ 2^(1801*k)<p) ∧ Cells.product F ≤ 2^(e*k))
    (hw : ∀ F ∈ G, 0≤v F ∧ v F≤1) :
    let M := (x:ℚ)*density (through (2^(1801*k)))
    let R := ∑ F ∈ G, v F/Cells.product F
    let C := ∑ F ∈ G, v F*((A a x k).filter (Cells.product F ∣ ·)).card
    let E := x/(Nat.log 2 n:ℚ)^5
    low e*(M*R)-2*E ≤ C ∧ C ≤ high e*(M*R)+E := by
  have room : n ≤ x*2^k := b.width.trans (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left x (Nat.one_le_pow k 2 (by decide : 0<2)))
  have st : 2 ≤ budget e := by unfold budget; omega
  have smax : budget e ≤ 5120 := by unfold budget; omega
  have sh : 1801*budget e + 320*e ≤ 320*12600 := by unfold budget; omega
  have inv (F : Finset ℕ) (hF : F∈G) : (Cells.product F).primeFactors = F :=
    Cells.decode fun p hp' => ((hp F hF).1 p hp').1
  have inj : Set.InjOn Cells.product G := by
    intro F hF J hJ e
    rw [←inv F hF,←inv J hJ,e]
  have est := Factor.clipped126 b.large b.seg room (by decide : 1000≤1801) (by decide)
    st smax cap sh (P:=G.image Cells.product) (w:=fun d => v d.primeFactors)
    (by rintro d hd; obtain ⟨F,hF,rfl⟩ := mem_image.mp hd; exact ⟨Cells.clear (hp F hF).1,(hp F hF).2⟩)
    (by rintro d hd; obtain ⟨F,hF,rfl⟩ := mem_image.mp hd; simpa only [inv F hF] using hw F hF)
  dsimp only at est ⊢
  simp only [sum_image inj] at est
  simpa only [low,high,A,Finset.sum_congr rfl fun F hF => show v (Cells.product F).primeFactors/Cells.product F = v F/Cells.product F by rw [inv F hF],
    Finset.sum_congr rfl fun F hF => show v (Cells.product F).primeFactors*
      ((clipped a x (2^(1801*k))).filter (Cells.product F ∣ ·)).card = v F*
      ((clipped a x (2^(1801*k))).filter (Cells.product F ∣ ·)).card by rw [inv F hF]] using est

end Legendre.Atlas.R126
