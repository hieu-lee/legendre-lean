import Legendre.PrimeWindows.FaceMass
namespace Legendre.Atlas.R126
open Finset

def tri (j : ℕ) (f : ℕ → ℕ → ℕ → ℚ) : ℚ :=
  ∑ i ∈ range (j+1), ∑ h ∈ range (j-i+1), f i h (j-i-h)

theorem tri_cycle (j : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :
    tri j (fun i h s => f h s i) = tri j f := by
  unfold tri
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.2,j-a.1-a.2⟩) (fun b _ => ⟨j-b.1-b.2,b.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,h⟩ ht
    obtain ⟨hi,hh⟩ := mem_sigma.mp ht
    simp only [mem_range] at hi hh
    apply mem_sigma.mpr
    simp only [mem_range]
    exact ⟨by omega,by omega⟩
  · rintro ⟨h,s⟩ ht
    obtain ⟨hh,hs⟩ := mem_sigma.mp ht
    simp only [mem_range] at hh hs
    apply mem_sigma.mpr
    simp only [mem_range]
    exact ⟨by omega,by omega⟩
  · rintro ⟨i,h⟩ ht
    obtain ⟨hi,hh⟩ := mem_sigma.mp ht
    simp only [mem_range] at hi hh
    dsimp; congr 1 ; omega
  · rintro ⟨h,s⟩ ht
    obtain ⟨hh,hs⟩ := mem_sigma.mp ht
    simp only [mem_range] at hh hs
    dsimp; congr 1 ; omega
  · rintro ⟨i,h⟩ ht
    obtain ⟨hi,hh⟩ := mem_sigma.mp ht
    simp only [mem_range] at hi hh
    dsimp; congr 1 ; omega

theorem tri_planes (j : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :
    tri j f = ∑ s ∈ range (j+1), ∑ i ∈ range (s+1), f i (s-i) (j-s) := by
  unfold tri
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1+a.2,a.1⟩) (fun b _ => ⟨b.2,b.1-b.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,h⟩ ht
    obtain ⟨hi,hh⟩ := mem_sigma.mp ht
    simp only [mem_range] at hi hh
    apply mem_sigma.mpr
    simp only [mem_range]
    exact ⟨by omega,by omega⟩
  · rintro ⟨s,i⟩ ht
    obtain ⟨hs,hi⟩ := mem_sigma.mp ht
    simp only [mem_range] at hs hi
    apply mem_sigma.mpr
    simp only [mem_range]
    exact ⟨by omega,by omega⟩
  · rintro ⟨i,h⟩ _
    dsimp; congr 1 ; omega
  · rintro ⟨s,i⟩ ht
    obtain ⟨hs,hi⟩ := mem_sigma.mp ht
    simp only [mem_range] at hs hi
    dsimp; congr 1 ; omega
  · rintro ⟨i,h⟩ _
    dsimp; congr 1 <;> omega

theorem convolve_three {z w : ℕ} (h : 0<z) (j : ℕ) (u : ℚ) :
    tri j (fun i v s => atom z w i u * atom z w v u * atom z w s u) = threeMass z w j u := by
  let A (i : ℕ) := atom z w i u
  let D : ℚ := ↑(3*z+j*w:ℕ)
  let H := ∑ i ∈ range (j+1), two z w i u
  have pD : 0<D := by dsimp [D]; exact_mod_cast (show 0<3*z+j*w by omega)
  have reduce (i v : ℕ) (hi : i≤j) (hv : v≤j-i) :
      A i*A v*A (j-i-v) = u/D*(A i*A v + A v*A (j-i-v) + A (j-i-v)*A i) := by
    have pos (i : ℕ) : 0 < (↑(z+i*w:ℕ):ℚ) := by exact_mod_cast (show 0<z+i*w by omega)
    have den : (↑(3*z+j*w:ℕ):ℚ) =
      (↑(z+i*w:ℕ):ℚ) + (↑(z+v*w:ℕ):ℚ) + (↑(z+(j-i-v)*w:ℕ):ℚ) := by
      exact_mod_cast (show 3*z+j*w=(z+i*w)+(z+v*w)+(z+(j-i-v)*w) by
        have hsum : i+v+(j-i-v)=j := by omega
        have := congrArg (· * w) hsum
        simp only [Nat.add_mul] at this
        omega)
    dsimp only [A,atom,D]
    field_simp [ne_of_gt (pos _),ne_of_gt pD]
    linear_combination u^3 * den
  have v0 : tri j (fun i v _ => A i*A v) = H := by
    rw [tri_planes]
    exact sum_congr rfl fun s _ => convolve_two h s u
  have v1 := (tri_cycle j (fun i v _ => A i*A v)).trans v0
  have v2 := (tri_cycle j (fun _ v s => A v*A s)).trans v1
  change tri j (fun i v s => A i*A v*A s) = _
  unfold tri
  calc
    _ = ∑ i ∈ range (j+1), ∑ v ∈ range (j-i+1),
        u/D*(A i*A v + A v*A (j-i-v) + A (j-i-v)*A i) :=
      sum_congr rfl fun i hi => sum_congr rfl fun v hv =>
        reduce i v (by simpa using hi) (by simpa using hv)
    _ = u/D*(tri j (fun i v _ => A i*A v) + tri j (fun _ v s => A v*A s) +
        tri j (fun i _ s => A s*A i)) := by simp only [tri,mul_add,mul_sum,sum_add_distrib]
    _ = _ := by rw [v0,v1,v2]; change u/D*(H+H+H) = 3*u/D*H; ring

end Legendre.Atlas.R126
