import Legendre.PrimeWindows.AtlasScore

/-! Exact scalar certificates on exponent bins, independent of the square index. -/
namespace Legendre.Atlas
open Finset LinearSieve

def down (l e : ℕ) := ((e:ℚ)-l-1/1000000)/e
def up (l e : ℕ) := ((e:ℚ)-l+1/1000000)/l

def edge (l e w i : ℕ) := min (l+i*w) e

def harmonic (z w j : ℕ) (u : ℚ) : ℚ :=
  ∑ i ∈ range (j+1), u/(↑(z+i*w:ℕ):ℚ)

def two (z w j : ℕ) (u : ℚ) := 2*u/(↑(2*z+j*w:ℕ):ℚ)*harmonic z w j u
def threeMass (z w j : ℕ) (u : ℚ) := 3*u/(↑(3*z+j*w:ℕ):ℚ) * ∑ i ∈ range (j+1), two z w i u

end Legendre.Atlas
