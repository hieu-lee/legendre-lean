import Legendre.P2.Smooth.Ray55Data
import Legendre.P2.Smooth.Window
import Legendre.P2.Selberg.Outer
import Legendre.P2.Gram.Defs

namespace Legendre.P2.Smooth.Ray55

open Classical Finset Greaves

noncomputable section

def tau55 : ℚ := 259/500
def a55 : ℚ := 29/200
def b55 : ℚ := 47/200
def delta55 : ℚ := 6/25
def degree55 : ℚ := (1+1/(10:ℚ)^8)/tau55
def U55 : ℚ := (2*degree55-1)/3
def V55 : ℚ := (1-U55)/2
def W55 : ℚ := U55-V55
def lowerEll : ℝ := (tau55 : ℝ)*55
def upperEll : ℝ := (tau55 : ℝ)*70

def logSquare (n : ℕ) : ℝ := Real.log ((n : ℝ)^2)
def InSlab (n : ℕ) : Prop := 55 ≤ logSquare n ∧ logSquare n ≤ 70
def ell55 (n : ℕ) : ℝ := (tau55 : ℝ)*logSquare n
def A55 (n : ℕ) : ℝ := 2*(1-(delta55 : ℝ))*n
def B55 (n : ℕ) : ℝ := 2*(delta55 : ℝ)*n
def unit55 (n : ℕ) : ℝ := A55 n / ell55 n

def cut55 (n : ℕ) (t : ℝ) : ℝ := Real.exp (ell55 n*t)
def logCoordinate (n q : ℕ) : ℝ := Real.log q / ell55 n
def z55 (n : ℕ) : ℝ := cut55 n a55
def Z55 (n : ℕ) : ℝ := cut55 n b55
def y55 (n : ℕ) : ℝ := cut55 n U55

def linearWeight (n p : ℕ) : ℝ := min ((W55 : ℝ)) (logCoordinate n p - (V55 : ℝ))
def deficit (n q : ℕ) : ℝ := (W55 : ℝ) - linearWeight n q
def roughCut (n q : ℕ) : ℝ :=
  max (z55 n) (min (q : ℝ) (Real.sqrt (cut55 n 1 / q)))

def linearCharge (n v q : ℕ) : ℝ :=
  deficit n q * I v (roughCut n q) +
    ∑ p ∈ factorsBetween v (z55 n) (roughCut n q), linearWeight n p * I (v/p) q

def linearPenalty (n m : ℕ) : ℝ :=
  if Rough m (z55 n) ∧ ∃ p ∈ factorsBetween m (z55 n) (y55 n), p^2 ∣ m
    then linearWeight n m.minFac else 0

def linearLedger (n m : ℕ) : ℝ :=
  (W55 : ℝ) * I m (Z55 n) +
    (∑ p ∈ factorsBetween m (z55 n) (Z55 n), linearWeight n p * I (m/p) (Z55 n)) -
    (∑ q ∈ factorsBetween m (Z55 n) (y55 n), linearCharge n (m/q) q) -
    linearPenalty n m

def squareWindow (n : ℕ) : Finset ℕ := Ioo (n^2) ((n+1)^2)

def avg55 (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ m ∈ squareWindow n, Window.translateWeight ((n : ℝ)^2) (A55 n) (B55 n) m * f m

def quotient55 (n q : ℕ) (f : ℕ → ℝ) : ℝ :=
  avg55 n (fun m => if q ∣ m then f (m/q) else 0)

def root55 (n : ℕ) : ℝ := avg55 n (fun m => (W55 : ℝ) * I m (Z55 n)) / unit55 n

def marks55 (n : ℕ) : ℝ :=
  avg55 n (fun m => ∑ p ∈ factorsBetween m (z55 n) (Z55 n),
    linearWeight n p * I (m/p) (Z55 n)) / unit55 n

def bad55 (n : ℕ) : ℝ := avg55 n (linearPenalty n) / unit55 n

def outer55 (n : ℕ) (t : ℝ) : ℝ :=
  avg55 n (fun m => ∑ q ∈ factorsBetween m (Z55 n) (cut55 n t),
    linearCharge n (m/q) q) / unit55 n

def scaled55 (v : Nat) : ℝ := (v : ℝ)/unitScale
def edgeAt (i : Nat) : ℝ := (edge rayHeader i : ℝ)/rayHeader.den

def rAt (i : Nat) : ℝ := (1/(2*(tau55 : ℝ))-edgeAt (i+1))/2 + 0.10/lowerEll

def cAt (i : Nat) : ℝ := max (a55 : ℝ) (min (edgeAt i) ((1-edgeAt (i+1))/2))

def rTiltAt (i : Nat) : ℝ := min (2*(a55 : ℝ)) (rAt i - 2.8/lowerEll)

def radius55 (n i : ℕ) : ℝ := cut55 n (rAt i)
def cap55 (n i : ℕ) : ℝ := cut55 n (cAt i)

def gram55 (n i : ℕ) : Finset ℕ := Legendre.P2.Gram.gramSupport (radius55 n i) (cap55 n i)
def tiltGram55 (n i : ℕ) : Finset ℕ :=
  Legendre.P2.Gram.gramSupport (cut55 n (rTiltAt i)) (z55 n)

def auxiliary55 (n i p : ℕ) : Finset ℕ :=
  (Legendre.P2.Gram.gramSupport (radius55 n i * Real.exp (-2) / p) (cap55 n i)).filter
    (fun d => ¬ p ∣ d)

def signedSquareError (n q : ℕ) (a b : Finset ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ d ∈ a, ∑ e ∈ b, f d * g e *
    Window.residueError ((n : ℝ)^2) (A55 n) (B55 n) (q*d.lcm e) 0

def weightedPrimeSuffix (n : ℕ) (t : ℝ) : ℝ :=
  ∑ q ∈ primesIn (cut55 n t) (y55 n),
    ((U55 : ℝ) - logCoordinate n q)/(q : ℝ)

def weightedPrimeIntegral (t v : ℝ) : ℝ := (U55 : ℝ)*Real.log (v/t)-(v-t)

def dampedPrimeMass (n : ℕ) (t v : ℝ) : ℝ :=
  ∑ q ∈ primesIn (cut55 n t) (cut55 n v),
    (((U55 : ℝ) - logCoordinate n q)/(q : ℝ)) *
    Real.exp (2*lowerEll*(logCoordinate n q-v))

def delayFlat : ℝ :=
  let s := 2*lowerEll*(edgeAt 1-edgeAt 0)
  (1-Real.exp (-s))/s

def InRow (i : ℕ) (r : Row) : Prop :=
  ∃ c ∈ rayChunks, ∃ j : ℕ, c.rows[j]? = some r ∧ i = c.enter.index+j

end

end Legendre.P2.Smooth.Ray55
