import Legendre.P2.Smooth.RayReceipt
import Legendre.P2.Smooth.Window
import Legendre.P2.Selberg.Outer
import Legendre.P2.Gram.Defs

namespace Legendre.P2.Smooth

open Ray55

/-- Analytic parameters and executable receipts for one smooth ray. -/
structure Ray where
  lo : ℕ
  hi : ℕ
  tau : ℚ
  a : ℚ
  b : ℚ
  delta : ℚ
  radiusOffset : ℚ
  repairOffset : ℚ
  binPitch : ℚ
  degreeSlack : ℚ
  rootGrant : ℚ
  markGrant : ℚ
  badCap : ℚ
  parameters : RayReceipt.Parameters
  header : Header
  chunks : List Chunk
  stop : Port
  supplyFloor : Nat
  debitTotal : Nat

namespace Ray

open Classical Finset Greaves
noncomputable section

variable (R : Ray)

def degree : ℚ := (1+R.degreeSlack)/R.tau
def U : ℚ := (2*R.degree-1)/3
def V : ℚ := (1-R.U)/2
def W : ℚ := R.U-R.V
def lowerEll : ℝ := (R.tau : ℝ)*R.lo
def upperEll : ℝ := (R.tau : ℝ)*R.hi

def logSquare (n : ℕ) : ℝ := Real.log ((n : ℝ)^2)
def InSlab (n : ℕ) : Prop := (R.lo : ℝ) ≤ logSquare n ∧ logSquare n ≤ R.hi
def ell (n : ℕ) : ℝ := (R.tau : ℝ)*logSquare n
def shortLength (n : ℕ) : ℝ := 2*(1-(R.delta : ℝ))*n
def shiftLength (n : ℕ) : ℝ := 2*(R.delta : ℝ)*n
def unit (n : ℕ) : ℝ := R.shortLength n / R.ell n

def cut (n : ℕ) (t : ℝ) : ℝ := Real.exp (R.ell n*t)
def logCoordinate (n q : ℕ) : ℝ := Real.log q / R.ell n
def z (n : ℕ) : ℝ := R.cut n R.a
def Z (n : ℕ) : ℝ := R.cut n R.b
def y (n : ℕ) : ℝ := R.cut n R.U

def linearWeight (n p : ℕ) : ℝ := min ((R.W : ℝ)) (R.logCoordinate n p - (R.V : ℝ))
def deficit (n q : ℕ) : ℝ := (R.W : ℝ) - R.linearWeight n q
def roughCut (n q : ℕ) : ℝ :=
  max (R.z n) (min (q : ℝ) (Real.sqrt (R.cut n 1 / q)))

def linearCharge (n v q : ℕ) : ℝ :=
  R.deficit n q * I v (R.roughCut n q) +
    ∑ p ∈ factorsBetween v (R.z n) (R.roughCut n q), R.linearWeight n p * I (v/p) q

def linearPenalty (n m : ℕ) : ℝ :=
  if Rough m (R.z n) ∧ ∃ p ∈ factorsBetween m (R.z n) (R.y n), p^2 ∣ m
    then R.linearWeight n m.minFac else 0

def linearLedger (n m : ℕ) : ℝ :=
  (R.W : ℝ) * I m (R.Z n) +
    (∑ p ∈ factorsBetween m (R.z n) (R.Z n), R.linearWeight n p * I (m/p) (R.Z n)) -
    (∑ q ∈ factorsBetween m (R.Z n) (R.y n), R.linearCharge n (m/q) q) -
    R.linearPenalty n m

def squareWindow (n : ℕ) : Finset ℕ := Ioo (n^2) ((n+1)^2)

def average (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ m ∈ squareWindow n, Window.translateWeight ((n : ℝ)^2) (R.shortLength n) (R.shiftLength n) m * f m

def quotient (n q : ℕ) (f : ℕ → ℝ) : ℝ :=
  R.average n (fun m => if q ∣ m then f (m/q) else 0)

def root (n : ℕ) : ℝ := R.average n (fun m => (R.W : ℝ) * I m (R.Z n)) / R.unit n

def marks (n : ℕ) : ℝ :=
  R.average n (fun m => ∑ p ∈ factorsBetween m (R.z n) (R.Z n),
    R.linearWeight n p * I (m/p) (R.Z n)) / R.unit n

def bad (n : ℕ) : ℝ := R.average n (R.linearPenalty n) / R.unit n

def outer (n : ℕ) (t : ℝ) : ℝ :=
  R.average n (fun m => ∑ q ∈ factorsBetween m (R.Z n) (R.cut n t),
    R.linearCharge n (m/q) q) / R.unit n

def scaled (v : Nat) : ℝ := (v : ℝ)/unitScale
def edgeAt (i : Nat) : ℝ := (edge R.header i : ℝ)/R.header.den

def rAt (i : Nat) : ℝ := (1/(2*(R.tau : ℝ))-R.edgeAt (i+1))/2 + (R.radiusOffset : ℝ)/R.lowerEll

def cAt (i : Nat) : ℝ := max (R.a : ℝ) (min (R.edgeAt i) ((1-R.edgeAt (i+1))/2))

def rTiltAt (i : Nat) : ℝ := min (2*(R.a : ℝ)) (R.rAt i - 2.8/R.lowerEll)

def radius (n i : ℕ) : ℝ := R.cut n (R.rAt i)
def cap (n i : ℕ) : ℝ := R.cut n (R.cAt i)

def gramSupport (n i : ℕ) : Finset ℕ := Legendre.P2.Gram.gramSupport (R.radius n i) (R.cap n i)
def tiltSupport (n i : ℕ) : Finset ℕ :=
  Legendre.P2.Gram.gramSupport (R.cut n (R.rTiltAt i)) (R.z n)

def auxiliary (n i p : ℕ) : Finset ℕ :=
  (Legendre.P2.Gram.gramSupport (R.radius n i * Real.exp (-(R.repairOffset : ℝ)) / p) (R.cap n i)).filter
    (fun d => ¬ p ∣ d)

def signedSquareError (n q : ℕ) (a b : Finset ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ d ∈ a, ∑ e ∈ b, f d * g e *
    Window.residueError ((n : ℝ)^2) (R.shortLength n) (R.shiftLength n) (q*d.lcm e) 0

def weightedPrimeSuffix (n : ℕ) (t : ℝ) : ℝ :=
  ∑ q ∈ primesIn (R.cut n t) (R.y n),
    ((R.U : ℝ) - R.logCoordinate n q)/(q : ℝ)

def weightedPrimeIntegral (t v : ℝ) : ℝ := (R.U : ℝ)*Real.log (v/t)-(v-t)

def dampedPrimeMass (n : ℕ) (t v : ℝ) : ℝ :=
  ∑ q ∈ primesIn (R.cut n t) (R.cut n v),
    (((R.U : ℝ) - R.logCoordinate n q)/(q : ℝ)) *
    Real.exp (2*R.lowerEll*(R.logCoordinate n q-v))

/-- Twice the lower log level times one outer-grid step. -/
def flatArgument : ℚ := 2*(R.tau*R.lo)*((R.header.stride : ℚ)/R.header.den)

def delayFlat : ℝ :=
  let s : ℝ := R.flatArgument
  (1-Real.exp (-s))/s

def InRow (i : ℕ) (r : Row) : Prop :=
  ∃ c ∈ R.chunks, ∃ j : ℕ, c.rows[j]? = some r ∧ i = c.enter.index+j

end
end Ray
end Legendre.P2.Smooth
