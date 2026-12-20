import Legendre.P2.Smooth.RayModel
import Legendre.P2.Smooth.Ray55.Interfaces

/-! Analytic inputs for a smooth ray on its declared grid. -/

namespace Legendre.P2.Smooth.Ray

open Finset Greaves Ray55
noncomputable section

variable (R : Ray)

/-- The strict reciprocal staircase and product identity are shared across rays. -/
abbrev CenteredPrimeInputs : Prop := Ray55.CenteredPrimeInputs

/-- Weighted strict-prefix consequences of the centered estimate. The
undamped suffix pays one boundary error through U, and the exponential
weight pays its full variation inside the cell. -/
def AnchorAbelInputs : Prop :=
  CenteredPrimeInputs → ∀ n i r, R.InSlab n → R.InRow i r →
    |R.weightedPrimeSuffix n (R.edgeAt i) - R.weightedPrimeIntegral (R.edgeAt i) R.U| ≤ scaled r.loss ∧
    R.dampedPrimeMass n (R.edgeAt i) (R.edgeAt (i+1)) ≤
      R.weightedPrimeIntegral (R.edgeAt i) (R.edgeAt (i+1)) * R.delayFlat + scaled r.loss

def cutoff (n : ℕ) (p : ℕ) : ℕ := ⌊(R.logCoordinate n p-(R.a : ℝ))/(R.binPitch : ℝ)⌋₊

def repairAmplitude (n : ℕ) (r : Row) (p : ℕ) : ℝ :=
  match r.corrections.find? (fun c => c.bin == R.cutoff n p) with
  | none => 0
  | some c => scaled c.amplitude

def repairPrimes (n i : ℕ) : Finset ℕ := primesIn (R.z n) (R.cap n i)

def activePolynomial (n i : ℕ) (r : Row) (d : ℕ) : ℝ :=
  match r.method with
  | .ordinary => ∑ p ∈ R.repairPrimes n i,
      if p ∣ d then R.repairAmplitude n r p * Selberg.weight (R.auxiliary n i p) (d/p) else 0
  | _ => 0

def basePolynomial (n i : ℕ) (r : Row) (d : ℕ) : ℝ :=
  match r.method with
  | .ordinary => Selberg.weight (R.gramSupport n i) d
  | .tilt k => (1 - (k : ℝ)/256)*Selberg.weight (R.gramSupport n i) d +
      ((k : ℝ)/256)*Selberg.weight (R.tiltSupport n i) d
  | .wheel _ _ => 0

def baseSupport (n i : ℕ) (r : Row) : Finset ℕ :=
  match r.method with
  | .ordinary => R.gramSupport n i
  | .tilt _ => R.gramSupport n i ∪ R.tiltSupport n i
  | .wheel _ _ => ∅

def activeSupport (n i : ℕ) (r : Row) : Finset ℕ :=
  match r.method with
  | .ordinary => (R.repairPrimes n i).biUnion (fun p => (R.auxiliary n i p).image (p * ·))
  | _ => ∅

def nominalSquare (D : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, f d * f e / (d.lcm e : ℝ)

def priceRatio (n q : ℕ) : ℝ := (q : ℝ)/R.unit n

def InPrimeCell (n i q : ℕ) : Prop :=
  q ∈ primesIn (R.cut n (R.edgeAt i)) (R.cut n (R.edgeAt (i+1)))

def polynomial (n i : ℕ) (r : Row) (d : ℕ) : ℝ :=
  R.basePolynomial n i r d + R.activePolynomial n i r d

def polynomialValue (n i : ℕ) (r : Row) (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, R.polynomial n i r d

/-- Selberg correction validity, the Gram price of the base and its
correction's diagonal and shell main terms. The charges are pointwise on
the actual quotient, including omitted singleton bins. -/
def CorrectionGramShellInputs : Prop :=
  ∀ n i q r, R.InSlab n → R.InRow i r → R.InPrimeCell n i q →
    (match r.method with
    | .wheel _ _ => True
    | _ =>
      (∀ m ∈ squareWindow n, q ∣ m → R.linearCharge n (m/q) q ≤
        R.deficit n q * (R.polynomialValue n i r (m/q))^2) ∧
      (∀ d, d ∉ R.baseSupport n i r ∪ R.activeSupport n i r → R.polynomial n i r d = 0) ∧
      R.ell n * nominalSquare (R.baseSupport n i r ∪ R.activeSupport n i r) (R.polynomial n i r) ≤
        scaled (r.heights.main+r.heights.diagonal+r.heights.cross))

def attenuation (n i q : ℕ) : ℝ :=
  Real.exp (2*R.lowerEll*(R.logCoordinate n q-R.edgeAt (i+1)))

/-- The signed periodic discrepancy of the primary square. For a tilt the
primary coefficient has the factor (1−k/256); the small axis is paid in
the separate mixed absolute estimate. -/
def primaryPolynomial (n i : ℕ) (r : Row) (d : ℕ) : ℝ :=
  match r.method with
  | .wheel _ _ => 0
  | .ordinary => Selberg.weight (R.gramSupport n i) d
  | .tilt k => (1-(k : ℝ)/256) * Selberg.weight (R.gramSupport n i) d

def primaryError (n i q : ℕ) (r : Row) : ℝ :=
  R.signedSquareError n q (R.gramSupport n i) (R.gramSupport n i)
    (R.primaryPolynomial n i r) (R.primaryPolynomial n i r)

def totalError (n i q : ℕ) (r : Row) : ℝ :=
  R.signedSquareError n q (R.baseSupport n i r ∪ R.activeSupport n i r)
    (R.baseSupport n i r ∪ R.activeSupport n i r) (R.polynomial n i r) (R.polynomial n i r)

/-- Signed periodic primitive bound, in A/ℓ units per reciprocal outer prime. -/
def SignedPeriodicInputs : Prop :=
  ∀ n i q r, R.InSlab n → R.InRow i r → R.InPrimeCell n i q →
    R.priceRatio n q * R.primaryError n i q r ≤ R.attenuation n i q * scaled r.heights.signed

/-- The mixed and auxiliary moment bound, including the two ordered cross
terms between the primary part and the correction or tilt. -/
def MixedMomentInputs : Prop :=
  ∀ n i q r, R.InSlab n → R.InRow i r → R.InPrimeCell n i q →
    |R.priceRatio n q * (R.totalError n i q r - R.primaryError n i q r)| ≤
      R.attenuation n i q * scaled r.heights.mixed

/-- The actual normalized rough-count quote for the selected wheel rows,
including the layer refinement where selected. -/
def WheelLayerInputs : Prop :=
  ∀ n i q r lo hi, R.InSlab n → R.InRow i r → R.InPrimeCell n i q →
    r.method = .wheel lo hi →
    R.priceRatio n q * R.quotient n q (fun v => I v (R.z n)) ≤ scaled r.heights.wheel

/-- The linear Greaves pointwise inequality, with its least-mark penalty
and the same weight in the rooting and outer subtraction. -/
def LinearGreavesInputs : Prop :=
  ∀ n, R.InSlab n →
    (∀ m ∈ squareWindow n, R.linearLedger n m ≤
      (R.W : ℝ) * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0)) ∧
    (∀ i q, R.InPrimeCell n i q → ∀ v, R.linearCharge n v q ≤ R.deficit n q * I v (R.z n))

/-- The positive Tree, marks and bad-square transfers evaluated in this ray.
Each scalar includes its own floor, Abel or square-error allowance. -/
def PositiveRayInputs : Prop :=
  CenteredPrimeInputs → ∀ n, R.InSlab n →
    (R.rootGrant : ℝ) ≤ R.root n ∧
    (R.markGrant : ℝ) ≤ R.marks n ∧
    R.bad n ≤ (R.badCap : ℝ)

end
end Legendre.P2.Smooth.Ray
