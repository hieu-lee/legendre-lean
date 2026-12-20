import Legendre.P2.Smooth.Ray55.Model
import Legendre.P2.Smooth.PrimeBands

/-! Mathematical interfaces for the [55,70] receipt. Each inequality uses
the same grid, ordinary inputs and normalization as the checked rows. -/

namespace Legendre.P2.Smooth.Ray55

open Finset Greaves
noncomputable section

def tailPowers (z : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ z ≤ (p : ℝ) then
    -Real.log (1-(p : ℝ)⁻¹)-(p : ℝ)⁻¹ else 0

def primeDiscrepancy (center z : ℝ) : ℝ :=
  reciprocalPrefix z - Real.log (Real.log z) - center

/-- The strict reciprocal staircase with one center and the product identity
at the same strict endpoint. The finite anchor is used below log 7. -/
def CenteredPrimeInputs : Prop :=
  ∃ center : ℝ, ∃ E : ℝ → ℝ, AntitoneOn E (Set.Ici 4) ∧
    (∀ x : ℝ, 0 < x → 4 ≤ Real.log x → |primeDiscrepancy center x| ≤ E (Real.log x)) ∧
    (∀ t : ℝ, 7 ≤ t → E t ≤ (if 23 ≤ t then 0.21 else if 11 ≤ t then 1 else 2.5)/t^3) ∧
    (∀ z : ℝ, 2 < z → Real.log (oddDensity z) =
      Real.log 2 - Real.eulerMascheroniConstant - Real.log (Real.log z) -
        primeDiscrepancy center z + tailPowers z)

/-- Weighted strict-prefix consequences of the centered estimate. The
undamped suffix pays one boundary error through U, and the exponential
weight pays its full variation inside the cell. -/
def AnchorAbelInputs : Prop :=
  CenteredPrimeInputs → ∀ n i r, InSlab n → InRow i r →
    |weightedPrimeSuffix n (edgeAt i) - weightedPrimeIntegral (edgeAt i) U55| ≤ scaled55 r.loss ∧
    dampedPrimeMass n (edgeAt i) (edgeAt (i+1)) ≤
      weightedPrimeIntegral (edgeAt i) (edgeAt (i+1)) * delayFlat + scaled55 r.loss

def cutoff55 (n : ℕ) (p : ℕ) : ℕ := ⌊(logCoordinate n p-(a55 : ℝ))*500⌋₊

def repairAmplitude (n : ℕ) (r : Row) (p : ℕ) : ℝ :=
  match r.corrections.find? (fun c => c.bin == cutoff55 n p) with
  | none => 0
  | some c => scaled55 c.amplitude

def repairPrimes (n i : ℕ) : Finset ℕ := primesIn (z55 n) (cap55 n i)

def activePolynomial (n i : ℕ) (r : Row) (d : ℕ) : ℝ :=
  match r.method with
  | .ordinary => ∑ p ∈ repairPrimes n i,
      if p ∣ d then repairAmplitude n r p * Selberg.weight (auxiliary55 n i p) (d/p) else 0
  | _ => 0

def basePolynomial (n i : ℕ) (r : Row) (d : ℕ) : ℝ :=
  match r.method with
  | .ordinary => Selberg.weight (gram55 n i) d
  | .tilt k => (1 - (k : ℝ)/256)*Selberg.weight (gram55 n i) d +
      ((k : ℝ)/256)*Selberg.weight (tiltGram55 n i) d
  | .wheel _ _ => 0

def baseSupport (n i : ℕ) (r : Row) : Finset ℕ :=
  match r.method with
  | .ordinary => gram55 n i
  | .tilt _ => gram55 n i ∪ tiltGram55 n i
  | .wheel _ _ => ∅

def activeSupport (n i : ℕ) (r : Row) : Finset ℕ :=
  match r.method with
  | .ordinary => (repairPrimes n i).biUnion (fun p => (auxiliary55 n i p).image (p * ·))
  | _ => ∅

def nominalSquare (D : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, f d * f e / (d.lcm e : ℝ)

def priceRatio (n q : ℕ) : ℝ := (q : ℝ)/unit55 n

def InPrimeCell (n i q : ℕ) : Prop :=
  q ∈ primesIn (cut55 n (edgeAt i)) (cut55 n (edgeAt (i+1)))

def polynomial (n i : ℕ) (r : Row) (d : ℕ) : ℝ :=
  basePolynomial n i r d + activePolynomial n i r d

def polynomialValue (n i : ℕ) (r : Row) (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, polynomial n i r d

/-- Selberg correction validity, the Gram price of the base and its
correction's diagonal and shell main terms. The charges are pointwise on
the actual quotient, including omitted singleton bins. -/
def CorrectionGramShellInputs : Prop :=
  ∀ n i q r, InSlab n → InRow i r → InPrimeCell n i q →
    (match r.method with
    | .wheel _ _ => True
    | _ =>
      (∀ m ∈ squareWindow n, q ∣ m → linearCharge n (m/q) q ≤
        deficit n q * (polynomialValue n i r (m/q))^2) ∧
      (∀ d, d ∉ baseSupport n i r ∪ activeSupport n i r → polynomial n i r d = 0) ∧
      ell55 n * nominalSquare (baseSupport n i r ∪ activeSupport n i r) (polynomial n i r) ≤
        scaled55 (r.heights.main+r.heights.diagonal+r.heights.cross))

def attenuation (n i q : ℕ) : ℝ :=
  Real.exp (2*lowerEll*(logCoordinate n q-edgeAt (i+1)))

/-- The signed periodic discrepancy of the primary square. For a tilt the
primary coefficient has the factor (1−k/256); the small axis is paid in
the separate mixed absolute estimate. -/
def primaryPolynomial (n i : ℕ) (r : Row) (d : ℕ) : ℝ :=
  match r.method with
  | .wheel _ _ => 0
  | .ordinary => Selberg.weight (gram55 n i) d
  | .tilt k => (1-(k : ℝ)/256) * Selberg.weight (gram55 n i) d

def primaryError (n i q : ℕ) (r : Row) : ℝ :=
  signedSquareError n q (gram55 n i) (gram55 n i)
    (primaryPolynomial n i r) (primaryPolynomial n i r)

def totalError (n i q : ℕ) (r : Row) : ℝ :=
  signedSquareError n q (baseSupport n i r ∪ activeSupport n i r)
    (baseSupport n i r ∪ activeSupport n i r) (polynomial n i r) (polynomial n i r)

/-- Signed periodic primitive bound, in A/ℓ units per reciprocal outer prime. -/
def SignedPeriodicInputs : Prop :=
  ∀ n i q r, InSlab n → InRow i r → InPrimeCell n i q →
    priceRatio n q * primaryError n i q r ≤ attenuation n i q * scaled55 r.heights.signed

/-- The mixed and auxiliary moment bound, including the two ordered cross
terms between the primary part and the correction or tilt. -/
def MixedMomentInputs : Prop :=
  ∀ n i q r, InSlab n → InRow i r → InPrimeCell n i q →
    |priceRatio n q * (totalError n i q r - primaryError n i q r)| ≤
      attenuation n i q * scaled55 r.heights.mixed

/-- The actual normalized rough-count quote for the selected wheel rows,
including the layer refinement where selected. -/
def WheelLayerInputs : Prop :=
  ∀ n i q r lo hi, InSlab n → InRow i r → InPrimeCell n i q →
    r.method = .wheel lo hi →
    priceRatio n q * quotient55 n q (fun v => I v (z55 n)) ≤ scaled55 r.heights.wheel

/-- The linear Greaves pointwise inequality, with its least-mark penalty
and the same weight in the rooting and outer subtraction. -/
def LinearGreavesInputs : Prop :=
  ∀ n, InSlab n →
    (∀ m ∈ squareWindow n, linearLedger n m ≤
      (W55 : ℝ) * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0)) ∧
    (∀ i q, InPrimeCell n i q → ∀ v, linearCharge n v q ≤ deficit n q * I v (z55 n))

/-- The positive Tree, marks and bad-square transfers evaluated in this ray.
Each scalar includes its own floor, Abel or square-error allowance. -/
def PositiveRayInputs : Prop :=
  CenteredPrimeInputs → ∀ n, InSlab n →
    (2.165110104557 : ℝ) ≤ root55 n ∧
    (0.148373650277 : ℝ) ≤ marks55 n ∧
    bad55 n ≤ (0.022211610242 : ℝ)

end
end Legendre.P2.Smooth.Ray55
