import Legendre.P2.Fourier.Window
import Legendre.P2.Greaves.Ledger
import Legendre.P2.Selberg.Gram
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The bilinear price `BilinearPrices l` of design A §4, stated for a variable
evaluation point `l`. The Tail uses it at `l = 395`. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

abbrev tau : ℚ := 27/50
abbrev delta : ℚ := 27/100
abbrev supportFactor : ℚ := 10331/100000
abbrev topExponent : ℚ := (2 * (1 + 1 / 10^24) / tau - 1) / 3

def epsilon (t : ℝ) : ℝ :=
  (0.042 * t + 3.6 / t) * Real.exp (-t/2) + 3 * Real.exp (-t)

inductive FourierMethod
  | q | d | ge
  deriving DecidableEq

def axes (mode : FourierMethod) (v H : ℝ) : ℝ × ℝ :=
  let a := (tau : ℝ) * v
  if mode = .ge then (a + (H-a)/2, (H-a)/2) else (a, H-a)

def dyadicSum (ge : Bool) (p : ℝ) : ℝ :=
  let z := (2 : ℝ) ^ (-p)
  if ge then (0.694 / (1-z) + 1.48) / (1-z) - 1.17 - 0.36*z - 0.14*z^2
  else 1 / (1-z)

def baseExponent (mode : FourierMethod) (v H i j z : ℝ) : ℝ :=
  let (a, b) := axes mode v H
  let (i, j) := if mode = .d then (j, i) else (i, j)
  i*a + j*b + z - 1/2 + max 0 z * (H-1/2)

/-- The four powers from the Cauchy expansion in design A §4, in table order. -/
def fourierPowers : List (ℚ × ℚ × ℚ) :=
  [(1, 1/2, 0), (1/2, 1, 0), (3/2, 3/2, -1/2), (1/4, 3/4, 1/4)]

/-- The exponents which absorb the growing factors on the whole ray. -/
def FourierDecay (mode : FourierMethod) (l v H : ℝ) : Prop :=
  (mode ≠ .ge → 1 ≤ (1/2 - (tau : ℝ)*v) * l) ∧
  ∀ p ∈ fourierPowers,
    baseExponent mode v H p.1 p.2.1 p.2.2 * l ≤
      if p.2.2 < 0 then -(3/2) else -1

def fourierScale (mode : FourierMethod) (l t v H G J i j z : ℝ) : ℝ :=
  let ge := mode == .ge
  let E := baseExponent mode v H i j z
  let f := max 0 z
  let (i, j) := if mode = .d then (j, i) else (i, j)
  let A : ℝ := if ge then 1 else supportFactor
  let geom := dyadicSum ge (i+f) * dyadicSum ge (j+f)
  let saving := if ge then
    (if z < 0 then 12 else 33) * Real.exp (-(i+j+2*f)*J) / (G * (tau : ℝ) * l)^2
    else if E*l ≤ (if z < 0 then -(5/2) else -2) then
      1 - Real.exp (-(i+f)*(Real.log 2 + (tau : ℝ)*(v-t)*l))
    else 1
  geom * saving * A^j * l * Real.exp (E*l)

/-- The prime support density at the evaluation point. -/
def primeBoxDensity (l t Δ : ℝ) : ℝ :=
  let w := (tau : ℝ)*t*l - 1
  min Δ (min (1/(2*w) + 2*epsilon w) 0.26)

/-- Design A §4 evaluated at the lower point l. The terms are diagonal, constant, harmonic,
square-root spacing, and (for odd labels) the separately counted tiny boxes. -/
def fourierPrice (mode : FourierMethod) (l t v H Δ G J : ℝ) : ℝ :=
  let ge := mode == .ge
  let qDensity := primeBoxDensity l t Δ
  let (x, y) := if ge then (Δ, 1) else if mode = .d then (0.26, qDensity) else (qDensity, 0.26)
  let η := if ge then 1 else 0.26
  let A : ℝ := if ge then 1 else supportFactor
  let W₀ := (2 + Real.log (4*(1-(delta : ℝ))/(delta : ℝ))) / Real.pi
  let P₀ := 16/(3*Real.pi) * (A / (Real.pi*(delta : ℝ)*(if ge then 2 else 1)))^(1/4 : ℝ)
  let F := fourierScale mode l t v H G J
  let err :=
    Real.sqrt (x*η*y) * W₀ * F 1 (1/2) 0 +
    1.59 * Real.sqrt x * y * W₀ * F (1/2) 1 0 +
    Real.sqrt (x*y*l) * (3/Real.pi) * F (3/2) (3/2) (-1/2) +
    (if ge then 2.84 else 2.39) * Real.sqrt x * y * P₀ * F (1/4) (3/4) (1/4) +
    (if ge then 0 else 64*l*Δ * Real.exp (((tau : ℝ)*v-1/2)*l))
  ((topExponent : ℝ)-t)*(tau : ℝ)/(1-(delta : ℝ)) * err

def outerPrimes (ℓ t v : ℝ) : Finset ℕ :=
  Greaves.primesIn (Real.exp (ℓ*t)) (Real.exp (ℓ*v))

def oddError (n q : ℕ) (ds : Finset ℕ) (coeff : ℕ → ℝ) : ℝ :=
  ∑ d ∈ ds, coeff d * residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) (2*q*d) (q*d)

def geError (n q : ℕ) (R z : ℝ) : ℝ :=
  ∑ d₁ ∈ Selberg.support R z, ∑ d₂ ∈ Selberg.support R z,
    Selberg.weight (Selberg.support R z) d₁ * Selberg.weight (Selberg.support R z) d₂ *
      residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) (q * d₁.lcm d₂) 0

/-- Design A §4, spacing through evaluation. The odd modes separate the
prime axis from a single bounded odd divisor axis and use offset 1/2.
The ge mode uses two optimal Selberg weights and the gcd/coprimality
expansion. The conclusion bounds signed remainder sums in units of
averaged length divided by log D. The five terms of the bound include
both endpoints of the integrated floor wave and the Euler factors 33/12
for the ge decomposition. -/
def BilinearPrices (l : ℝ) : Prop :=
  ∀ (mode : FourierMethod) (n : ℕ) (t v H Δ : ℝ),
    let L := Real.log ((n : ℝ)^2)
    let ℓ := (tau : ℝ)*L
    let σ := H/(tau : ℝ)-v
    200 ≤ l → l ≤ L → 0 < t → t < v → v ≤ (topExponent : ℝ) →
    H ≥ 1/2 → 0 < σ → 18 ≤ (tau : ℝ)*t*l-1 →
    FourierDecay mode l v H →
    (∑ q ∈ outerPrimes ℓ t v, 1/(q : ℝ)) ≤ Δ →
    (∀ M : ℝ, 0 < M → Set.Nonempty {q : ℕ | q ∈ outerPrimes ℓ t v ∧ M/2 < (q : ℝ) ∧ (q : ℝ) ≤ M} →
      (((outerPrimes ℓ t v).filter (fun q : ℕ => M/2 < (q : ℝ) ∧ (q : ℝ) ≤ M)).card : ℝ) ≤
        M * (1/(2*((tau : ℝ)*t*l-1)) + 2*epsilon ((tau : ℝ)*t*l-1))) →
    let normalization := ℓ / shortLength n
    let C : ℕ → ℝ := fun q => (topExponent : ℝ) - Real.log q / ℓ
    (if mode = .ge then
      ∀ (c G J : ℝ), 0 < c → c ≤ t → 0 < G → 0 ≤ J →
        let R := Real.exp (σ*ℓ/2-J)
        let z := Real.exp (c*ℓ)
        1 < R → G*ℓ ≤ Selberg.gram (Selberg.support R z) →
        normalization * (∑ q ∈ outerPrimes ℓ t v, C q * geError n q R z)
          ≤ fourierPrice mode l t v H Δ G J
    else
      ∀ (ds : Finset ℕ) (coeff : ℕ → ℝ),
        (∀ d ∈ ds, d % 2 = 1 ∧ (d : ℝ) < (supportFactor : ℝ) * Real.exp (σ*ℓ) ∧ |coeff d| ≤ 1) →
        normalization * (∑ q ∈ outerPrimes ℓ t v, C q * oddError n q ds coeff)
          ≤ fourierPrice mode l t v H Δ 1 0)


end
end Legendre.P2.Fourier
