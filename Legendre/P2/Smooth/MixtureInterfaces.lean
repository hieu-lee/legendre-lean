import Legendre.P2.Smooth.MixtureDirectedSound
import Legendre.P2.Smooth.RayLedger
import Legendre.P2.Selberg.Gram

/-! Contracts for rays with a mixture of four nested smooth supports.
The geometry and the quote conventions match the Mixture lane's
Geometry, Interfaces, and Quote modules. -/

namespace Legendre.P2.Smooth

open Finset Greaves Ray55
noncomputable section

structure MixtureRay where
  carrier : Ray
  chunks : List MixtureReceipt.Chunk
  radiusOffset : ℚ
  phase : Nat

namespace MixtureRay

open _root_.Legendre.P2.Interval

variable (E : MixtureRay)

def phaseExprLo : Expr :=
  .div (.exp (.lit (4*E.radiusOffset))) (.lit (E.carrier.tau*E.carrier.lo))

def phaseExprHi : Expr :=
  .div (.exp (.lit (4*E.radiusOffset*E.carrier.hi/E.carrier.lo)))
    (.lit (E.carrier.tau*E.carrier.hi))

def phaseBound : ℚ :=
  (E.phase : ℚ)/unitScale * (16*E.carrier.delta*(1-E.carrier.delta))

structure Certificate : Prop where
  rayChecked : E.carrier.Certificate
  carrier_eq : E.carrier.chunks = E.chunks.map MixtureReceipt.Chunk.carrier
  chunks : E.chunks.all (MixtureReceipt.Chunk.check E.carrier.parameters E.carrier.header E.phase) = true
  phase_lo_lt : Expr.checkLT 96 24 (fun _ => Box.point 0) E.phaseExprLo (.lit E.phaseBound) = true
  phase_hi_lt : Expr.checkLT 96 24 (fun _ => Box.point 0) E.phaseExprHi (.lit E.phaseBound) = true

def InRow (i : ℕ) (r : MixtureReceipt.Row) : Prop :=
  ∃ c ∈ E.chunks, ∃ j : ℕ, c.rows[j]? = some r ∧ i = c.enter.index+j

/-- The Selberg majorant, support and Gram/shell bound for the fallback
rows of this ray. -/
def LegacyCorrectionGramShellInputs : Prop :=
  ∀ n i q r, E.carrier.InSlab n → E.InRow i (.legacy r) → E.carrier.InPrimeCell n i q →
    E.carrier.CorrectionGramShellAt n i q r

/-- The signed periodic estimate for the fallback rows of this ray. -/
def LegacySignedPeriodicInputs : Prop :=
  ∀ n i q r, E.carrier.InSlab n → E.InRow i (.legacy r) → E.carrier.InPrimeCell n i q →
    E.carrier.priceRatio n q * E.carrier.primaryError n i q r ≤
      E.carrier.attenuation n i q * Ray.scaled r.heights.signed

/-- The mixed moment estimate for the fallback rows of this ray. -/
def LegacyMixedMomentInputs : Prop :=
  ∀ n i q r, E.carrier.InSlab n → E.InRow i (.legacy r) → E.carrier.InPrimeCell n i q →
    |E.carrier.priceRatio n q * (E.carrier.totalError n i q r-E.carrier.primaryError n i q r)| ≤
      E.carrier.attenuation n i q * Ray.scaled r.heights.mixed

def rAt (i : Nat) : ℝ :=
  (1/(2*(E.carrier.tau : ℝ))-E.carrier.edgeAt (i+1))/2 +
    (E.radiusOffset : ℝ)/E.carrier.lowerEll

def support (n i : Nat) : Finset ℕ :=
  Legendre.P2.Selberg.support (Real.exp (E.rAt i * E.carrier.ell n)) (E.carrier.cap n i)

def base (n i d : Nat) : ℝ :=
  let z := E.rAt i * E.carrier.ell n
  let c := E.carrier.cap n i
  (42/100) * Selberg.weight (E.support n i) d +
    (32/100) * Selberg.weight (Legendre.P2.Selberg.support (Real.exp (z-0.32)) c) d +
    (18/100) * Selberg.weight (Legendre.P2.Selberg.support (Real.exp (z-0.70)) c) d +
    (8/100) * Selberg.weight (Legendre.P2.Selberg.support (Real.exp (z-1.25)) c) d

def auxiliary (n i p : Nat) : Finset ℕ :=
  let z := E.rAt i * E.carrier.ell n
  (E.support n i).filter (fun d =>
    (d : ℝ) < Real.exp (z-E.carrier.repairOffset)/p ∧ ¬ p ∣ d)

def polynomial (n i : Nat) (r : MixtureReceipt.MixtureRow) (d : Nat) : ℝ :=
  E.base n i d +
    ∑ p ∈ E.carrier.repairPrimes n i,
      E.carrier.repairAmplitude n (MixtureReceipt.Row.carrier (.mixture r)) p *
        (if p ∣ d then Selberg.weight (E.auxiliary n i p) (d/p) else 0)

def primaryError (n i q : Nat) : ℝ :=
  E.carrier.signedSquareError n q (E.support n i) (E.support n i) (E.base n i) (E.base n i)

def totalError (n i q : Nat) (r : MixtureReceipt.MixtureRow) : ℝ :=
  E.carrier.signedSquareError n q (E.support n i) (E.support n i) (E.polynomial n i r) (E.polynomial n i r)

def fee : ℝ :=
  max (Real.exp (4*(E.radiusOffset : ℝ)) / E.carrier.lowerEll)
    (Real.exp (4*(E.radiusOffset : ℝ)*E.carrier.hi/E.carrier.lo) / E.carrier.upperEll) /
    (16*(E.carrier.delta : ℝ)*(1-(E.carrier.delta : ℝ)))

/-- The four-support Selberg majorant, support and three analytic quotes
at the directed atoms. Nominal shell charges remain separate. The signed
and mixed prices use the real endpoint fee and the exact radius decays. -/
def MixtureQuoteInputs : Prop :=
  ∀ n i q r, E.carrier.InSlab n → E.InRow i (.mixture r) → E.carrier.InPrimeCell n i q →
    (∀ m ∈ Ray.squareWindow n, q ∣ m → E.carrier.linearCharge n (m/q) q ≤
      E.carrier.deficit n q * (∑ d ∈ (m/q).divisors, E.polynomial n i r d)^2) ∧
    (∀ d ∉ E.support n i, E.polynomial n i r d = 0) ∧
    E.carrier.ell n * Ray.nominalSquare (E.support n i) (E.polynomial n i r) ≤
      MixtureReceipt.realMain r.atoms + Ray.scaled r.heights.diagonal + Ray.scaled r.heights.cross ∧
    E.carrier.priceRatio n q * E.primaryError n i q ≤ E.carrier.attenuation n i q *
      (E.fee * (Ray.scaled r.atoms.periodic * (MixtureReceipt.realBeta r.atoms)^2)) ∧
    |E.carrier.priceRatio n q * (E.totalError n i q r-E.primaryError n i q)| ≤
      E.carrier.attenuation n i q *
        (E.fee * (Ray.scaled r.atoms.auxiliary *
          (2*MixtureReceipt.realMoment r.atoms+Ray.scaled r.atoms.auxiliary)))

end MixtureRay
end
end Legendre.P2.Smooth
