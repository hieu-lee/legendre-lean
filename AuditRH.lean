import Legendre.EarlyTwoRH
import Legendre.P2.Final.AssemblyRH
import Legendre.P2.Primes.IntegratedPsi
import Legendre.ProofGateSupport

/-!
# Audit of the results that use the pinned Riemann hypothesis

Every module that imports grh-lean or schoenfeld-rh-lean loads all of
Mathlib, so these modules are kept out of `Legendre` and `Audit`. This file
imports all of them; the default target checks that, so Lake rebuilds this
audit only when one of them or a module they import changes.
-/

#audit_legendre

#print axioms Legendre.ExplicitMertens.schoenfeld
#print axioms Legendre.Two.early_segment_P2
#print axioms Legendre.Two.early_squarefree_P2
#print axioms Legendre.P2.Primes.integratedPsiError_le_of_RH
#print axioms Legendre.P2.Primes.integratedPsiBound
#print axioms Legendre.P2.Final.p2_of_ranges_rh
