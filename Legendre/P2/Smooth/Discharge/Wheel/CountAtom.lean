import Legendre.P2.Smooth.Discharge.Wheel.AffineWheel
import Legendre.P2.Smooth.Discharge.Wheel.PackedDouble

namespace Legendre.P2.Smooth.Wheel

open PackedScan

structure CountAtom where
  use19 : Bool
  lower : Bool
  width : ℕ
  bound : ℕ
  deriving DecidableEq

def CountAtom.primes (a : CountAtom) : List ℕ := if a.use19 then wheel19 else wheel17

def CountAtom.modulus (a : CountAtom) : ℕ := if a.use19 then modulus19 else modulus17

def CountAtom.Sound (a : CountAtom) : Prop :=
  if a.lower then ∀ u, a.bound ≤ wheelCount a.modulus u a.width
  else ∀ u, wheelCount a.modulus u a.width ≤ a.bound

/-- The addition chain and packed comparisons consume the archived width
and one directed count. The bit size keeps every field below the carry
bit, and the padding is exactly one requested block width. -/
def CountAtom.check (a : CountAtom) (bits : ℕ) : Bool :=
  if a.lower then fastScanMin bits a.primes a.width a.bound
  else fastScanMax bits a.primes a.width a.bound

theorem CountAtom.sound {a : CountAtom} {bits : ℕ} (h : a.check bits = true) : a.Sound := by
  have hp : ∀ p ∈ a.primes, p.Prime := by
    intro p hp
    unfold primes at hp
    split at hp
    · exact wheel19_primes p hp
    · exact wheel17_primes p hp
  have hM : a.primes.prod = a.modulus := by
    unfold primes modulus
    split
    · exact wheel19_derivation
    · exact wheel17_derivation
  by_cases hl : a.lower = true
  · simp only [check,hl,ite_true] at h
    simp only [Sound,hl,ite_true,← hM]
    exact fastScanMin_sound hp h
  · simp only [check,ite_eq_right hl] at h
    simp only [Sound,ite_eq_right hl,← hM]
    exact fastScanMax_sound hp h

end Legendre.P2.Smooth.Wheel
