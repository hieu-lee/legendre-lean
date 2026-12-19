-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/H23/SieveData.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Mathlib.Data.Nat.Log

/-! S9 §4. Fixed-point checkpoints for a dyadic capacity sieve. Initial
errors use the smooth F2b bound at δ ≥ 1/5. -/

namespace Legendre.P2.Capacity

structure SieveEntry where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Inhabited, Repr

abbrev sieveScale : ℕ := 1000000000000

def sieveInit : Array SieveEntry := Array.ofFn fun (k : Fin 85) =>
  let e := min (sieveScale * 32 / (2^k.val)) (sieveScale * 1024 / (2^(2*k.val))) + 1
  ⟨sieveScale - e, sieveScale + e⟩

def sieveShift (p : ℕ) := (p-1).log2 + 1

def sieveEntryStep (v : Array SieveEntry) (p k : ℕ) : SieveEntry :=
  let z := v[k]!
  let s := sieveShift p
  if s ≤ k then
    let w := v[k-s]!
    ⟨z.lo - (w.hi/p + 1), z.hi - w.lo/p⟩
  else ⟨0, z.hi⟩

def sieveStep (v : Array SieveEntry) (p : ℕ) : Array SieveEntry :=
  Array.ofFn fun (k : Fin 85) => sieveEntryStep v p k.val

end Legendre.P2.Capacity
