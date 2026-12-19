-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/H23/Prefix.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Capacity.PrimeTable
import Legendre.P2.Capacity.SieveData

/-! S9 §4. Computational certificates for consecutive prime blocks.
The initial table and every step are checked at the two adjacent endpoints. -/
namespace Legendre.P2.Capacity

inductive PrefixChecked : ℕ → Array SieveEntry → Prop where
  | initial : PrefixChecked 0 sieveInit
  | advance {a b : ℕ} {v w : Array SieveEntry} :
      PrefixChecked a v → a ≤ b → b ≤ 65536 →
      (primeList a b).foldl sieveStep v = w → PrefixChecked b w

end Legendre.P2.Capacity
