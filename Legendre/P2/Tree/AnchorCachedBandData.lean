import Legendre.P2.Tree.AnchorBandData
import Legendre.P2.Capacity.PrimeTable

namespace Legendre.P2.Tree.Anchor

def walkCached : List ℕ → (ℕ × ℕ) → (ℕ × ℕ)
  | [], v => v
  | p :: ps, (lo, hi) =>
    walkCached ps (lo * (p - 1) / p, (hi * (p - 1) + (p - 1)) / p)

/-- Rounded product update on the already certified cached primes. -/
noncomputable def cachedBand (a b : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  walkCached (Capacity.primeList (a + 1) (b + 1)) v

/-- Check the log upper quote as adjacent cached cells are consumed. -/
noncomputable def checkCachedProductBand (k : ℕ) :
    ℕ → (ℕ × ℕ) → List ℕ → (ℕ × ℕ) × Bool
  | _, seed, [] => (seed, true)
  | a, seed, d :: ds =>
    let b := a+d
    let next := checkCachedProductBand k b (cachedBand a b seed) ds
    (next.1, decide (bandLogUpper k b * seed.2 * 10^4 ≤ 11266 * 10^9 * 10^15) && next.2)

end Legendre.P2.Tree.Anchor
