import Legendre.P2.Smooth.Discharge.Wheel.PackedScan

namespace Legendre.P2.Smooth.Wheel.PackedScan

/-- Evaluate a binary doubling chain while sharing each intermediate
packed word. The fields are the chain length and packed sum. -/
def evalDbl (w Z : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | f+1, k =>
    if k = 0 then (0,0) else
      let prev := evalDbl w Z f (k/2)
      let l := prev.1+prev.1
      let c := prev.2+(prev.2 >>> (w*prev.1))
      if k%2 = 0 then (l,c) else (l+1,c+(Z >>> (w*l)))

theorem evalDbl_spec (w Z f k : ℕ) :
    evalDbl w Z f k = ((dbl .one f k).len,(dbl .one f k).eval w Z) := by
  induction f generalizing k with
  | zero => rfl
  | succ f ih =>
    simp only [evalDbl,dbl]
    split
    · rfl
    · rw [ih]
      split <;> rfl

def fastWin (v : ℕ) (ps : List ℕ) (B : ℕ) : ℕ × ℕ :=
  let pair := evalDbl (v+1) (zext (v+1) ps.prod B ps) 18 B
  (pair.1,pair.2 % powTwo ((v+1)*ps.prod))

def fastScanMax (v : ℕ) (ps : List ℕ) (B K : ℕ) : Bool :=
  let c := fastWin v ps B
  Nat.beq c.1 B && decide (B ≤ ps.prod ∧ B < 2^v ∧ K < 2^v) &&
  Nat.beq ((c.2 + (powTwo v-1-K)*repN (v+1) ps.prod) &&&
    (powTwo v*repN (v+1) ps.prod)) 0

def fastScanMin (v : ℕ) (ps : List ℕ) (B k : ℕ) : Bool :=
  let c := fastWin v ps B
  Nat.beq c.1 B && decide (B ≤ ps.prod ∧ B < 2^v ∧ k ≤ B) &&
  Nat.beq (((B*repN (v+1) ps.prod-c.2)+(powTwo v-1-(B-k))*repN (v+1) ps.prod) &&&
    (powTwo v*repN (v+1) ps.prod)) 0

theorem fastScanMax_sound {v B K : ℕ} {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime)
    (h : fastScanMax v ps B K = true) : ∀ s, wheelCount ps.prod s B ≤ K := by
  apply scanMax_sound (g := dbl .one 18 B) (E := B) hp
  simpa only [scanMax,winLow,fastScanMax,fastWin,evalDbl_spec,le_refl,true_and] using h

theorem fastScanMin_sound {v B k : ℕ} {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime)
    (h : fastScanMin v ps B k = true) : ∀ s, k ≤ wheelCount ps.prod s B := by
  apply scanMin_sound (g := dbl .one 18 B) (E := B) hp
  simpa only [scanMin,winLow,fastScanMin,fastWin,evalDbl_spec,le_refl,true_and] using h

end Legendre.P2.Smooth.Wheel.PackedScan
