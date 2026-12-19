/-!
# Integer evaluator for the full Selberg Gram sum

Keep the numeric certificates independent of Mathlib. The bridge in
`GramTable` proves correctness through 512². Like `Gram.GramPrefix` we
use odd trial division with fuel, but require the exact denominator.
-/

namespace Legendre.P2.Selberg
namespace GramTable

/-- All possible least factors of composites through 512² divide this mask. -/
def mask : Nat := Nat.rec 1 (fun i m => m.lcm (i+1)) 512

def trial (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => n) fun _ next k =>
    bif Nat.ble (Nat.mul k k) n then
      bif Nat.beq (Nat.mod n k) 0 then k else next (Nat.add k 2)
    else n

def factor (n : Nat) : Nat :=
  bif Nat.beq (Nat.mod n 2) 0 then 2 else
    let g := n.gcd mask
    bif Nat.beq g 1 then n else trial g 256 3

def denom : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) fun _ next n =>
    bif Nat.beq n 1 then 1
    else
      let p := factor n
      let m := Nat.div n p
      bif Nat.beq (Nat.mod m p) 0 then 0 else Nat.mul (Nat.sub p 1) (next m)

def gramBlock (Q a : Nat) : Nat → Nat :=
  Nat.rec 0 fun n t => Nat.add t (Nat.div Q (denom 19 (Nat.add a (Nat.succ n))))

def gramTree (Q : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (gramBlock Q) fun _ next a n =>
    next a (n/2) + next (a+n/2) (n-n/2)

private theorem append (Q a m n : Nat) :
    gramBlock Q a (m+n) = gramBlock Q a m + gramBlock Q (a+m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change gramBlock Q a (m+n) + Q / denom 19 (a+(m+n+1)) =
      gramBlock Q a m + (gramBlock Q (a+m) n + Q / denom 19 (a+m+(n+1)))
    rw [ih, Nat.add_assoc, Nat.add_assoc a, Nat.add_assoc m]

theorem tree_eq (Q k a n : Nat) : gramTree Q k a n = gramBlock Q a n := by
  induction k generalizing a n with
  | zero => rfl
  | succ k ih =>
    change gramTree Q k a (n/2) + gramTree Q k (a+n/2) (n-n/2) = _
    rw [ih, ih, ← append, Nat.add_sub_of_le (Nat.div_le_self _ _)]

end GramTable

open GramTable

/-- Sum of ⌊Q / φ(d)⌋ for squarefree 1 ≤ d ≤ N (certified for N ≤ 2^18). -/
def gramScaled (Q N : Nat) : Nat := gramTree Q (N.log2 - 7) 0 N

namespace GramTable

/-- Extend a checkpoint with a disjoint block of at most 4096 entries
in the generated table. The kernel only evaluates the new block. -/
theorem advance {Q a v : Nat} (n w : Nat) (prev : gramScaled Q a = v)
    (step : gramTree Q 5 a n = w) : gramScaled Q (a+n) = v+w := by
  unfold gramScaled at *
  rw [tree_eq] at prev step ⊢
  rw [append, Nat.zero_add, prev, step]

end GramTable
end Legendre.P2.Selberg
