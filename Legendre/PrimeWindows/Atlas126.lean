import Legendre.PrimeWindows.FaceCells
import Legendre.MaxShift.Transfer

/-! Audited finite exponent costs for the enlarged square-window profile. -/
namespace Legendre.Atlas.R126
open Finset LinearSieve Rough WeightedLabels PrimeTransfer.Graded
variable {k n a x e l : ℕ}

def budget (e : ℕ) := (12600-e)*320/1801
def low (e : ℕ) : ℚ := 1-fine_fee true (budget e)
def high (e : ℕ) : ℚ := 1+fine_fee false (budget e)

def single (l e w c i : ℕ) : ℚ :=
  let u := edge l e w i
  let v := edge l e w (i+1)
  (11000+(c:ℚ)-u)/10000 * high v * up u v

def double (i : ℕ) : ℚ :=
  let e := 3602+(i+2)*25
  (8860-(e:ℚ))/10000 * low e

def third (i : ℕ) : ℚ :=
  let l := 5403+i*50
  (9500-(l:ℚ))/10000 * high (l+150)

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem single_receipt :
    (∑ i ∈ range 360, single 1801 9000 20 0 i) ≤ 109404/100000 ∧
    (∑ i ∈ range 200, single 9000 9997 5 11000 i) ≤ 27411/100000 := by decide +kernel

theorem pair_receipt :
    (∀ i : Fin 209, 0 ≤ low (3602+(i.val+2)*25)) ∧
    (∑ i ∈ range 209, double i * two 1826 25 i (25-1/1000000)) ≥ 26442/100000 := by
  decide +kernel

theorem triple_receipt :
    78/100 * (∑ i ∈ range 82, third i * threeMass 1801 50 i (50+1/1000000)) ≤
      8720/100000 := by decide +kernel

theorem root_receipt : 12999/10000*low 0 ≥ 129987/100000 := by decide +kernel

end Legendre.Atlas.R126
