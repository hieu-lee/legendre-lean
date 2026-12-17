import Legendre.TripleSieve

/-! # Dyadic cofactor charges below the asymptotic threshold

All integer scales in this file are in thousandths. Each entry describes
an entire interval of widths, not a test of any individual candidate.
-/
namespace Legendre.Triple.Block
open Finset Rough Repeated WeightedShell WeightedLabels

def base (k : ℕ) : ℕ :=
  if k = 4 then 191 else if k = 5 then 152 else if k = 6 then 131 else if k = 7 then 113 else
  if k = 10 then 80 else 608/(k-1)

def gain (k : ℕ) : ℕ :=
  if k = 4 then 730 else if k = 5 then 825 else if k = 6 then 885 else
  if k = 7 ∨ k = 10 then 930 else 960

def sane (k b : ℕ) : Prop :=
  (k = 4 ∧ 16 ≤ b) ∨ (k = 5 ∧ 20 ≤ b) ∨ (k = 6 ∧ 26 ≤ b) ∨ (k = 7 ∧ 40 ≤ b) ∨
  (k = 10 ∧ 70 ≤ b) ∨ (11 ≤ k ∧ k ≤ 25 ∧ 9*(k-1) ≤ b)

instance (k b : ℕ) : Decidable (sane k b) := by unfold sane; infer_instance

/-- Prefix exponent, number of primes, Euler product upper bound. -/
def wheel (k v : ℕ) : ℕ × ℕ × ℕ :=
  if v ≤ 3 then (1,1,500) else if v ≤ 6 then (2,2,334) else
  if v ≤ 10 then (3,4,229) else if v ≤ 15 ∨ k ≤ 4 then (4,6,192) else
  if v ≤ 23 ∨ k ≤ 5 then (5,11,153) else
  if v ≤ 36 ∨ k ≤ 6 then (6,18,132) else (7,31,114)

def direct (k v j : ℕ) : ℕ :=
  let w := wheel k v
  1000*v*(w.2.2*2^v + 1000*2^(w.2.1-1))/(base k * 2^v * j) + 1

def smooth (l v j : ℕ) : ℕ :=
  if v ≤ 6*l then 7500*l/j + 1 else 1000*(v^5 + 1944*l^5)/(j*v^4) + 1

def quote (k b v : ℕ) : ℕ :=
  if 10 ≤ k then min (direct k v (b-v)) (smooth (k-1) v (b-v))
  else direct k v (b-v)

/-- Running maximum of the per-logarithm charge and its running sum. -/
def tally (k b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | v+1 =>
    let (m,s) := tally k b v
    let d := max m (quote k b (v+1))
    (d,s+d)

def total (k b : ℕ) : ℕ :=
  let p := tally k b (b-k)
  5*p.2 + 7*p.1

def valid (k b e : ℕ) : Prop :=
  sane k b ∧ b ≤ e ∧ e < 10*k ∧ 2*(e+1) ≤ 4*b ∧
  total k b < 5*gain k*(4*b - 2*(e+1))

instance (k b e : ℕ) : Decidable (valid k b e) := by unfold valid; infer_instance

private def covers (b : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (240 ≤ b)
  | (k,e)::xs => decide (valid k b e) && covers (e+1) xs

private theorem covers_sound {b t : ℕ} (ht : b ≤ t) (hu : t < 240)
    {xs : List (ℕ × ℕ)} (hc : covers b xs = true) :
    ∃ k b e, valid k b e ∧ b ≤ t ∧ t ≤ e := by
  induction xs generalizing b with
  | nil => simp [covers] at hc; omega
  | cons p xs ih =>
    obtain ⟨k,e⟩ := p
    rw [covers,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases h : t ≤ e
    · exact ⟨k,b,e,hc.1,ht,h⟩
    exact ih (by omega : e+1 ≤ t) hc.2

private def schedule : List (ℕ × ℕ) :=
  [(4,16),(4,17),(4,18),(4,19),(5,22),(5,26),(6,32),(6,39),
   (7,46),(7,54),(7,62),(7,68),(7,69),(10,73),(10,77),(10,82),
   (10,87),(10,92),(11,96),(11,101),(12,105),(12,110),(13,114),(13,119),
   (13,124),(14,129),(14,134),(15,139),(15,145),(16,151),(17,157),(17,163),
   (18,169),(18,175),(19,181),(20,187),(20,194),(21,201),(22,208),(22,215),
   (23,222),(24,229),(24,237),(25,239)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem calibrated {t : ℕ} (ht : 16 ≤ t) (hu : t < 240) :
    ∃ k b e, valid k b e ∧ b ≤ t ∧ t ≤ e :=
  covers_sound ht hu (by decide +kernel : covers 16 schedule = true)

end Legendre.Triple.Block
