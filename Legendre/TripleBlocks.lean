import Legendre.TripleSieve

/-! # Dyadic cofactor charges below the asymptotic threshold

All integer scales in this file are in thousandths. Each entry describes
an entire interval of widths, not a test of any individual candidate.
-/
namespace Legendre.Triple.Block
open Finset Rough Repeated WeightedShell WeightedLabels

def base (k : ℕ) : ℕ :=
  if k = 4 then 191 else if k = 5 then 152 else if k = 6 then 131 else if k = 7 then 113 else
  656/(k-1)

def gain (k : ℕ) : ℕ :=
  if k = 4 then 730 else if k = 5 then 825 else if k = 6 then 885 else
  if k ≤ 9 then 930 else if k ≤ 15 then 950 else 962

def reserve (k : ℕ) : ℕ := if k ≤ 9 then 21 else 13

def sane (k b : ℕ) : Prop :=
  (k = 4 ∧ 16 ≤ b) ∨ (k = 5 ∧ 20 ≤ b) ∨ (k = 6 ∧ 26 ≤ b) ∨ (k = 7 ∧ 40 ≤ b) ∨
  (8 ≤ k ∧ k ≤ 40 ∧ 8*(k-1) ≤ b)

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
  if 5*v ≤ 28*l then 7000*l/j + 1 else
    1000*(3125*v^5 + 4302592*l^5)/(j*(3125*v^4)) + 1

def quote (k b v : ℕ) : ℕ :=
  if 7 ≤ k then min (direct k v (b-v)) (smooth (k-1) v (b-v))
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
  sane k b ∧ b ≤ e ∧ e < 8*k ∧ 2*(e+1) < 4*b ∧
  62500 ≤ b*base k*reserve k ∧
  total k b + 5*reserve k*(4*b - 2*(e+1)) ≤ 5*gain k*(4*b - 2*(e+1))

instance (k b e : ℕ) : Decidable (valid k b e) := by unfold valid; infer_instance

private def covers (b : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (320 ≤ b)
  | (k,e)::xs => decide (valid k b e) && covers (e+1) xs

private theorem covers_sound {b t : ℕ} (ht : b ≤ t) (hu : t < 320)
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
  [(4,16),(4,17),(4,18),(4,19),(5,21),(5,24),(5,27),(6,32),
   (6,38),(6,44),(7,51),(7,55),(8,59),(8,63),(9,66),(9,70),
   (9,71),(10,76),(10,79),(11,84),(11,87),(12,91),(12,95),(13,99),
   (13,103),(14,107),(14,111),(15,115),(15,119),(16,125),(16,127),(17,133),
   (17,135),(18,141),(18,143),(19,149),(19,151),(20,157),(20,159),(21,166),
   (21,167),(22,174),(22,175),(23,182),(23,183),(24,190),(24,191),(25,198),
   (25,199),(26,207),(27,215),(28,223),(29,231),(30,239),(31,247),(32,255),
   (33,263),(34,271),(35,279),(36,287),(37,295),(38,303),(39,311),(40,319)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem calibrated {t : ℕ} (ht : 16 ≤ t) (hu : t < 320) :
    ∃ k b e, valid k b e ∧ b ≤ t ∧ t ≤ e :=
  covers_sound ht hu (by decide +kernel : covers 16 schedule = true)

end Legendre.Triple.Block
