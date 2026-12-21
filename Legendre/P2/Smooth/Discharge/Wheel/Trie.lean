import Mathlib.Data.List.Basic
import Lean.Elab.Term

/-! Packed tables for kernel checks.

`decide +kernel` reads a `List` or `Array` entry in time linear in the index,
and an `Array` lookup also computes the size. A table packed into one numeral
with a fixed number of bits per entry is read with one shift and one modulus,
both evaluated by the kernel's GMP arithmetic. The `packed%` elaborator builds
the numeral by evaluating a list at elaboration time. Nothing about that
evaluation is trusted: `Packed.scan` checks the numeral against the list in
the kernel. -/

namespace Legendre.P2.Smooth.Wheel

/-- Entry `k` occupies bits `width*k` to `width*k+width-1` of `bits`. -/
structure Packed where
  width : ℕ
  bits : ℕ

def Packed.get (t : Packed) (k : ℕ) : ℕ := (t.bits >>> (t.width*k)) % 2^t.width

/-- Checks `t.get i = L.getD i 0` for the `n` indices from `k`, where `L` is
the list from index `k` on. -/
def Packed.scan (t : Packed) : ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | k, L, n+1 => decide (t.get k = L.headD 0) && t.scan (k+1) L.tail n

theorem headD_drop {α : Type} (L : List α) (k : ℕ) (d : α) :
    (L.drop k).headD d = L.getD k d := by
  induction L generalizing k with
  | nil => simp
  | cons a L => cases k <;> simp

theorem tail_drop' {α : Type} (L : List α) (k : ℕ) : (L.drop k).tail = L.drop (k+1) := by
  induction L generalizing k with
  | nil => simp
  | cons a L => cases k <;> simp

theorem Packed.scan_sound {t : Packed} (L : List ℕ) :
    ∀ n k, t.scan k (L.drop k) n = true → ∀ i, k ≤ i → i < k+n → t.get i = L.getD i 0 := by
  intro n
  induction n with
  | zero => intro k _ i h1 h2; omega
  | succ n ih =>
    intro k h i h1 h2
    simp only [Packed.scan, Bool.and_eq_true, decide_eq_true_eq, tail_drop'] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rw [h.1, headD_drop]
    · exact ih (k+1) h.2 i h1 (by omega)

theorem Packed.get_of_scan {t : Packed} {L : List ℕ} {n : ℕ}
    (h : t.scan 0 L n = true) {i : ℕ} (hi : i < n) : t.get i = L.getD i 0 :=
  Packed.scan_sound L n 0 (by simpa only [List.drop_zero] using h) i (Nat.zero_le _) (by omega)

open Lean Elab Term Meta in
/-- `packed% L` elaborates to the literal `Packed` table holding the list
`L : List ℕ`, with the least width that fits every entry (zero beyond the
end of `L`). -/
elab "packed% " L:term : term => do
  let ty := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  let e ← elabTermEnsuringType L ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let l ← unsafe evalExpr (List ℕ) ty e
  let w := l.foldl (fun m a => max m (a.log2+1)) 1
  let bits := l.foldr (fun a acc => acc * 2^w + a) 0
  return mkApp2 (mkConst ``Packed.mk) (mkRawNatLit w) (mkRawNatLit bits)

end Legendre.P2.Smooth.Wheel
