-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Interval/Expr.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Interval.Power
import Legendre.P2.Interval.Pi
import Legendre.P2.Interval.Gamma

/-! # Reflected interval evaluation

Blueprint §2, C0–C1 and §5. Constants and variable boxes are exact inputs.
Every arithmetic or transcendental node rounds its output outward. Operations
whose domains cannot be certified return `none`, which rejects any comparison.
-/

namespace Legendre.P2.Interval

inductive Expr where
  | lit (q : ℚ)
  | var (i : ℕ)
  | pi (depth : ℕ)
  | gamma (index : ℕ)
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | div : Expr → Expr → Expr
  | pow : Expr → Expr → Expr
  | ipow (a : Expr) (i : ℤ)
  | log : Expr → Expr
  | exp : Expr → Expr
  | sqrt : Expr → Expr

namespace Expr

noncomputable def denote (v : ℕ → ℝ) : Expr → ℝ
  | .lit q => q
  | .var i => v i
  | .pi _ => Real.pi
  | .gamma _ => Real.eulerMascheroniConstant
  | .add a b => denote v a + denote v b
  | .sub a b => denote v a - denote v b
  | .mul a b => denote v a * denote v b
  | .div a b => denote v a / denote v b
  | .pow a b => denote v a ^ denote v b
  | .ipow a i => denote v a ^ i
  | .log a => Real.log (denote v a)
  | .exp a => Real.exp (denote v a)
  | .sqrt a => Real.sqrt (denote v a)

private def unary (bits : ℕ) (f : Box → Option Box) (a : Option Box) :=
  (a.bind f).map (Box.round bits)

private def binary (bits : ℕ) (f : Box → Box → Option Box) (a b : Option Box) :=
  (a.bind fun I => b.bind (f I)).map (Box.round bits)

/-- `bits` sets the binary output grid and `terms` controls series truncation. -/
def eval (bits terms : ℕ) (env : ℕ → Box) : Expr → Option Box
  | .lit q => some (Box.point q)
  | .var i => some (env i)
  | .pi depth => some (Box.round bits (piBox depth))
  | .gamma index => some (Box.round bits (gammaBox index terms))
  | .add a b => binary bits (fun I J => some (I.add J)) (eval bits terms env a) (eval bits terms env b)
  | .sub a b => binary bits (fun I J => some (I.sub J)) (eval bits terms env a) (eval bits terms env b)
  | .mul a b => binary bits (fun I J => some (I.mul J)) (eval bits terms env a) (eval bits terms env b)
  | .div a b => binary bits Box.div (eval bits terms env a) (eval bits terms env b)
  | .pow a b => binary bits (rpowBox terms) (eval bits terms env a) (eval bits terms env b)
  | .ipow a i => unary bits (fun I => I.zpow i) (eval bits terms env a)
  | .log a => unary bits (logBox terms) (eval bits terms env a)
  | .exp a => unary bits (fun I => some (expBox terms I)) (eval bits terms env a)
  | .sqrt a => unary bits (fun I => some (sqrtBox bits I)) (eval bits terms env a)

private def Sound (x : ℝ) (a : Option Box) := ∀ ⦃I⦄, a = some I → x ∈ I

private theorem someSound {x : ℝ} {I : Box} (h : x ∈ I) : Sound x (some I) := by
  rintro _ ⟨⟩
  exact h

private theorem unarySound {x z : ℝ} {a : Option Box} {f : Box → Option Box} {bits : ℕ}
    (h : Sound x a) (hf : ∀ {I}, x ∈ I → Sound z (f I)) :
    Sound z (unary bits f a) := by
  intro K hk
  obtain ⟨J, hj, rfl⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨I, hi, hj⟩ := Option.bind_eq_some_iff.mp hj
  exact Box.round_sound bits (hf (h hi) hj)

private theorem binarySound {x y z : ℝ} {a b : Option Box} {f : Box → Box → Option Box} {bits : ℕ}
    (ha : Sound x a) (hb : Sound y b) (hf : ∀ {I J}, x ∈ I → y ∈ J → Sound z (f I J)) :
    Sound z (binary bits f a b) := by
  intro K hk
  obtain ⟨R, hr, rfl⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨I, hi, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨J, hj, hr⟩ := Option.bind_eq_some_iff.mp hr
  exact Box.round_sound bits (hf (ha hi) (hb hj) hr)

theorem eval_sound (bits terms : ℕ) {v : ℕ → ℝ} {env : ℕ → Box} (hv : ∀ i, v i ∈ env i)
    (e : Expr) {I : Box} (he : eval bits terms env e = some I) : denote v e ∈ I := by
  suffices h : Sound (denote v e) (eval bits terms env e) from h he
  clear he I
  induction e with
  | lit q => exact someSound (Box.point_sound q)
  | var i => exact someSound (hv i)
  | pi n => exact someSound (Box.round_sound bits (piBox_sound n))
  | gamma n => exact someSound (Box.round_sound bits (gammaBox_sound n terms))
  | add _ _ a b => exact binarySound a b fun hx hy => someSound (Box.add_sound hx hy)
  | sub _ _ a b => exact binarySound a b fun hx hy => someSound (Box.sub_sound hx hy)
  | mul _ _ a b => exact binarySound a b fun hx hy => someSound (Box.mul_sound hx hy)
  | div _ _ a b => exact binarySound a b fun hx hy _ h => Box.div_sound hx hy h
  | pow _ _ a b => exact binarySound a b fun hx hy _ h => rpowBox_sound hx hy h
  | ipow _ i a => exact unarySound a fun hx _ h => Box.zpow_sound hx h
  | log _ a => exact unarySound a fun hx _ h => logBox_sound hx h
  | exp _ a => exact unarySound a fun hx => someSound (expBox_sound terms hx)
  | sqrt _ a => exact unarySound a fun hx => someSound (sqrtBox_sound bits hx)

def checkLT (bits terms : ℕ) (env : ℕ → Box) (a b : Expr) : Bool :=
  match eval bits terms env a, eval bits terms env b with
  | some I, some J => I.lt J
  | _, _ => false

theorem checkLT_sound (bits terms : ℕ) {v : ℕ → ℝ} {env : ℕ → Box} (hv : ∀ i, v i ∈ env i)
    (a b : Expr) (h : checkLT bits terms env a b = true) : denote v a < denote v b := by
  unfold checkLT at h
  split at h
  next ha hb => exact Box.lt_sound (eval_sound bits terms hv a ha) (eval_sound bits terms hv b hb) h
  all_goals contradiction

theorem negative_of_check (bits terms : ℕ) {v : ℕ → ℝ} {env : ℕ → Box} (hv : ∀ i, v i ∈ env i)
    (e : Expr) (h : checkLT bits terms env e (.lit 0) = true) : denote v e < 0 := by
  simpa only [denote, Rat.cast_zero] using checkLT_sound bits terms hv e (.lit 0) h

theorem closedLT (bits terms : ℕ) (a b : Expr)
    (h : checkLT bits terms (fun _ => Box.point 0) a b = true) :
    denote (fun _ => 0) a < denote (fun _ => 0) b :=
  checkLT_sound bits terms (fun _ => by simpa using Box.point_sound 0) a b h

/-- Check both strict bounds of a rational cell with one evaluation of the expression. -/
def checkCell (bits terms : ℕ) (env : ℕ → Box) (e : Expr) (l u : ℚ) : Bool :=
  match eval bits terms env e with
  | some I => decide (l < I.lo ∧ I.hi < u)
  | none => false

theorem checkCell_sound (bits terms : ℕ) {v : ℕ → ℝ} {env : ℕ → Box} (hv : ∀ i, v i ∈ env i)
    (e : Expr) (l u : ℚ) (h : checkCell bits terms env e l u = true) :
    (l : ℝ) < denote v e ∧ denote v e < (u : ℝ) := by
  cases he : eval bits terms env e with
  | none => simp [checkCell, he] at h
  | some I =>
    have hends : l < I.lo ∧ I.hi < u := by simpa [checkCell, he] using h
    have hx := eval_sound bits terms hv e he
    exact ⟨(Rat.cast_lt.mpr hends.1).trans_le hx.1, hx.2.trans_lt (Rat.cast_lt.mpr hends.2)⟩

end Expr
end Legendre.P2.Interval
