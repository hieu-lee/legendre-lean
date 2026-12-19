import Legendre.P2.Ledger.SlabData
import Legendre.P2.Ledger.SquarePrice
import Legendre.P2.Ledger.Assembly
import Legendre.P2.Ledger.Mertens
import Legendre.P2.Ledger.Outer
import Legendre.P2.Ledger.Wheel510510
import Legendre.P2.Greaves.Bad
import Legendre.P2.Interval.Expr
import Legendre.P2.Primes.IntervalMertens

/-! # A fixed-parameter slab of the Greaves ledger

The length H and translation count S fit even the smallest window. The
degree condition and the large-square count use the largest endpoint.
We credit selected marks in [z,Z) and bound the outer sum by a list of
cells priced per translate and use one bad-square split across the slab.
The rational balance is therefore a lower bound per translate.
-/

open Finset
namespace Legendre.P2.Ledger
open Legendre.ExplicitMertens Legendre.P2.Capacity Legendre.P2.Interval Legendre.P2.Greaves
open Legendre.P2.Primes (IntegratedPsiBound)
noncomputable section

/-! ## Prime reciprocal sums
The intervals (a,b] agree with the analytic estimate at the composite endpoint 65536. -/

theorem between_iff {a b p : ℕ} : p ∈ primesBetween a b ↔ p.Prime ∧ a < p ∧ p ≤ b := by
  simp only [primesBetween, Legendre.Rough.through, mem_filter, mem_Ioc]
  exact ⟨fun h => ⟨h.1.2, h.2, h.1.1.2⟩, fun h => ⟨⟨⟨h.1.pos, h.2.2⟩, h.1⟩, h.2.1⟩⟩

def blockList (a b : ℕ) := primeList (a+1) (min (b+1) 65536)

theorem block_eq {a b : ℕ} (hb : b ≤ 65536) :
    primesBetween a b = (blockList a b).toFinset := by
  ext p
  rw [between_iff, List.mem_toFinset, blockList, mem_primeList (min_le_right _ _)]
  have : ¬ (65536 : ℕ).Prime := by norm_num
  constructor
  · rintro ⟨hp, ha, hb'⟩
    have : p ≠ 65536 := fun e => by subst p; contradiction
    exact ⟨ha, by omega, hp⟩
  · rintro ⟨ha, hb', hp⟩
    exact ⟨hp, ha, by omega⟩

abbrev massScale : ℕ := sieveScale

def blockMass (a b j : ℕ) : ℚ :=
  (((blockList a b).map fun p => massScale / p ^ j + 1).sum : ℕ) / (massScale : ℚ)

theorem blockMass_upper {a b : ℕ} (hb : b ≤ 65536) (j : ℕ) :
    ∑ p ∈ primesBetween a b, 1 / (p : ℝ) ^ j ≤ blockMass a b j := by
  let f := fun p : ℕ => massScale / p ^ j + 1
  have hQ : (0 : ℝ) < massScale := by norm_num [massScale, sieveScale]
  have he : blockMass a b j = (∑ p ∈ primesBetween a b, f p : ℕ) / (massScale : ℚ) := by
    rw [block_eq hb, blockList, List.sum_toFinset f (nodup_primeList _ _)]
    rfl
  rw [he, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_sum, sum_div]
  refine sum_le_sum fun p hp => ?_
  have hp' := pow_pos (between_iff.mp hp).1.pos j
  have h : massScale ≤ f p * p ^ j := by
    dsimp [f]
    rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add hp').le
  rw [div_le_div_iff₀ (by exact_mod_cast hp') hQ, one_mul]
  exact_mod_cast h

def strict (x y : Expr) := Expr.checkLT 32 7 (fun _ => Box.point 0) x y

theorem log_lower {a : ℕ} {x : ℚ} (h : strict (.lit x) (.log (.lit a)) = true) :
    (x : ℝ) < Real.log a := by
  simpa only [Expr.denote, Rat.cast_natCast] using
    Expr.closedLT 32 7 (.lit x) (.log (.lit a)) h

def analyticMass (a b : ℕ) : Expr :=
  let y := Expr.lit a
  let e := Expr.div (.add (.mul (.lit 3) (.log y)) (.lit 6))
    (.mul (.mul (.lit 8) (.pi 7)) (.sqrt y))
  .sub (.sub (.log (.log (.lit b))) (.log (.log y)))
    (.log (.sub (.sub (.lit 1) e) (.div (.lit 1) y)))

def massCheck (a b : ℕ) (r : ℚ) : Bool :=
  if b ≤ 65536 then decide (blockMass a b 1 ≤ r)
  else decide (65536 ≤ a) && strict (analyticMass a b) (.lit r)

theorem mass_upper (hS : SchoenfeldPsi) {a b : ℕ} (hab : a ≤ b) {r : ℚ}
    (h : massCheck a b r = true) :
    ∑ p ∈ primesBetween a b, 1 / (p : ℝ) ≤ r := by
  unfold massCheck at h
  split at h
  · have hr := of_decide_eq_true h
    exact (by simpa only [pow_one] using blockMass_upper (a := a) ‹b ≤ 65536› 1 :
      ∑ p ∈ primesBetween a b, 1 / (p : ℝ) ≤ blockMass a b 1).trans (by exact_mod_cast hr)
  · obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.mp h
    refine (recip_upper hS (of_decide_eq_true ha) hab).trans ?_
    simpa only [analyticMass, Expr.denote, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, err]
      using (Expr.closedLT 32 7 (analyticMass a b) (.lit r) hr).le

private def endpointError (a : ℕ) : Expr :=
  let x : Expr := .lit a
  let l : Expr := .log x
  .div (.add (.div (.mul l l) (.mul (.lit 8) (.pi 7))) (.lit (31/100)))
    (.mul (.sqrt x) l)

private def intervalMass (a b : ℕ) : Expr :=
  .add (.sub (.log (.log (.lit b))) (.log (.log (.lit a))))
    (.add (endpointError a) (endpointError b))

private def intervalMassCheck (a b : ℕ) (r : ℚ) : Bool :=
  if 2^25 ≤ a then strict (intervalMass a b) (.lit r)
  else massCheck a b r

private theorem endpointConstant : (0.31 : ℝ) = 31 / 100 := by norm_num

private theorem interval_mass_upper (hS : SchoenfeldPsi) (hR : IntegratedPsiBound) {a b : ℕ} (hab : a ≤ b) {r : ℚ}
    (h : intervalMassCheck a b r = true) :
    ∑ p ∈ primesBetween a b, 1 / (p : ℝ) ≤ r := by
  unfold intervalMassCheck at h
  split at h
  · refine (Legendre.P2.Primes.IntervalMertens.recip_upper hS hR ‹2^25 ≤ a› hab).trans ?_
    simpa only [intervalMass, endpointError, Expr.denote, Rat.cast_natCast, Rat.cast_ofNat,
      Rat.cast_div, pow_two, Legendre.P2.Primes.IntervalMertens.B, endpointConstant]
      using (Expr.closedLT 32 7 (intervalMass a b) (.lit r) h).le
  · exact mass_upper hS hab h

private def analyticLower (a b : ℕ) : Expr :=
  let x : Expr := .lit a
  let s := Expr.sqrt x
  let l := Expr.log x
  let main := Expr.sub (.log (.log (.lit b))) (.log l)
  if 2^25 ≤ a then
    .sub (.sub main (.add (endpointError a) (endpointError b))) (.div (.lit 3) (.mul s l))
  else
    let e := Expr.div (.add (.mul (.lit 3) l) (.lit 6)) (.mul (.mul (.lit 8) (.pi 7)) s)
    .sub (.sub main (.add e (.div (.lit 48) (.mul (.lit 11) s)))) (.div (.lit 1) x)

private theorem analytic_lower (hS : SchoenfeldPsi) (hR : IntegratedPsiBound)
    {a b : ℕ} (ha : 65536 ≤ a) (hab : a ≤ b) {r : ℚ}
    (h : strict (.lit r) (analyticLower a b) = true) :
    (r : ℝ) ≤ ∑ p ∈ primesBetween a b, 1 / (p : ℝ) := by
  have hh := (Expr.closedLT 32 7 (.lit r) (analyticLower a b) h).le
  unfold analyticLower at hh
  split at hh
  · refine le_trans ?_ (Legendre.P2.Primes.IntervalMertens.recip_lower hS hR ‹2^25 ≤ a› hab)
    simpa only [endpointError, Expr.denote, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_div,
      pow_two, Legendre.P2.Primes.IntervalMertens.B, endpointConstant] using hh
  · refine le_trans ?_ (recip_lower hS ha hab)
    simpa only [Expr.denote, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, err₂, err] using hh

private theorem linear_weight {P : Params} (h : P.Admissible)
    {d u t : ℚ} (hd : Real.log P.D = d) (hu : P.U = u) (hu' : 5 ≤ 9 * (P.U - 1/3))
    (ht : 1/5 ≤ t) (htu : t ≤ u) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hl : strict (.lit (t * d)) (.log (.lit p)) = true) : (t : ℝ) - P.V ≤ P.w q := by
  have hlog := log_lower hl
  rw [Rat.cast_mul, ← hd] at hlog
  have htq : (t : ℝ) ≤ P.t q := (le_div_iff₀ (Real.log_pos h.one_lt_D)).mpr
    (hlog.le.trans (Real.log_le_log (by positivity) (by exact_mod_cast hpq)))
  have h5 : (1:ℝ)/5 ≤ t := by
    have h5' : ((1/5:ℚ) : ℝ) ≤ t := by exact_mod_cast ht
    simpa using h5'
  refine le_min (sub_le_sub htq le_rfl) (le_min ?_ ?_)
  · have hq5 := h5.trans htq
    nlinarith [h.V_pos, mul_le_mul_of_nonneg_right hu' (sq_nonneg (P.t q))]
  · unfold Params.W; rw [hu]; exact sub_le_sub (by exact_mod_cast htu) le_rfl

/-! ## Marked counts

A certificate may use any subset of the primes in [z,Z). Each entry gives
a lower log-coordinate and a capacity level for the quotient by p. -/

def Mark.check (m : Mark) (z Z H : ℕ) (d u w : ℚ) : Bool :=
  decide (m.p.Prime ∧ z ≤ m.p ∧ m.p < Z ∧ m.k < 85 ∧ 2^m.k * m.p ≤ 32*H ∧
    1/5 ≤ m.t ∧ u - w ≤ m.t ∧ m.t ≤ u) &&
    strict (.lit (m.t * d)) (.log (.lit m.p))

def marksCheck (ms : List Mark) (z Z H : ℕ) (d u w : ℚ) : Bool :=
  decide (ms.map Mark.p).Nodup && ms.all (fun m => m.check z Z H d u w)

theorem marks_lower {P : Params} (h : P.Admissible)
    {z Z : ℕ} (hz : P.z = z) (hZ : P.Z = Z)
    {v : Array SieveEntry} (hv : SieveValid Z v)
    {d u w : ℚ} (hd : Real.log P.D = d) (hu : P.U = u) (hw : P.W = w)
    (hu' : 5 ≤ 9 * (P.U - 1/3)) {H S : ℕ} (hH : 0 < H) (hS : H ≤ 4*S)
    (A : ℕ) {ms : List Mark} (hm : marksCheck ms z Z H d u w = true) :
    S * (credit ms H u w v : ℝ) ≤ ∑ p ∈ primesIn P.z P.Z, P.w p * ∑ s ∈ range S,
      ((Legendre.Rough.sift (primesBelow P.Z) ((A+s)/p) ((A+H+s)/p)).card : ℝ) := by
  let f := fun p => P.w p * ∑ s ∈ range S,
    ((Legendre.Rough.sift (primesBelow P.Z) ((A+s)/p) ((A+H+s)/p)).card : ℝ)
  have nn : ∀ p ∈ primesIn P.z P.Z, 0 ≤ f p := fun p hp =>
    mul_nonneg (P.w_nonneg h (mem_primesIn.mp hp).2.1) (by positivity)
  simp only [marksCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Mark.check] at hm
  have sub : (ms.map Mark.p).toFinset ⊆ primesIn P.z P.Z := by
    intro p hp
    obtain ⟨m, hm', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨⟨hp, hl, hr, -⟩, -⟩ := hm.2 m hm'
    rw [hz, hZ]
    exact mem_primesIn.mpr ⟨hp, by exact_mod_cast hl, by exact_mod_cast hr⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => nn p hp))
  rw [List.sum_toFinset f hm.1, List.map_map]
  clear sub
  replace hm := hm.2
  induction ms with
  | nil => simp [credit]
  | cons m ms ih =>
    simp only [credit, List.map_cons, List.sum_cons, Rat.cast_add, mul_add]
    refine add_le_add ?_ (ih fun x hx => hm x (List.mem_cons_of_mem _ hx))
    obtain ⟨⟨hp, _, _, hk, hcap, ht, hl, htu⟩, hlog⟩ := hm m List.mem_cons_self
    have he := marked_lower hv hZ.le hp.pos (Nat.lt_add_of_pos_right hH : A < A+H)
      (S := S) (by simpa using hS) hk (by simpa using hcap)
    rw [Nat.add_sub_cancel_left] at he
    have hweight := linear_weight h hd hu hu' ht htu hp.pos le_rfl hlog
    have hv' : (u : ℝ) - w = P.V := by rw [← hu, ← hw, Params.W]; ring
    have hnn : 0 ≤ (m.t : ℝ) - P.V := sub_nonneg.mpr (hv' ▸
      (show (u : ℝ) - w ≤ m.t by exact_mod_cast hl))
    push_cast
    rw [hv']
    refine le_trans ?_ (mul_le_mul hweight he (by unfold priced; positivity)
      (hnn.trans hweight))
    unfold priced
    exact le_of_eq (by ring)

/-! ## Outer cells

Prices are per translate, before division by the outer prime. -/

def Cell.fits (c : Cell) (z H : ℕ) : Bool :=
  match c.method with
  | .capacity k => decide (k < 85 ∧ 2 ^ k * c.stop ≤ 32 * H)
  | .square r => decide (r.data.1 + 1 ≤ z)
  | .wheel510510 => decide (18 ≤ z)
  | _ => true

private def Cell.geometry (c : Cell) (d u : ℚ) (a z H : ℕ) : Bool :=
  decide (a ≤ c.stop ∧ 1/5 ≤ c.t ∧ c.t ≤ u) &&
    strict (.lit (c.t * d)) (.log (.lit (a+1 : ℕ))) &&
    c.fits z H

def Cell.check (c : Cell) (d u : ℚ) (a z H : ℕ) : Bool :=
  c.geometry d u a z H && massCheck a c.stop c.mass

def charges (P : Params) (A H S q : ℕ) :=
  ∑ s ∈ range S, ∑ r ∈ Ioc ((A+s)/q) ((A+H+s)/q), P.charge r q

private theorem byWheel {P : Params} (h : P.Admissible) {q b : ℕ} (hq : q.Prime)
    (hzq : P.z ≤ q) (hqy : (q : ℝ) < P.y) (hqb : q ≤ b)
    {M : ℕ} (hM : 0 < M) (hMz : ∀ r ∈ M.primeFactors, (r : ℝ) < P.z)
    {lo hi : ℤ} {k : ℕ} (hd : devTree M M.totient lo hi k 0 M 0 = some M.totient)
    {x y : ℕ} (hx : M.totient = x) (hy : (x : ℤ) + (hi - lo) = y)
    (A H S : ℕ) :
    charges P A H S q ≤ P.C q * S * (((x : ℝ) * H + y * b) / M) * (1 / q) := by
  have e := outer_wheel P h hq hzq hqy hM hMz hd (Nat.le_add_right A H) (S := S)
  rw [Nat.add_sub_cancel_left, hx] at e
  have hy' : (x : ℝ) + ((hi - lo : ℤ) : ℝ) = y := by exact_mod_cast hy
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine e.trans ?_
  calc
    _ = P.C q * S * (((x : ℝ) * H + y * q) / M) * (1 / q) := by
      rw [← hy']; field_simp; ring
    _ ≤ _ := by
      have := P.C_nonneg q
      gcongr

private theorem factors6 : ∀ r ∈ Nat.primeFactors 6, r < 14 := by decide +kernel
private theorem factors30 : ∀ r ∈ Nat.primeFactors 30, r < 14 := by decide +kernel
private theorem factors210 : ∀ r ∈ Nat.primeFactors 210, r < 14 := by decide +kernel
private theorem factors2310 : ∀ r ∈ Nat.primeFactors 2310, r < 14 := by decide +kernel
private theorem factors30030 : ∀ r ∈ Nat.primeFactors 30030, r < 14 := by decide +kernel
private theorem period6 : devTree 6 (Nat.totient 6) (-4) 2 3 0 6 0 =
    some (Nat.totient 6) := by decide +kernel
private theorem period30 : devTree 30 (Nat.totient 30) (-28) 20 8 0 30 0 =
    some (Nat.totient 30) := by decide +kernel
private theorem period210 : devTree 210 (Nat.totient 210) (-318) 270 8 0 210 0 =
    some (Nat.totient 210) := by decide +kernel
private theorem period2310 : devTree 2310 (Nat.totient 2310) (-5820) 5340 8 0 2310 0 =
    some (Nat.totient 2310) := by decide +kernel
private theorem phi2310 : Nat.totient 2310 = 480 := by
  calc
    _ = (11 - 1) * Nat.totient 210 := Nat.totient_mul_of_prime_of_not_dvd
      (p := 11) (n := 210) (by decide) (by decide)
    _ = _ := by decide +kernel
private theorem phi30030 : Nat.totient 30030 = 5760 := by decide +kernel
private theorem factors510510 : ∀ r ∈ Nat.primeFactors 510510, r < 18 := by decide +kernel

theorem Cell.price_upper (c : Cell) {P : Params} (h : P.Admissible)
    {z : ℕ} (hz : P.z = z) (hz' : 14 ≤ z) {v : Array SieveEntry} (hv : SieveValid z v)
    {q : ℕ} (hq : q.Prime) (hzq : P.z ≤ q) (hqy : (q : ℝ) < P.y) (hqb : q ≤ c.stop)
    {H S : ℕ} (hH : 0 < H) (hS : H ≤ 4*S) (hf : c.fits z H = true) (A : ℕ) :
    charges P A H S q ≤ P.C q * S * (c.price H v : ℝ) * (1 / q) := by
  have h14 : ∀ r : ℕ, r < 14 → (r : ℝ) < P.z := fun r hr => by
    rw [hz]; exact_mod_cast hr.trans_le hz'
  cases hm : c.method with
  | wheel6 =>
    simp only [price, hm, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    exact_mod_cast byWheel h hq hzq hqy hqb (by decide : 0 < 6)
      (fun r hr => h14 r (factors6 r hr)) period6
      (by decide : Nat.totient 6 = 2) (y := 8) (by decide) A H S
  | wheel30 =>
    simp only [price, hm, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    exact_mod_cast byWheel h hq hzq hqy hqb (by decide : 0 < 30)
      (fun r hr => h14 r (factors30 r hr)) period30
      (by decide : Nat.totient 30 = 8) (y := 56) (by decide) A H S
  | wheel210 =>
    simp only [price, hm, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    exact_mod_cast byWheel h hq hzq hqy hqb (by decide : 0 < 210)
      (fun r hr => h14 r (factors210 r hr)) period210
      (by decide : Nat.totient 210 = 48) (y := 636) (by decide) A H S
  | wheel2310 =>
    simp only [price, hm, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    exact_mod_cast byWheel h hq hzq hqy hqb (by decide : 0 < 2310)
      (fun r hr => h14 r (factors2310 r hr)) period2310
      phi2310 (y := 11640) (by decide) A H S
  | wheel30030 =>
    simp only [price, hm, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    exact_mod_cast byWheel h hq hzq hqy hqb (by decide : 0 < 30030)
      (fun r hr => h14 r (factors30030 r hr)) wheel_30030 phi30030 (y := 213060) (by decide) A H S
  | wheel510510 =>
    simp only [fits, hm, decide_eq_true_eq] at hf
    have h18 : ∀ r : ℕ, r < 18 → (r : ℝ) < P.z := fun r hr => by
      rw [hz]; exact_mod_cast hr.trans_le hf
    simp only [price, hm, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    exact_mod_cast byWheel h hq hzq hqy hqb (by decide : 0 < 510510)
      (fun r hr => h18 r (factors510510 r hr)) wheel_510510 phi510510 (y := 5553120) (by decide) A H S
  | square r =>
    simp only [fits, hm, decide_eq_true_eq] at hf
    have hr : (r.certificate.N : ℝ) + 1 ≤ P.z := by
      rw [hz, SquareRadius.certificate_N]
      exact_mod_cast hf
    rw [price, hm]
    simpa only [charges, SquareRadius.certificate_cost, price] using
      r.certificate.bound h hr hq hzq hqy hqb hH hS A
  | capacity k =>
    simp only [fits, hm, decide_eq_true_eq] at hf
    have hempty : primesIn P.z P.z = ∅ := by
      ext p; simp only [mem_primesIn, notMem_empty, iff_false]
      exact fun hp => hp.2.2.not_ge hp.2.1
    have htop : z ≤ q := by rw [hz] at hzq; exact_mod_cast hzq
    have e := outer_trunc_upper P h hq hzq hqy le_rfl (le_max_left _ _) hv hv hz.ge htop
      (fun _ => 0) (Nat.lt_add_of_pos_right hH : A < A + H) (S := S) (by simpa using hS)
      hf.1 (by rw [Nat.add_sub_cancel_left]; exact (Nat.mul_le_mul_left _ hqb).trans hf.2)
      (by rw [hempty]; simp)
    rw [hempty, sum_empty, add_zero, Nat.add_sub_cancel_left] at e
    simp only [price, hm, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
    exact e.trans_eq (by unfold priced; norm_num [sieveScale]; ring)

def rowsCheck (d u : ℚ) (z H last a : ℕ) (cs : List Cell) : Bool :=
  match cs with
  | [] => decide (last ≤ a)
  | c :: cs => c.check d u a z H && rowsCheck d u z H last c.stop cs

private noncomputable def reciprocal (a b : ℕ) : ℝ :=
  ∑ q ∈ primesBetween a b, 1 / (q : ℝ)

private theorem reciprocal_add {a b last : ℕ} (hab : a ≤ b) (hb : b ≤ last) :
    reciprocal a b + reciprocal b last = reciprocal a last := by
  have hl : (primesBetween a last).filter (· ≤ b) = primesBetween a b := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp, hpb⟩ := mem_filter.mp hp
      obtain ⟨hp, hap, _⟩ := between_iff.mp hp
      exact between_iff.mpr ⟨hp, hap, hpb⟩
    · intro hp
      obtain ⟨hp, hap, hpb⟩ := between_iff.mp hp
      exact mem_filter.mpr ⟨between_iff.mpr ⟨hp, hap, hpb.trans hb⟩, hpb⟩
  have hr : (primesBetween a last).filter (¬ · ≤ b) = primesBetween b last := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp, hpb⟩ := mem_filter.mp hp
      obtain ⟨hp, _, hpl⟩ := between_iff.mp hp
      exact between_iff.mpr ⟨hp, lt_of_not_ge hpb, hpl⟩
    · intro hp
      obtain ⟨hp, hbp, hpl⟩ := between_iff.mp hp
      exact mem_filter.mpr ⟨between_iff.mpr ⟨hp, hab.trans_lt hbp, hpl⟩, not_le.mpr hbp⟩
  unfold reciprocal
  rw [← hl, ← hr, sum_filter_add_sum_filter_not]

private theorem Cell.price_nonneg (c : Cell) (H : ℕ) (v : Array SieveEntry) :
    0 ≤ (c.price H v : ℝ) := by
  cases hm : c.method with
  | capacity k => simp only [price, hm]; positivity
  | wheel6 => simp only [price, hm]; positivity
  | wheel30 => simp only [price, hm]; positivity
  | wheel210 => simp only [price, hm]; positivity
  | wheel2310 => simp only [price, hm]; positivity
  | wheel30030 => simp only [price, hm]; positivity
  | wheel510510 => simp only [price, hm]; positivity
  | square r =>
    cases r <;> simp [price, hm, SquareRadius.data] <;> positivity

private theorem Cell.height_nonneg (c : Cell) {u : ℚ} (ht : c.t ≤ u) (H : ℕ)
    (v : Array SieveEntry) : 0 ≤ (c.height u H v : ℝ) := by
  have ht' : (c.t : ℝ) ≤ u := by exact_mod_cast ht
  rw [Cell.height, Rat.cast_mul, Rat.cast_sub]
  exact mul_nonneg (sub_nonneg.mpr ht') (c.price_nonneg H v)

private theorem cell_upper (c : Cell) {P : Params} (h : P.Admissible)
    {z : ℕ} (hz : P.z = z) (hz' : 14 ≤ z) {v : Array SieveEntry} (hv : SieveValid z v)
    {d u : ℚ} (hd : Real.log P.D = d) (hu : P.U = u) (hu' : 5 ≤ 9 * (P.U - 1/3))
    {H S : ℕ} (hH : 0 < H) (hS : H ≤ 4*S) (A a : ℕ)
    (ht : 1/5 ≤ c.t) (htu : c.t ≤ u)
    (hl : strict (.lit (c.t * d)) (.log (.lit (a+1 : ℕ))) = true) (hf : c.fits z H = true)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ P.z ≤ q ∧ (q : ℝ) < P.y ∧ a < q) :
    ∑ q ∈ Q with q ≤ c.stop, charges P A H S q ≤
      S * (c.height u H v : ℝ) * reciprocal a c.stop := by
  let K := (S : ℝ) * (c.height u H v : ℝ)
  have hK : 0 ≤ K := mul_nonneg (by positivity) (c.height_nonneg htu H v)
  calc
    _ ≤ ∑ q ∈ Q with q ≤ c.stop, K * (1 / (q : ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq, hqb⟩ := mem_filter.mp hq
      obtain ⟨hp, hzq, hqy, haq⟩ := hQ q hq
      refine (c.price_upper h hz hz' hv hp hzq hqy hqb hH hS hf A).trans ?_
      have hw := linear_weight h hd hu hu' ht htu (Nat.succ_pos a) haq hl
      have hC : P.C q ≤ (u : ℝ) - c.t := by
        unfold Params.C Params.W; rw [hu]; linarith
      have hprice := c.price_nonneg H v
      unfold K Cell.height
      push_cast
      calc
        _ ≤ ((u : ℝ) - c.t) * S * (c.price H v : ℝ) * (1 / (q : ℝ)) := by gcongr
        _ = _ := by ring
    _ = K * ∑ q ∈ Q with q ≤ c.stop, 1 / (q : ℝ) := (mul_sum ..).symm
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hK
      intro q hq
      obtain ⟨hq, hqb⟩ := mem_filter.mp hq
      exact between_iff.mpr ⟨(hQ q hq).1, (hQ q hq).2.2.2, hqb⟩

/-- A row may overrun y. Only the prime reciprocal sum is extended to the
whole cell; the charge bound is used solely where its hypotheses hold. -/
theorem rows_upper (hs : SchoenfeldPsi) {P : Params} (h : P.Admissible)
    {z : ℕ} (hz : P.z = z) (hz' : 14 ≤ z) {v : Array SieveEntry} (hv : SieveValid z v)
    {d u : ℚ} (hd : Real.log P.D = d) (hu : P.U = u) (hu' : 5 ≤ 9 * (P.U - 1/3))
    {H S last : ℕ} (hH : 0 < H) (hS : H ≤ 4*S) (hy : P.y ≤ last) (A : ℕ)
    {a : ℕ} {cs : List Cell} (hc : rowsCheck d u z H last a cs = true)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ P.z ≤ q ∧ (q : ℝ) < P.y ∧ a < q) :
    ∑ q ∈ Q, charges P A H S q ≤ S * (rowCost u H v cs : ℝ) := by
  induction cs generalizing a Q with
  | nil =>
    have hlast : last ≤ a := of_decide_eq_true hc
    have hempty : Q = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq => by
      obtain ⟨_, _, hqy, haq⟩ := hQ q hq
      have : q < last := by exact_mod_cast hqy.trans_le hy
      omega
    simp [hempty, rowCost]
  | cons c cs ih =>
    simp only [rowsCheck, Bool.and_eq_true, Cell.check, Cell.geometry, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hab, ht, htu⟩, hl⟩, hf⟩, hr⟩, hcs⟩ := hc
    rw [← sum_filter_add_sum_filter_not Q (· ≤ c.stop)]
    simp only [rowCost, List.map_cons, List.sum_cons, Rat.cast_add, mul_add]
    refine add_le_add ?_ (ih hcs _ fun q hq => ?_)
    · refine (cell_upper c h hz hz' hv hd hu hu' hH hS A a ht htu hl hf Q hQ).trans ?_
      unfold Cell.cost reciprocal
      push_cast
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (mass_upper hs hab hr)
        (mul_nonneg (by positivity) (c.height_nonneg htu H v))
    · obtain ⟨hq, hqb⟩ := mem_filter.mp hq
      obtain ⟨hp, hzq, hqy, _⟩ := hQ q hq
      exact ⟨hp, hzq, hqy, lt_of_not_ge hqb⟩

def centeredRowsCheck (d u : ℚ) (z H last : ℕ) (v : Array SieveEntry) (a : ℕ)
    (cs : List Cell) (prev : ℚ := 0) : Bool :=
  match cs with
  | [] => decide (last ≤ a)
  | c :: cs =>
    let k := c.height u H v
    c.geometry d u a z H && decide (c.stop ≤ last) &&
    (if 65536 ≤ a then
      (if prev ≤ k then intervalMassCheck a last c.mass
       else strict (.lit c.mass) (analyticLower a last)) &&
      centeredRowsCheck d u z H last v c.stop cs k
    else massCheck a c.stop c.mass && centeredRowsCheck d u z H last v c.stop cs 0)

private theorem centeredRows_upper (hs : SchoenfeldPsi) (hR : IntegratedPsiBound)
    {P : Params} (h : P.Admissible)
    {z : ℕ} (hz : P.z = z) (hz' : 14 ≤ z) {v : Array SieveEntry} (hv : SieveValid z v)
    {d u : ℚ} (hd : Real.log P.D = d) (hu : P.U = u) (hu' : 5 ≤ 9 * (P.U - 1/3))
    {H S last : ℕ} (hH : 0 < H) (hS : H ≤ 4*S) (hy : P.y ≤ last) (A : ℕ)
    {a : ℕ} {cs : List Cell} {prev : ℚ} (hc : centeredRowsCheck d u z H last v a cs prev = true)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ P.z ≤ q ∧ (q : ℝ) < P.y ∧ a < q) :
    ∑ q ∈ Q, charges P A H S q ≤ S *
      ((centeredCost u H v a cs prev : ℝ) + if 65536 ≤ a then (prev : ℝ) * reciprocal a last else 0) := by
  induction cs generalizing a Q prev with
  | nil =>
    have hlast : last ≤ a := of_decide_eq_true hc
    have hempty : Q = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq => by
      obtain ⟨_, _, hqy, haq⟩ := hQ q hq
      have : q < last := by exact_mod_cast hqy.trans_le hy
      omega
    have hz : primesBetween a last = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq => by
      obtain ⟨_, hqa, hql⟩ := between_iff.mp hq
      omega
    simp [hempty, reciprocal, hz, centeredCost]
  | cons c cs ih =>
    simp only [centeredRowsCheck, Bool.and_eq_true, Cell.geometry, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hab, ht, htu⟩, hl⟩, hf⟩, hbl⟩, hm⟩ := hc
    have htail (q) (hq : q ∈ Q.filter (¬ · ≤ c.stop)) :
        q.Prime ∧ P.z ≤ q ∧ (q : ℝ) < P.y ∧ c.stop < q := by
      obtain ⟨hq, hqb⟩ := mem_filter.mp hq
      obtain ⟨hp, hzq, hqy, _⟩ := hQ q hq
      exact ⟨hp, hzq, hqy, lt_of_not_ge hqb⟩
    have hcell := cell_upper c h hz hz' hv hd hu hu' hH hS A a ht htu hl hf Q hQ
    have hkn := c.height_nonneg htu H v
    let k := c.height u H v
    change 0 ≤ (k : ℝ) at hkn
    change _ ≤ (S : ℝ) * (k : ℝ) * reciprocal a c.stop at hcell
    rw [← sum_filter_add_sum_filter_not Q (· ≤ c.stop)]
    by_cases ha : 65536 ≤ a
    · simp only [ite_eq_left ha, Bool.and_eq_true] at hm
      obtain ⟨hm, hr⟩ := hm
      have hsuf : (0 : ℝ) ≤ S := by positivity
      have hp : ((k : ℝ) - prev) * reciprocal a last ≤ ((k : ℝ) - prev) * (c.mass : ℝ) := by
        split at hm
        · rename_i hk
          change prev ≤ k at hk
          exact mul_le_mul_of_nonneg_left
            (interval_mass_upper hs hR (hab.trans hbl) hm)
            (sub_nonneg.mpr (by exact_mod_cast hk))
        · rename_i hk
          change ¬ prev ≤ k at hk
          exact mul_le_mul_of_nonpos_left (analytic_lower hs hR ha (hab.trans hbl) hm)
            (sub_nonpos.mpr (by exact_mod_cast (lt_of_not_ge hk).le))
      have hnext := ih hr _ htail
      simp only [ite_eq_left (ha.trans hab)] at hnext
      have hadd := reciprocal_add hab hbl
      simp only [centeredCost, ite_eq_left ha, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
      change _ ≤ (S : ℝ) * (((k : ℝ) - prev) * c.mass +
        centeredCost u H v c.stop cs k + prev * reciprocal a last)
      calc
        _ ≤ (S : ℝ) * (k : ℝ) * reciprocal a c.stop + S *
            (centeredCost u H v c.stop cs k + (k : ℝ) * reciprocal c.stop last) :=
          add_le_add hcell hnext
        _ = (S : ℝ) * (((k : ℝ) - prev) * reciprocal a last +
            centeredCost u H v c.stop cs k + prev * reciprocal a last) := by
          rw [← hadd]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp le_rfl) le_rfl) hsuf
    · simp only [ite_eq_right ha, Bool.and_eq_true] at hm
      obtain ⟨hm, hr⟩ := hm
      have hnext := ih hr _ htail
      have hzero : (if 65536 ≤ c.stop then (0 : ℝ) * reciprocal c.stop last else 0) = 0 := by
        split <;> simp
      simp only [Rat.cast_zero, hzero, add_zero] at hnext
      simp only [centeredCost, ite_eq_right ha, Cell.cost, Rat.cast_add, Rat.cast_mul, add_zero, mul_add]
      refine add_le_add (hcell.trans ?_) hnext
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (mass_upper hs hab hm) (mul_nonneg (by positivity) hkn)

/-! ## Square penalties and the final balance -/

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem square_tail {T : ℕ} (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ 1023 < p ∧ p ≤ T) :
    ∑ p ∈ Q, 1 / (p : ℝ)^2 ≤ 1 / 7250 := by
  have hsmall : Q.filter (· ≤ 65536) ⊆ primesBetween 1023 65536 := by
    intro p hp
    obtain ⟨hp, ht⟩ := mem_filter.mp hp
    exact between_iff.mpr ⟨(hQ p hp).1, (hQ p hp).2.1, ht⟩
  have hlarge : Q.filter (¬ · ≤ 65536) ⊆ Ioc 65536 T := by
    intro p hp
    obtain ⟨hp, ht⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨lt_of_not_ge ht, (hQ p hp).2.2⟩
  have hc : blockMass 1023 65536 2 + 1 / 65536 ≤ (1 / 7250 : ℚ) := by decide +kernel
  have hc' : (blockMass 1023 65536 2 : ℝ) + 1 / 65536 ≤ 1 / 7250 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hc
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hh
  rw [← sum_filter_add_sum_filter_not Q (· ≤ 65536)]
  refine (add_le_add ((sum_le_sum_of_subset_of_nonneg hsmall fun _ _ _ => by positivity).trans
    (blockMass_upper (by decide) 2)) ?_).trans hc'
  calc
    _ ≤ ∑ p ∈ Q with ¬ p ≤ 65536, 1 / ((p : ℝ) * (p - 1)) := by
      refine sum_le_sum fun p hp => ?_
      have hp' : (1 : ℝ) < p := by
        exact_mod_cast (hQ p (mem_filter.mp hp).1).1.one_lt
      exact one_div_le_one_div_of_le (by have := sub_pos.mpr hp'; positivity) (by nlinarith)
    _ ≤ ∑ p ∈ Ioc 65536 T, 1 / ((p : ℝ) * (p - 1)) := by
      refine sum_le_sum_of_subset_of_nonneg hlarge fun p hp _ => ?_
      have hp' : (1 : ℝ) < p := by
        exact_mod_cast (show 1 < p from lt_trans (by decide) (mem_Ioc.mp hp).1)
      have := sub_pos.mpr hp'
      positivity
    _ ≤ _ := by simpa using tail_le 65536 T (by decide)

/-- Use half the maximal penalty on primes below 1024. Above that,
use a prime block and then sum a telescoping majorant. Count the floor errors
separately with the wheel, so T need not fit the finite prime table. -/
private theorem square_mass {P : Params} (h : P.Admissible)
    {z : ℕ} (hz : P.z = z) (hd : 14 ≤ (P.U + P.V) * Real.log P.D)
    {T : ℕ} (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ P.z ≤ p ∧ p < T) :
    ∑ p ∈ Q, P.w p * (1 / (p : ℝ)^2) ≤
      P.W * ((blockMass (z-1) 1023 2 : ℝ) / 2 + 1 / 7250) := by
  have hw := (P.W_pos h).le
  rw [← sum_filter_add_sum_filter_not Q (· ≤ 1023), mul_add]
  refine add_le_add ?_ ?_
  · have hlog : Real.log 1024 < 7 := by
      have e : strict (.log (.lit 1024)) (.lit 7) = true := by decide +kernel
      simpa only [Expr.denote, Rat.cast_ofNat] using
        (Expr.closedLT 32 7 (.log (.lit 1024)) (.lit 7) e)
    have hsub : Q.filter (· ≤ 1023) ⊆ primesBetween (z-1) 1023 := by
      intro p hp
      obtain ⟨hp, hle⟩ := mem_filter.mp hp
      obtain ⟨hp, hzp, _⟩ := hQ p hp
      rw [hz, Nat.cast_le] at hzp
      have := hp.pos
      exact between_iff.mpr ⟨hp, by omega, hle⟩
    calc
      _ ≤ ∑ p ∈ Q with p ≤ 1023, P.W / 2 * (1 / (p : ℝ)^2) := by
        refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (by positivity)
        obtain ⟨hp, hp'⟩ := mem_filter.mp hp
        have hp0 := (hQ p hp).1.pos
        have hl := (Real.log_le_log (by positivity : (0 : ℝ) < p)
          (by exact_mod_cast (show p ≤ 1024 by omega))).trans hlog.le
        refine (P.w_le_linear p).trans ?_
        rw [sub_le_iff_le_add, Params.t, div_le_iff₀ (Real.log_pos h.one_lt_D), Params.W]
        linarith
      _ = P.W / 2 * ∑ p ∈ Q with p ≤ 1023, 1 / (p : ℝ)^2 := (mul_sum ..).symm
      _ ≤ P.W / 2 * (blockMass (z-1) 1023 2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (blockMass_upper (by decide) 2)) (by positivity)
        exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = _ := by ring
  · have htail : ∀ p ∈ Q.filter (¬ · ≤ 1023), p.Prime ∧ 1023 < p ∧ p ≤ T := by
      intro p hp
      obtain ⟨hp, hgt⟩ := mem_filter.mp hp
      exact ⟨(hQ p hp).1, lt_of_not_ge hgt, (hQ p hp).2.2.le⟩
    calc
      _ ≤ ∑ p ∈ Q with ¬ p ≤ 1023, P.W * (1 / (p : ℝ)^2) :=
        sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (P.w_le_W p) (by positivity)
      _ = P.W * ∑ p ∈ Q with ¬ p ≤ 1023, 1 / (p : ℝ)^2 := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (square_tail _ htail) hw

theorem squares_upper {P : Params} (h : P.Admissible)
    {z : ℕ} (hz : P.z = z) (hz' : 14 ≤ z) {n N H S T : ℕ}
    {small : ℚ} (hsmall : blockMass (z-1) 1023 2 = small)
    (hn : n ≤ N) (hwin : n^2 + H + S ≤ (n+1)^2)
    (hT : 0 < T) (hd : 14 ≤ (P.U + P.V) * Real.log P.D) :
    ∑ s ∈ range S, ∑ m ∈ Ioc (n^2+s) (n^2+H+s), P.penalty m ≤
      S * (P.W * (squareCost small T H N : ℝ)) := by
  have eq : (S : ℝ) * (P.W * (squareCost small T H N : ℝ)) =
      ∑ _s ∈ range S, P.W * (squareCost small T H N : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [eq]
  refine sum_le_sum fun s hs => ?_
  have hs' := mem_range.mp hs
  have hB : n^2 + H + s < (n+1)^2 := by omega
  have he := P.penalty_sum_le_split h (Nat.le_add_right (n^2) s) hB (by omega) hT
  rw [show n^2 + H + s - (n^2+s) = H by omega] at he
  unfold squareCost
  rw [← hsmall]
  push_cast
  rw [mul_add]
  refine he.trans (add_le_add ?_ ?_)
  · let Q := (primesIn P.z P.y).filter (· < T)
    have hQ : ∀ p ∈ Q, p.Prime ∧ P.z ≤ p ∧ p < T := by
      intro p hp
      obtain ⟨hp, ht⟩ := mem_filter.mp hp
      obtain ⟨hp, hzp, -⟩ := mem_primesIn.mp hp
      exact ⟨hp, hzp, ht⟩
    have hc : (Q.card : ℝ) ≤ (5760 * (T : ℝ) + 207300) / 30030 := by
      have hs : Q ⊆ (Ioc 0 T).filter (·.Coprime 30030) := by
        intro p hp
        obtain ⟨hp, hzp, ht⟩ := hQ p hp
        rw [hz, Nat.cast_le] at hzp
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, ht.le⟩, hp.coprime_iff_not_dvd.mpr ?_⟩
        intro hdvd
        have := factors30030 p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by decide⟩)
        omega
      refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
      have hw := wcount_interval_le (by decide) wheel_30030 (Nat.zero_le T)
      rw [phi30030] at hw
      norm_num at hw
      exact hw
    have hm := square_mass h hz hd Q hQ
    have hw := (P.W_pos h).le
    calc
      _ = H * (∑ p ∈ Q, P.w p * (1 / (p : ℝ)^2)) + ∑ p ∈ Q, P.w p := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ H * (P.W * ((blockMass (z-1) 1023 2 : ℝ) / 2 + 1 / 7250)) +
          P.W * ((5760 * (T : ℝ) + 207300) / 30030) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) ?_
        refine (sum_le_sum (s := Q) fun p _ => P.w_le_W p).trans ?_
        rw [sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left hc hw
      _ = _ := by ring
  · have hle : n^2 + H + s ≤ (N+1)^2 := hB.le.trans (by gcongr)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_div_right hle)) (P.W_pos h).le

/-- A fixed parameter set and a checked row cover every translated window
that fits in the stated range. The root uses Z and the outer prices use z. -/
private theorem slab_sound_of_upper {P : Params} (h : P.Admissible)
    {z Z : ℕ} (hz : P.z = z) (hZ : P.Z = Z) (hz' : 14 ≤ z)
    {V : Array SieveEntry} (hV : SieveValid Z V)
    {d u w : ℚ} (hd : Real.log P.D = d) (hu : P.U = u) (hw : P.W = w)
    (hu' : 5 ≤ 9 * (P.U - 1/3))
    {H S T N k : ℕ} (hH : 0 < H) (hS : H ≤ 4*S)
    (hT : 0 < T) (hscale : 14 ≤ (P.U + P.V) * Real.log P.D) (hk : k < 85) (hcap : 2^k ≤ 32*H)
    (hend : (((N+1)^2 : ℕ) : ℝ) ≤ P.D ^ P.g)
    {small : ℚ} (hsmall : blockMass (z-1) 1023 2 = small)
    {ms : List Mark} (hm : marksCheck ms z Z H d u w = true)
    {n : ℕ} (hn : n ≤ N) (hwin : n^2 + H + S ≤ (n+1)^2)
    {debit : ℚ} (ho : ∑ q ∈ primesIn P.Z P.y, charges P (n^2) H S q ≤ S * (debit : ℝ))
    (hpos : 0 < w * (H * (V[k]!).lo / (sieveScale : ℚ)) + credit ms H u w V -
      debit - w * squareCost small T H N) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ ArithmeticFunction.cardFactors m ≤ 2 := by
  have hr := root_lower hV hZ.le (Nat.lt_add_of_pos_right hH : n^2 < n^2 + H)
    (S := S) (by simpa using hS) hk (by simpa using hcap)
  rw [Nat.add_sub_cancel_left] at hr
  have hmarks := marks_lower h hz hZ hV hd hu hw hu' hH hS (n^2) hm
  refine p2_of_ledger P h le_rfl hwin (le_trans (Nat.cast_le.mpr
    (hwin.trans (by gcongr : (n+1)^2 ≤ (N+1)^2))) hend)
    (mul_le_mul_of_nonneg_left hr (P.W_pos h).le) hmarks
    ho (squares_upper h hz hz' hsmall hn hwin hT hscale) ?_
  have hb : (0 : ℝ) < (((w * (H * (V[k]!).lo / (sieveScale : ℚ)) + credit ms H u w V -
      debit - w * squareCost small T H N) : ℚ) : ℝ) := by exact_mod_cast hpos
  push_cast at hb
  have hSp : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  rw [hw]
  unfold priced
  convert mul_pos hSp hb using 1
  ring

theorem slab_sound (hs : SchoenfeldPsi) {P : Params} (h : P.Admissible)
    {z Z : ℕ} (hz : P.z = z) (hZ : P.Z = Z) (hz' : 14 ≤ z)
    {v V : Array SieveEntry} (hv : SieveValid z v) (hV : SieveValid Z V)
    {d u w : ℚ} (hd : Real.log P.D = d) (hu : P.U = u) (hw : P.W = w)
    (hu' : 5 ≤ 9 * (P.U - 1/3))
    {H S last T N k : ℕ} (hH : 0 < H) (hS : H ≤ 4*S) (hy : P.y ≤ last)
    (hT : 0 < T) (hscale : 14 ≤ (P.U + P.V) * Real.log P.D) (hk : k < 85) (hcap : 2^k ≤ 32*H)
    (hend : (((N+1)^2 : ℕ) : ℝ) ≤ P.D ^ P.g)
    {small : ℚ} (hsmall : blockMass (z-1) 1023 2 = small)
    {ms : List Mark} (hm : marksCheck ms z Z H d u w = true)
    {cs : List Cell} (hc : rowsCheck d u z H last (Z-1) cs = true)
    (hpos : 0 < balance u w small H T N k v V ms cs)
    {n : ℕ} (hn : n ≤ N) (hwin : n^2 + H + S ≤ (n+1)^2) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ ArithmeticFunction.cardFactors m ≤ 2 := by
  have ho := rows_upper hs h hz hz' hv hd hu hu' hH hS hy (n^2) hc
    (primesIn P.Z P.y) (fun q hq => by
      obtain ⟨hp, hzq, hqy⟩ := mem_primesIn.mp hq
      refine ⟨hp, h.z_le_Z.trans hzq, hqy, ?_⟩
      rw [hZ, Nat.cast_le] at hzq
      have := hp.pos
      omega)
  exact slab_sound_of_upper h hz hZ hz' hV hd hu hw hu' hH hS hT hscale hk hcap hend
    hsmall hm hn hwin ho hpos

/-- All geometry fixed by one choice of logarithmic level and two cutoffs.
Check the endpoints on the log scale to avoid exponentiating large rationals. -/
structure Level where
  d : ℚ
  z : ℕ
  Z : ℕ
  last : ℕ
  N : ℕ

namespace Level

def params (c : Level) : Params :=
  ⟨Real.exp c.d, 397/200, 99/100, 1/200, c.z, c.Z⟩

def check (c : Level) : Bool :=
  decide (14 ≤ c.z ∧ c.z ≤ c.Z ∧ 14 ≤ (99/100 + 1/200)*c.d ∧ 0 < c.last) &&
    strict (.lit (c.d/200)) (.log (.lit c.z)) &&
    strict (.log (.lit c.Z)) (.lit (c.d * (99/100))) &&
    strict (.log (.lit (c.Z^3 : ℕ))) (.lit c.d) &&
    strict (.lit (c.d * (99/100))) (.log (.lit c.last)) &&
    strict (.log (.lit ((c.N+1)^2 : ℕ))) (.lit (c.d * (397/200)))

structure Valid (c : Level) : Prop where
  adm : c.params.Admissible
  hz : 14 ≤ c.z
  scale : 14 ≤ (c.params.U + c.params.V) * Real.log c.params.D
  top : c.params.y ≤ c.last
  degree : (((c.N+1)^2 : ℕ) : ℝ) ≤ c.params.D ^ c.params.g

private theorem exp_upper {x : ℚ} {n : ℕ} (hn : 0 < n)
    (h : strict (.lit x) (.log (.lit n)) = true) : Real.exp (x : ℝ) ≤ n :=
  ((Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < n)).mp (log_lower h)).le

private theorem exp_lower {x : ℚ} {n : ℕ}
    (h : strict (.log (.lit n)) (.lit x) = true) : (n : ℝ) < Real.exp x := by
  have hlog : Real.log n < (x : ℝ) := by
    simpa only [Expr.denote, Rat.cast_natCast] using
      Expr.closedLT 32 7 (.log (.lit n)) (.lit x) h
  exact Real.lt_exp_of_log_lt hlog

theorem valid {c : Level} (hc : c.check = true) : c.Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hz, hzZ, hd, hlast⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  have e1 := exp_upper (by omega : 0 < c.z) h1
  have e2 := (exp_lower h2).le
  have e3 := exp_lower h3
  have e4 := exp_upper hlast h4
  have e5 := (exp_lower h5).le
  have hscale := (Rat.cast_le (K := ℝ)).mpr hd
  push_cast at e1 e2 e3 e4 e5 hscale
  have hpos : 0 < (c.d : ℝ) := by linarith
  refine ⟨?_, hz, ?_, ?_, ?_⟩
  · refine ⟨Real.one_lt_exp_iff.mpr hpos, by norm_num [params], by norm_num [params],
      by norm_num [params], by norm_num [params], by norm_num [params], ?_,
      Nat.cast_le.mpr hzZ, ?_, e3⟩
    · simpa only [params, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        div_eq_mul_inv, one_mul] using e1
    · simpa only [params, Params.y, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] using e2
  · simpa only [params, Real.log_exp] using hscale
  · simpa only [params, Params.y, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] using e4
  · simpa only [params, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one] using e5

theorem sound (hs : SchoenfeldPsi) {c : Level} (h : c.Valid)
    {v V : Array SieveEntry} (hv : SieveValid c.z v) (hV : SieveValid c.Z V)
    {H S T k lo : ℕ} {small : ℚ} {ms : List Mark} {cs : List Cell}
    (hsmall : blockMass (c.z-1) 1023 2 = small)
    (geom : 0 < H ∧ H ≤ 4*S ∧ 0 < T ∧ k < 85 ∧ 2^k ≤ 32*H ∧ H + S ≤ 2*lo+1)
    (hm : marksCheck ms c.z c.Z H c.d (99/100) (197/200) = true)
    (hc : rowsCheck c.d (99/100) c.z H c.last (c.Z-1) cs = true)
    (hpos : 0 < balance (99/100) (197/200) small H T c.N k v V ms cs)
    {n : ℕ} (hlo : lo ≤ n) (hhi : n ≤ c.N) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ ArithmeticFunction.cardFactors m ≤ 2 := by
  obtain ⟨hH,hS,hT,hk,hcap,hwin⟩ := geom
  refine slab_sound hs h.adm rfl rfl h.hz hv hV (d := c.d) (u := 99/100) (w := 197/200)
    (Real.log_exp _) (by norm_num [params]) (by norm_num [params, Params.W]) (by norm_num [params])
    hH hS h.top hT h.scale hk hcap h.degree hsmall hm hc hpos hhi ?_
  nlinarith

theorem soundCentered (hs : SchoenfeldPsi) (hR : IntegratedPsiBound) {c : Level} (h : c.Valid)
    {v V : Array SieveEntry} (hv : SieveValid c.z v) (hV : SieveValid c.Z V)
    {H S T k lo : ℕ} {small : ℚ} {ms : List Mark} {cs : List Cell}
    (hsmall : blockMass (c.z-1) 1023 2 = small)
    (geom : 0 < H ∧ H ≤ 4*S ∧ 0 < T ∧ k < 85 ∧ 2^k ≤ 32*H ∧ H + S ≤ 2*lo+1)
    (hm : marksCheck ms c.z c.Z H c.d (99/100) (197/200) = true)
    (hc : centeredRowsCheck c.d (99/100) c.z H c.last v (c.Z-1) cs = true)
    (hpos : 0 < balance (99/100) (197/200) small H T c.N k v V ms cs (some (c.Z-1)))
    {n : ℕ} (hlo : lo ≤ n) (hhi : n ≤ c.N) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ ArithmeticFunction.cardFactors m ≤ 2 := by
  obtain ⟨hH, hS, hT, hk, hcap, hwin⟩ := geom
  have hd : Real.log c.params.D = c.d := Real.log_exp _
  have hu : c.params.U = ((99/100 : ℚ) : ℝ) := by norm_num [params]
  have hu' : 5 ≤ 9 * (c.params.U - 1/3) := by norm_num [params]
  have ho := centeredRows_upper hs hR h.adm rfl h.hz hv hd hu hu' hH hS h.top (n^2) hc
    (primesIn c.params.Z c.params.y) (fun q hq => by
      obtain ⟨hp, hzq, hqy⟩ := mem_primesIn.mp hq
      have hZ : c.Z ≤ q := by
        exact_mod_cast (show (c.Z : ℝ) ≤ (q : ℝ) from hzq)
      exact ⟨hp, h.adm.z_le_Z.trans hzq, hqy, by have := hp.pos; omega⟩)
  have hr : (if 65536 ≤ c.Z - 1 then (0 : ℝ) * reciprocal (c.Z - 1) c.last else 0) = 0 := by
    split <;> simp
  simp only [Rat.cast_zero, hr, add_zero] at ho
  refine slab_sound_of_upper h.adm rfl rfl h.hz hV hd hu (by norm_num [params, Params.W])
    hu' hH hS hT h.scale hk hcap h.degree hsmall hm hhi ?_ ho hpos
  nlinarith

end Level

end
end Legendre.P2.Ledger
