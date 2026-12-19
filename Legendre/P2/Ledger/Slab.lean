import Legendre.P2.Ledger.SlabData
import Legendre.P2.Ledger.SquarePrice
import Legendre.P2.Ledger.Assembly
import Legendre.P2.Ledger.Mertens
import Legendre.P2.Ledger.Outer
import Legendre.P2.Greaves.Bad
import Legendre.P2.Interval.Expr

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
  | .square64 => decide (65 ≤ z)
  | _ => true

def Cell.check (c : Cell) (d u : ℚ) (a z H : ℕ) : Bool :=
  decide (a ≤ c.stop ∧ 1/5 ≤ c.t ∧ c.t ≤ u) &&
    strict (.lit (c.t * d)) (.log (.lit (a+1 : ℕ))) &&
    c.fits z H && massCheck a c.stop c.mass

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

private theorem factors30 : ∀ r ∈ Nat.primeFactors 30, r < 14 := by decide +kernel
private theorem factors30030 : ∀ r ∈ Nat.primeFactors 30030, r < 14 := by decide +kernel
private theorem period30 : devTree 30 (Nat.totient 30) (-28) 20 8 0 30 0 =
    some (Nat.totient 30) := by decide +kernel
private theorem phi30030 : Nat.totient 30030 = 5760 := by decide +kernel

theorem Cell.price_upper (c : Cell) {P : Params} (h : P.Admissible)
    {z : ℕ} (hz : P.z = z) (hz' : 14 ≤ z) {v : Array SieveEntry} (hv : SieveValid z v)
    {q : ℕ} (hq : q.Prime) (hzq : P.z ≤ q) (hqy : (q : ℝ) < P.y) (hqb : q ≤ c.stop)
    {H S : ℕ} (hH : 0 < H) (hS : H ≤ 4*S) (hf : c.fits z H = true) (A : ℕ) :
    charges P A H S q ≤ P.C q * S * (c.price H v : ℝ) * (1 / q) := by
  have h14 : ∀ r : ℕ, r < 14 → (r : ℝ) < P.z := fun r hr => by
    rw [hz]; exact_mod_cast hr.trans_le hz'
  cases hm : c.method with
  | wheel30 =>
    simp only [price, hm, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    exact_mod_cast byWheel h hq hzq hqy hqb (by decide : 0 < 30)
      (fun r hr => h14 r (factors30 r hr)) period30
      (by decide : Nat.totient 30 = 8) (y := 56) (by decide) A H S
  | wheel30030 =>
    simp only [price, hm, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    exact_mod_cast byWheel h hq hzq hqy hqb (by decide : 0 < 30030)
      (fun r hr => h14 r (factors30030 r hr)) wheel_30030 phi30030 (y := 213060) (by decide) A H S
  | square64 =>
    simp only [fits, hm, decide_eq_true_eq] at hf
    have hr : (square64.N : ℝ) + 1 ≤ P.z := by
      rw [hz]
      change ((64 : ℕ) : ℝ) + 1 ≤ z
      exact_mod_cast hf
    rw [price, hm]
    exact square64.bound h hr hq hzq hqy hqb hH hS A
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

def rowsCheck (d u : ℚ) (z H last : ℕ) : ℕ → List Cell → Bool
  | a, [] => decide (last ≤ a)
  | a, c :: cs => c.check d u a z H && rowsCheck d u z H last c.stop cs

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
    simp only [rowsCheck, Bool.and_eq_true, Cell.check, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hab, ht, htu⟩, hl⟩, hf⟩, hr⟩, hcs⟩ := hc
    rw [← sum_filter_add_sum_filter_not Q (· ≤ c.stop)]
    simp only [rowCost, List.map_cons, List.sum_cons, Rat.cast_add, mul_add]
    refine add_le_add ?_ (ih hcs _ fun q hq => ?_)
    · have ht' : (c.t : ℝ) ≤ u := by exact_mod_cast htu
      have hprice : 0 ≤ (c.price H v : ℝ) := by
        unfold Cell.price; split <;> positivity
      let K := ((u : ℝ) - c.t) * S * (c.price H v : ℝ)
      have hK : 0 ≤ K := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') (by positivity)) hprice
      calc
        _ ≤ ∑ q ∈ Q with q ≤ c.stop, K * (1 / (q : ℝ)) := by
          refine sum_le_sum fun q hq => ?_
          obtain ⟨hq, hqb⟩ := mem_filter.mp hq
          obtain ⟨hp, hzq, hqy, haq⟩ := hQ q hq
          refine (c.price_upper h hz hz' hv hp hzq hqy hqb hH hS hf A).trans ?_
          have hw := linear_weight h hd hu hu' ht htu (Nat.succ_pos a) haq hl
          have hC : P.C q ≤ (u : ℝ) - c.t := by
            unfold Params.C Params.W; rw [hu]; linarith
          unfold K
          gcongr
        _ = K * ∑ q ∈ Q with q ≤ c.stop, 1 / (q : ℝ) := (mul_sum ..).symm
        _ ≤ K * (c.mass : ℝ) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (mass_upper hs hab hr)) hK
          refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun _ _ _ => by positivity)
          obtain ⟨hq, hqb⟩ := mem_filter.mp hq
          exact between_iff.mpr ⟨(hQ q hq).1, (hQ q hq).2.2.2, hqb⟩
        _ = _ := by unfold Cell.cost K; push_cast; ring
    · obtain ⟨hq, hqb⟩ := mem_filter.mp hq
      obtain ⟨hp, hzq, hqy, _⟩ := hQ q hq
      exact ⟨hp, hzq, hqy, lt_of_not_ge hqb⟩

/-! ## Square penalties and the final balance -/

/-- Use half the maximal penalty on primes below 1024. Above that,
sum a telescoping majorant over all integers. Count the floor errors
separately with the wheel, so T need not fit the finite prime table. -/
private theorem square_mass {P : Params} (h : P.Admissible)
    {z : ℕ} (hz : P.z = z) (hd : 14 ≤ (P.U + P.V) * Real.log P.D)
    {T : ℕ} (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ P.z ≤ p ∧ p < T) :
    ∑ p ∈ Q, P.w p * (1 / (p : ℝ)^2) ≤
      P.W * ((blockMass (z-1) 1023 2 : ℝ) / 2 + 1 / 1023) := by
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
  · have hsub : Q.filter (¬ · ≤ 1023) ⊆ Ioc 1023 T := by
      intro p hp
      obtain ⟨hp, hgt⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨lt_of_not_ge hgt, (hQ p hp).2.2.le⟩
    calc
      _ ≤ ∑ p ∈ Q with ¬ p ≤ 1023, P.W * (1 / ((p : ℝ) * (p - 1))) := by
        refine sum_le_sum fun p hp => mul_le_mul (P.w_le_W p) ?_ (by positivity) hw
        have hp' : (1 : ℝ) < p := by exact_mod_cast (hQ p (mem_filter.mp hp).1).1.one_lt
        exact one_div_le_one_div_of_le (by have := sub_pos.mpr hp'; positivity) (by nlinarith)
      _ = P.W * ∑ p ∈ Q with ¬ p ≤ 1023, 1 / ((p : ℝ) * (p - 1)) := (mul_sum ..).symm
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (le_trans (b := ∑ p ∈ Ioc 1023 T, 1 / ((p : ℝ) * (p - 1))) ?_ ?_) hw
        · refine sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => ?_)
          have hp' : (1 : ℝ) < p := by
            exact_mod_cast (show 1 < p from lt_trans (by decide) (mem_Ioc.mp hp).1)
          have := sub_pos.mpr hp'
          positivity
        · simpa using tail_le 1023 T (by decide)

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
      _ ≤ H * (P.W * ((blockMass (z-1) 1023 2 : ℝ) / 2 + 1 / 1023)) +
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
  have hr := root_lower hV hZ.le (Nat.lt_add_of_pos_right hH : n^2 < n^2 + H)
    (S := S) (by simpa using hS) hk (by simpa using hcap)
  rw [Nat.add_sub_cancel_left] at hr
  have hmarks := marks_lower h hz hZ hV hd hu hw hu' hH hS (n^2) hm
  have ho := rows_upper hs h hz hz' hv hd hu hu' hH hS hy (n^2) hc
    (primesIn P.Z P.y) (fun q hq => by
      obtain ⟨hp, hzq, hqy⟩ := mem_primesIn.mp hq
      refine ⟨hp, h.z_le_Z.trans hzq, hqy, ?_⟩
      rw [hZ, Nat.cast_le] at hzq
      have := hp.pos
      omega)
  refine p2_of_ledger P h le_rfl hwin (le_trans (Nat.cast_le.mpr
    (hwin.trans (by gcongr : (n+1)^2 ≤ (N+1)^2))) hend)
    (mul_le_mul_of_nonneg_left hr (P.W_pos h).le) hmarks
    ho (squares_upper h hz hz' hsmall hn hwin hT hscale) ?_
  have hb : (0 : ℝ) < balance u w small H T N k v V ms cs := by exact_mod_cast hpos
  unfold balance at hb
  push_cast at hb
  have hSp : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  rw [hw]
  unfold priced
  convert mul_pos hSp hb using 1
  ring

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

end Level

end
end Legendre.P2.Ledger
