import Legendre.P2.Ledger.Assembly
import Legendre.P2.Ledger.Mertens
import Legendre.P2.Ledger.Outer
import Legendre.P2.Greaves.Bad
import Legendre.P2.Interval.Expr

/-! # A fixed-parameter slab of the Greaves ledger

The length H and translation count S fit even the smallest window. The
degree condition and the large-square count use the largest endpoint.
With z = Z the marked sum is empty. We bound the outer sum by a list of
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

def massScale : ℕ := 1000000000000

def blockMass (a b j : ℕ) : ℚ :=
  (((blockList a b).map fun p => massScale / p ^ j + 1).sum : ℕ) / (massScale : ℚ)

theorem blockMass_upper {a b : ℕ} (hb : b ≤ 65536) (j : ℕ) :
    ∑ p ∈ primesBetween a b, 1 / (p : ℝ) ^ j ≤ blockMass a b j := by
  let f := fun p : ℕ => massScale / p ^ j + 1
  have hQ : (0 : ℝ) < massScale := by norm_num [massScale]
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

/-! ## Outer cells

Prices are per translate, before division by the outer prime. -/

inductive Method where
  | capacity (k : ℕ)
  | wheel30
  | wheel30030

structure Cell where
  stop : ℕ
  method : Method
  t : ℚ
  mass : ℚ

def Cell.price (c : Cell) (H : ℕ) (v : Array SieveEntry) : ℚ :=
  match c.method with
  | .capacity k => H * (v[k]!).hi / (1000000000000 : ℚ)
  | .wheel30 => (8 * (H : ℚ) + 56 * c.stop) / 30
  | .wheel30030 => (5760 * (H : ℚ) + 213060 * c.stop) / 30030

def Cell.fits (c : Cell) (H : ℕ) : Bool :=
  match c.method with
  | .capacity k => decide (k < 85 ∧ 2 ^ k * c.stop ≤ 32 * H)
  | _ => true

def Cell.check (c : Cell) (d u : ℚ) (a H : ℕ) : Bool :=
  decide (a ≤ c.stop ∧ 1/5 ≤ c.t ∧ c.t ≤ u) &&
    strict (.lit (c.t * d)) (.log (.lit (a+1 : ℕ))) &&
    c.fits H && massCheck a c.stop c.mass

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
    {H S : ℕ} (hH : 0 < H) (hS : H ≤ 4*S) (hf : c.fits H = true) (A : ℕ) :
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
    simp only [price, hm, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    exact e.trans_eq (by unfold priced; ring)

def Cell.cost (c : Cell) (u : ℚ) (H : ℕ) (v : Array SieveEntry) : ℚ :=
  (u - c.t) * c.price H v * c.mass

def rowsCheck (d u : ℚ) (H last : ℕ) : ℕ → List Cell → Bool
  | a, [] => decide (last ≤ a)
  | a, c :: cs => c.check d u a H && rowsCheck d u H last c.stop cs

def rowCost (u : ℚ) (H : ℕ) (v : Array SieveEntry) (cs : List Cell) :=
  (cs.map fun c => c.cost u H v).sum

/-- A row may overrun y. Only the prime reciprocal sum is extended to the
whole cell; the charge bound is used solely where its hypotheses hold. -/
theorem rows_upper (hs : SchoenfeldPsi) {P : Params} (h : P.Admissible)
    {z : ℕ} (hz : P.z = z) (hz' : 14 ≤ z) {v : Array SieveEntry} (hv : SieveValid z v)
    {d u : ℚ} (hd : Real.log P.D = d) (hu : P.U = u) (hu' : 5 ≤ 9 * (P.U - 1/3))
    {H S last : ℕ} (hH : 0 < H) (hS : H ≤ 4*S) (hy : P.y ≤ last) (A : ℕ)
    {a : ℕ} {cs : List Cell} (hc : rowsCheck d u H last a cs = true)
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
          have hlog := log_lower hl
          rw [Rat.cast_mul, ← hd] at hlog
          have htq : (c.t : ℝ) ≤ P.t q := (le_div_iff₀ (Real.log_pos h.one_lt_D)).mpr
            (hlog.le.trans (Real.log_le_log (by positivity) (by exact_mod_cast haq : ((a+1 : ℕ) : ℝ) ≤ q)))
          have h5 : (1:ℝ)/5 ≤ c.t := by
            have h5' : ((1/5:ℚ) : ℝ) ≤ c.t := by exact_mod_cast ht
            simpa using h5'
          have hw : (c.t : ℝ) - P.V ≤ P.w q := by
            refine le_min (sub_le_sub htq le_rfl) (le_min ?_ ?_)
            · have hq5 := h5.trans htq
              nlinarith [h.V_pos, mul_le_mul_of_nonneg_right hu' (sq_nonneg (P.t q))]
            · unfold Params.W; rw [hu]; linarith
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

def squareCost (z T H N : ℕ) : ℚ :=
  H * blockMass (z-1) (T-1) 2 + (blockList (z-1) (T-1)).length +
    (((N+1)^2 / T^2 : ℕ) : ℚ)

theorem squares_upper {P : Params} (h : P.Admissible)
    {z : ℕ} (hz : P.z = z) {n N H S T : ℕ} (hn : n ≤ N) (hwin : n^2 + H + S ≤ (n+1)^2)
    (hT : 0 < T) (hT' : T ≤ 65536) :
    ∑ s ∈ range S, ∑ m ∈ Ioc (n^2+s) (n^2+H+s), P.penalty m ≤
      S * (P.W * (squareCost z T H N : ℝ)) := by
  have eq : (S : ℝ) * (P.W * (squareCost z T H N : ℝ)) =
      ∑ _s ∈ range S, P.W * (squareCost z T H N : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [eq]
  refine sum_le_sum fun s hs => ?_
  have hs' := mem_range.mp hs
  have hB : n^2 + H + s < (n+1)^2 := by omega
  have he := P.penalty_sum_le_split h (Nat.le_add_right (n^2) s) hB (by omega) hT
  rw [show n^2 + H + s - (n^2+s) = H by omega] at he
  unfold squareCost
  push_cast
  rw [mul_add]
  refine he.trans (add_le_add ?_ ?_)
  · let Q := (primesIn P.z P.y).filter (· < T)
    let R := primesBetween (z-1) (T-1)
    have hsub : Q ⊆ R := by
      intro p hp
      obtain ⟨hp, hpt⟩ := mem_filter.mp hp
      obtain ⟨hp, hzp, _⟩ := mem_primesIn.mp hp
      rw [hz, Nat.cast_le] at hzp
      have := hp.pos
      exact between_iff.mpr ⟨hp, by omega, by omega⟩
    have hc : R.card = (blockList (z-1) (T-1)).length := by
      unfold R
      rw [block_eq (b := T-1) (by omega), blockList, List.toFinset_card_of_nodup (nodup_primeList _ _)]
    have hw := (P.W_pos h).le
    calc
      _ ≤ ∑ p ∈ Q, P.W * ((H : ℝ) / (p : ℝ)^2 + 1) :=
        sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (P.w_le_W p) (by positivity)
      _ ≤ ∑ p ∈ R, P.W * ((H : ℝ) / (p : ℝ)^2 + 1) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = P.W * (H * (∑ p ∈ R, 1 / (p : ℝ)^2) + R.card) := by
        rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
        simp only [mul_one_div]
      _ ≤ _ := by
        rw [hc]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (blockMass_upper (by omega) 2) (Nat.cast_nonneg _)) le_rfl) hw
  · have hle : n^2 + H + s ≤ (N+1)^2 := hB.le.trans (by gcongr)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_div_right hle)) (P.W_pos h).le

def balance (u w : ℚ) (H z T N k : ℕ) (v : Array SieveEntry) (cs : List Cell) : ℚ :=
  w * (H * (v[k]!).lo / (1000000000000 : ℚ)) - rowCost u H v cs - w * squareCost z T H N

/-- A fixed parameter set and a checked row cover every translated window
that fits in the stated range. The cutoff z is used for both prime sets. -/
theorem slab_sound (hs : SchoenfeldPsi) {P : Params} (h : P.Admissible)
    {z : ℕ} (hz : P.z = z) (hZ : P.Z = P.z) (hz' : 14 ≤ z)
    {v : Array SieveEntry} (hv : SieveValid z v)
    {d u w : ℚ} (hd : Real.log P.D = d) (hu : P.U = u) (hw : P.W = w)
    (hu' : 5 ≤ 9 * (P.U - 1/3))
    {H S last T N k : ℕ} (hH : 0 < H) (hS : H ≤ 4*S) (hy : P.y ≤ last)
    (hT : 0 < T) (hT' : T ≤ 65536) (hk : k < 85) (hcap : 2^k ≤ 32*H)
    (hend : (((N+1)^2 : ℕ) : ℝ) ≤ P.D ^ P.g)
    {cs : List Cell} (hc : rowsCheck d u H last (z-1) cs = true)
    (hpos : 0 < balance u w H z T N k v cs)
    {n : ℕ} (hn : n ≤ N) (hwin : n^2 + H + S ≤ (n+1)^2) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ ArithmeticFunction.cardFactors m ≤ 2 := by
  have hr := root_lower hv (hZ.trans hz).le (Nat.lt_add_of_pos_right hH : n^2 < n^2 + H)
    (S := S) (by simpa using hS) hk (by simpa using hcap)
  rw [Nat.add_sub_cancel_left] at hr
  have hm : primesIn P.z P.Z = ∅ := by
    ext p; simp only [mem_primesIn, hZ, notMem_empty, iff_false]
    exact fun hp => hp.2.2.not_ge hp.2.1
  have ho := rows_upper hs h hz hz' hv hd hu hu' hH hS hy (n^2) hc
    (primesIn P.Z P.y) (fun q hq => by
      obtain ⟨hp, hzq, hqy⟩ := mem_primesIn.mp hq
      rw [hZ] at hzq
      refine ⟨hp, hzq, hqy, ?_⟩
      rw [hz, Nat.cast_le] at hzq
      omega)
  refine p2_of_ledger P h le_rfl hwin (le_trans (Nat.cast_le.mpr
    (hwin.trans (by gcongr : (n+1)^2 ≤ (N+1)^2))) hend)
    (mul_le_mul_of_nonneg_left hr (P.W_pos h).le) (Mk := 0) (by rw [hm, sum_empty])
    ho (squares_upper h hz hn hwin hT hT') ?_
  have hb : (0 : ℝ) < balance u w H z T N k v cs := by exact_mod_cast hpos
  unfold balance at hb
  push_cast at hb
  have hSp : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  rw [hw]
  unfold priced
  convert mul_pos hSp hb using 1
  ring

end
end Legendre.P2.Ledger
