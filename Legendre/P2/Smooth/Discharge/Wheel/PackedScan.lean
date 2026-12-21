-- Adapted from legendre-almost-primes (Apache-2.0),
-- lean/LegendreP2/Proofs/H25/FutureWheel37Scan.lean,
-- commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- License and contributors: third_party/legendre-almost-primes/.
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! S9 §5, L9 (row 37, wheel cells). Exact extremal counts of a primorial wheel over
ALL translates, checked by big-number arithmetic in the kernel.

A function `f : ℕ → ℕ` with small values is packed as `∑ f i * 2^(w*i)`. The
indicator of the integers coprime to a product of primes is built with geometric
sums and bitwise `and`. Window counts for every start are obtained by adding
shifted copies (an addition chain `Prog`). One masked comparison then bounds the
count for all `M` starts at once. No list of length `M` is ever formed. -/
namespace Legendre.P2.Smooth.Wheel.PackedScan
open Finset

/-- The number of coprime labels in a half-open block of integer width. -/
def wheelCount (W start width : ℕ) : ℕ :=
  ((Finset.range width).filter fun i => (start+i).Coprime W).card

/-- Little-endian packing of `n` digits of `w` bits. -/
def pk (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pk w f n + f n * 2^(w*n)

theorem pk_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : pk w f n = pk w g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pk]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem pk_lt {w n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^w) : pk w f n < 2^(w*n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 : f n + 1 ≤ 2^w := h n (Nat.lt_succ_self n)
    have h3 : (f n + 1) * 2^(w*n) ≤ 2^w * 2^(w*n) := Nat.mul_le_mul_right _ h2
    have h4 : 2^(w*(n+1)) = 2^w * 2^(w*n) := by rw [← pow_add]; ring_nf
    have h5 : (f n + 1) * 2^(w*n) = f n * 2^(w*n) + 2^(w*n) := by ring
    simp only [pk]
    rw [h4]
    omega

theorem pk_add (w : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    pk w f n + pk w g n = pk w (fun i => f i + g i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pk]; rw [← ih]; ring

theorem pk_mul (w c : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    c * pk w f n = pk w (fun i => c * f i) n := by
  induction n with
  | zero => simp [pk]
  | succ n ih => simp only [pk]; rw [← ih]; ring

theorem pk_sub {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) :
    pk w f n - pk w g n = pk w (fun i => f i - g i) n := by
  have h1 := pk_add w (fun i => f i - g i) g n
  have h2 : pk w (fun i => f i - g i + g i) n = pk w f n :=
    pk_congr (fun i hi => Nat.sub_add_cancel (h i hi))
  omega

theorem pk_split (w : ℕ) (f : ℕ → ℕ) (n m : ℕ) :
    pk w f (n+m) = pk w f n + 2^(w*n) * pk w (fun i => f (n+i)) m := by
  induction m with
  | zero => simp [pk]
  | succ m ih =>
    show pk w f (n+m) + f (n+m) * 2^(w*(n+m)) = _
    rw [ih]
    simp only [pk]
    rw [Nat.mul_add w n m, pow_add]
    ring

theorem pk_mod {w n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^w) (m : ℕ) :
    pk w f (n+m) % 2^(w*n) = pk w f n := by
  rw [pk_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pk_lt h)]

theorem pk_div {w n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^w) (m : ℕ) :
    pk w f (n+m) / 2^(w*n) = pk w (fun i => f (n+i)) m := by
  rw [pk_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (pk_lt h),
    Nat.zero_add]

theorem land_top {x y k : ℕ} (a b : ℕ) (hx : x < 2^k) (hy : y < 2^k) :
    (x + a*2^k) &&& (y + b*2^k) = (x &&& y) + (a &&& b) * 2^k := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hxy : x &&& y < 2^k := Nat.and_lt_two_pow x hy
  have e1 : x + a*2^k = 2^k * a + x := by ring
  have e2 : y + b*2^k = 2^k * b + y := by ring
  have e3 : (x &&& y) + (a &&& b) * 2^k = 2^k * (a &&& b) + (x &&& y) := by ring
  rw [Nat.testBit_and, e1, e2, e3, Nat.testBit_two_pow_mul_add a hx j,
    Nat.testBit_two_pow_mul_add b hy j, Nat.testBit_two_pow_mul_add _ hxy j]
  split <;> simp [Nat.testBit_and]

theorem pk_land {w n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < 2^w) (hg : ∀ i < n, g i < 2^w) :
    pk w f n &&& pk w g n = pk w (fun i => f i &&& g i) n := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    simp only [pk]
    rw [land_top _ _ (pk_lt fun i hi => hf i (Nat.lt_succ_of_lt hi))
      (pk_lt fun i hi => hg i (Nat.lt_succ_of_lt hi)),
      ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) (fun i hi => hg i (Nat.lt_succ_of_lt hi))]

theorem pk_eq_zero {w n : ℕ} {g : ℕ → ℕ} (h : pk w g n = 0) : ∀ i < n, g i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [pk] at h
    obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.mp h
    have h3 : g n = 0 := by
      rcases Nat.mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h (Nat.two_pow_pos _).ne'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact ih h1 i h
    · rw [h]; exact h3

theorem bit_top {x k : ℕ} (hx : x < 2^(k+1)) (h0 : x &&& 2^k = 0) : x < 2^k := by
  by_contra hge
  have hle : 2^k ≤ x := Nat.le_of_not_lt hge
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  have hr2 : r < 2^k := by rw [pow_succ] at hx; omega
  have t1 : x.testBit k = true := by
    rw [hr, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr2]; rfl
  have t2 : (x &&& 2^k).testBit k = true := by
    rw [Nat.testBit_and, t1, Nat.testBit_two_pow_self]; rfl
  rw [h0] at t2
  simp at t2

/-- The masked test: if adding the offsets never sets the top bit of a digit,
every digit is below `2^v`. -/
theorem pk_test {v n : ℕ} {d : ℕ → ℕ} (hd : ∀ i < n, d i < 2^(v+1))
    (h : pk (v+1) d n &&& pk (v+1) (fun _ => 2^v) n = 0) : ∀ i < n, d i < 2^v := by
  rw [pk_land hd (fun _ _ => Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self v))] at h
  intro i hi
  exact bit_top (hd i hi) (pk_eq_zero h i hi)

theorem pk_ones {w : ℕ} (c : ℕ) (hc : 2^w = c+1) (n : ℕ) :
    pk w (fun _ => 1) n * c + 1 = 2^(w*n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    simp only [pk]
    have h4 : 2^(w*(n+1)) = 2^(w*n) * 2^w := by rw [← pow_add]; ring_nf
    rw [h4, hc, ← ih]
    ring

theorem pk_delta (w n : ℕ) : pk w (fun i => if i = 0 then 1 else 0) (n+1) = 1 := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    show pk w (fun i => if i = 0 then 1 else 0) (n+1) + _ = 1
    rw [ih]
    simp

theorem pk_mults {w p : ℕ} (hp : 0 < p) (c : ℕ) (hc : 2^(w*p) = c+1) (m : ℕ) :
    pk w (fun i => if p ∣ i then 1 else 0) (p*m) * c + 1 = 2^(w*(p*m)) := by
  induction m with
  | zero => simp [pk]
  | succ m ih =>
    have inner : pk w (fun i => if p ∣ p*m+i then 1 else 0) p = 1 := by
      obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      refine (pk_congr ?_).trans (pk_delta w p')
      intro i hi
      have : (p'+1) ∣ (p'+1)*m+i ↔ i = 0 := by
        rw [Nat.dvd_add_right (dvd_mul_right _ _)]
        constructor
        · intro h; exact Nat.eq_zero_of_dvd_of_lt h hi
        · rintro rfl; exact dvd_zero _
      simp only [this]
    have e : p*(m+1) = p*m+p := by ring
    rw [e, pk_split, inner]
    have h4 : 2^(w*(p*m+p)) = 2^(w*(p*m)) * 2^(w*p) := by rw [← pow_add]; ring_nf
    rw [h4, hc, ← ih]
    ring

/-! ### Kernel-side constructions -/

def powTwo (e : ℕ) : ℕ := 1 <<< e
theorem powTwo_eq (e : ℕ) : powTwo e = 2^e := Nat.one_shiftLeft e

def repN (w n : ℕ) : ℕ := (powTwo (w*n) - 1) / (powTwo w - 1)
def multN (w p n : ℕ) : ℕ := (powTwo (w*n) - 1) / (powTwo (w*p) - 1)

theorem repN_eq {w : ℕ} (hw : 0 < w) (n : ℕ) : repN w n = pk w (fun _ => 1) n := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos w).ne'
  have hc1 : 0 < c := by
    have : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
    omega
  have h := pk_ones c hc n
  unfold repN
  rw [powTwo_eq, powTwo_eq, hc, ← h]
  simp only [Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ hc1

theorem multN_eq {w p : ℕ} (hw : 0 < w) (hp : 0 < p) (m : ℕ) :
    multN w p (p*m) = pk w (fun i => if p ∣ i then 1 else 0) (p*m) := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos (w*p)).ne'
  have hc1 : 0 < c := by
    have : 1 < 2^(w*p) := Nat.one_lt_two_pow (Nat.mul_pos hw hp).ne'
    omega
  have h := pk_mults hp c hc m
  unfold multN
  rw [powTwo_eq, powTwo_eq, hc, ← h]
  simp only [Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ hc1

/-- 1 exactly when no listed number divides `i`. -/
def ind (ps : List ℕ) (i : ℕ) : ℕ := if ∀ p ∈ ps, ¬ p ∣ i then 1 else 0

theorem ind_le (ps : List ℕ) (i : ℕ) : ind ps i ≤ 1 := by
  unfold ind; split <;> omega

def patt (w M : ℕ) : List ℕ → ℕ
  | [] => repN w M
  | p :: ps => (repN w M - multN w p M) &&& patt w M ps

theorem patt_eq {w M : ℕ} (hw : 0 < w) (ps : List ℕ) (hps : ∀ p ∈ ps, 0 < p ∧ p ∣ M) :
    patt w M ps = pk w (ind ps) M := by
  have one_lt : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  induction ps with
  | nil =>
    simp only [patt]
    rw [repN_eq hw]
    exact pk_congr (fun i _ => by simp [ind])
  | cons p ps ih =>
    obtain ⟨hp0, m, rfl⟩ := hps p List.mem_cons_self
    simp only [patt]
    rw [ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)), repN_eq hw, multN_eq hw hp0,
      pk_sub (fun i _ => by split <;> omega),
      pk_land (fun i _ => by split <;> omega) (fun i _ => lt_of_le_of_lt (ind_le ps i) one_lt)]
    apply pk_congr
    intro i _
    have e1 : ind (p :: ps) i = if p ∣ i then 0 else ind ps i := by
      unfold ind
      by_cases h1 : p ∣ i <;> simp [h1]
    rw [e1]
    by_cases h1 : p ∣ i
    · simp [h1]
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (ind_le ps i) with h | h <;> simp [h1, h]

/-- Pattern on `M+E` digits; the top `E` digits repeat the bottom ones. -/
def zext (w M E : ℕ) (ps : List ℕ) : ℕ :=
  patt w M ps + (patt w M ps % powTwo (w*E)) <<< (w*M)

theorem ind_period {M : ℕ} (ps : List ℕ) (hps : ∀ p ∈ ps, p ∣ M) (a k : ℕ) :
    ind ps (a + M*k) = ind ps a := by
  unfold ind
  have : ∀ p ∈ ps, (p ∣ a + M*k ↔ p ∣ a) := fun p hp =>
    (Nat.dvd_add_left (Dvd.dvd.mul_right (hps p hp) k))
  simp only [show (∀ p ∈ ps, ¬ p ∣ a + M*k) ↔ (∀ p ∈ ps, ¬ p ∣ a) from
    forall₂_congr (fun p hp => not_congr (this p hp))]

theorem zext_eq {w M E : ℕ} (hw : 0 < w) (ps : List ℕ) (hps : ∀ p ∈ ps, 0 < p ∧ p ∣ M)
    (hE : E ≤ M) : zext w M E ps = pk w (ind ps) (M+E) := by
  have one_lt : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  have dig : ∀ n, ∀ i < n, ind ps i < 2^w := fun _ i _ => lt_of_le_of_lt (ind_le ps i) one_lt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hE
  unfold zext
  rw [patt_eq hw ps hps, powTwo_eq, pk_mod (dig E) d, Nat.shiftLeft_eq, pk_split w (ind ps) (E+d) E]
  have : pk w (fun i => ind ps (E+d+i)) E = pk w (ind ps) E :=
    pk_congr (fun i _ => by
      have := ind_period ps (fun p hp => (hps p hp).2) i 1
      rw [Nat.mul_one] at this
      rw [Nat.add_comm (E+d) i]; exact this)
  rw [this]
  ring

/-! ### Window counts by an addition chain -/

inductive Prog
  | nil
  | one
  | add (a b : Prog)

def Prog.len : Prog → ℕ
  | .nil => 0
  | .one => 1
  | .add a b => a.len + b.len

def Prog.eval (w Z : ℕ) : Prog → ℕ
  | .nil => 0
  | .one => Z
  | .add a b => a.eval w Z + (b.eval w Z >>> (w * a.len))

def cnt (I : ℕ → ℕ) (B s : ℕ) : ℕ := ∑ i ∈ range B, I (s+i)

theorem cnt_le {I : ℕ → ℕ} (hI : ∀ i, I i ≤ 1) (B s : ℕ) : cnt I B s ≤ B := by
  unfold cnt
  calc _ ≤ ∑ _i ∈ range B, 1 := sum_le_sum (fun i _ => hI _)
    _ = B := by simp

theorem cnt_add (I : ℕ → ℕ) (a b s : ℕ) : cnt I (a+b) s = cnt I a s + cnt I b (a+s) := by
  unfold cnt
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  ring

theorem pk_zero (w n : ℕ) : pk w (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pk, ih]

theorem eval_spec {w L : ℕ} {I : ℕ → ℕ} (hI : ∀ i, I i ≤ 1) {Z : ℕ} (hZ : Z = pk w I L) :
    ∀ g : Prog, g.len ≤ L → g.len < 2^w →
      g.eval w Z % 2^(w*(L - g.len)) = pk w (cnt I g.len) (L - g.len) := by
  intro g
  induction g with
  | nil =>
    intro _ _
    simp only [Prog.eval, Prog.len, Nat.zero_mod]
    exact (pk_zero w _).symm.trans (pk_congr (fun i _ => by simp [cnt]))
  | one =>
    intro h1 h2
    simp only [Prog.eval, Prog.len] at *
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    have e : 1 + d - 1 = d := by omega
    rw [e, hZ, Nat.add_comm 1 d, pk_mod (fun i _ => lt_of_le_of_lt (hI i) h2) 1]
    exact pk_congr (fun i _ => by simp [cnt])
  | add a b iha ihb =>
    intro h1 h2
    simp only [Prog.eval, Prog.len] at *
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h1
    have ea : a.len + b.len + n - a.len = n + b.len := by omega
    have eb : a.len + b.len + n - b.len = a.len + n := by omega
    have en : a.len + b.len + n - (a.len + b.len) = n := by omega
    have ha := iha (by omega) (by omega)
    have hb := ihb (by omega) (by omega)
    rw [ea] at ha
    rw [eb] at hb
    rw [en]
    have da : ∀ i < n, cnt I a.len i < 2^w := fun i _ =>
      lt_of_le_of_lt (cnt_le hI _ _) (by omega)
    have db : ∀ i < a.len, cnt I b.len i < 2^w := fun i _ =>
      lt_of_le_of_lt (cnt_le hI _ _) (by omega)
    have xa : a.eval w Z % 2^(w*n) = pk w (cnt I a.len) n := by
      rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.mul_le_mul_left w (Nat.le_add_right n b.len))),
        ha, pk_mod da]
    have xb : (b.eval w Z >>> (w*a.len)) % 2^(w*n) = pk w (fun i => cnt I b.len (a.len+i)) n := by
      rw [Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self, ← pow_add, ← Nat.mul_add, hb,
        pk_div db]
    rw [Nat.add_mod, xa, xb, pk_add]
    have : pk w (fun i => cnt I a.len i + cnt I b.len (a.len+i)) n =
        pk w (cnt I (a.len+b.len)) n := pk_congr (fun i _ => (cnt_add I _ _ i).symm)
    rw [this]
    exact Nat.mod_eq_of_lt (pk_lt (fun i _ => lt_of_le_of_lt (cnt_le hI _ _) h2))

/-! ### Soundness of the two masked tests -/

theorem ind_coprime {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime) (i : ℕ) :
    ind ps i = if Nat.Coprime i ps.prod then 1 else 0 := by
  unfold ind
  have : (∀ p ∈ ps, ¬ p ∣ i) ↔ Nat.Coprime i ps.prod := by
    rw [Nat.coprime_list_prod_right_iff]
    refine forall₂_congr (fun p hpm => ?_)
    rw [Nat.coprime_comm, (hp p hpm).coprime_iff_not_dvd]
  simp only [this]

theorem wheel_cnt {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime) (s B : ℕ) :
    wheelCount ps.prod s B = cnt (ind ps) B s := by
  unfold wheelCount cnt
  rw [card_filter]
  exact sum_congr rfl (fun i _ => (ind_coprime hp _).symm)

theorem cnt_period {ps : List ℕ} (B s : ℕ) :
    cnt (ind ps) B s = cnt (ind ps) B (s % ps.prod) := by
  unfold cnt
  apply sum_congr rfl
  intro i _
  have h := ind_period (M := ps.prod) ps (fun p hp => List.dvd_prod hp) (s % ps.prod + i)
    (s / ps.prod)
  rw [← h]
  congr 1
  have := Nat.mod_add_div s ps.prod
  omega

/-- Low `M` digits of the window sums. -/
def winLow (v : ℕ) (ps : List ℕ) (E : ℕ) (g : Prog) : ℕ :=
  g.eval (v+1) (zext (v+1) ps.prod E ps) % powTwo ((v+1)*ps.prod)

theorem winLow_eq {v E : ℕ} {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime) {g : Prog}
    (h1 : g.len ≤ E) (h2 : E ≤ ps.prod) (h3 : g.len < 2^v) :
    winLow v ps E g = pk (v+1) (cnt (ind ps) g.len) ps.prod := by
  have hps : ∀ p ∈ ps, 0 < p ∧ p ∣ ps.prod := fun p h => ⟨(hp p h).pos, List.dvd_prod h⟩
  have hlt : g.len < 2^(v+1) := by rw [pow_succ]; omega
  have hs := eval_spec (w := v+1) (L := ps.prod+E) (ind_le ps)
    (zext_eq (Nat.succ_pos v) ps hps h2) g (by omega) hlt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  have e : ps.prod + (g.len + d) - g.len = ps.prod + d := by omega
  rw [e] at hs
  unfold winLow
  rw [powTwo_eq, ← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.mul_le_mul_left (v+1)
    (Nat.le_add_right ps.prod d))), hs,
    pk_mod (fun i _ => lt_of_le_of_lt (cnt_le (ind_le ps) _ _) hlt)]

def scanMax (v : ℕ) (ps : List ℕ) (E : ℕ) (g : Prog) (B K : ℕ) : Bool :=
  Nat.beq g.len B && decide (B ≤ E ∧ E ≤ ps.prod ∧ B < 2^v ∧ K < 2^v) &&
  Nat.beq ((winLow v ps E g + (powTwo v - 1 - K) * repN (v+1) ps.prod) &&&
    (powTwo v * repN (v+1) ps.prod)) 0

def scanMin (v : ℕ) (ps : List ℕ) (E : ℕ) (g : Prog) (B k : ℕ) : Bool :=
  Nat.beq g.len B && decide (B ≤ E ∧ E ≤ ps.prod ∧ B < 2^v ∧ k ≤ B) &&
  Nat.beq (((B * repN (v+1) ps.prod - winLow v ps E g) + (powTwo v - 1 - (B - k)) *
    repN (v+1) ps.prod) &&& (powTwo v * repN (v+1) ps.prod)) 0

theorem scanMax_sound {v E B K : ℕ} {ps : List ℕ} {g : Prog} (hp : ∀ p ∈ ps, p.Prime)
    (ok : scanMax v ps E g B K = true) : ∀ s, wheelCount ps.prod s B ≤ K := by
  simp only [scanMax, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hl, h1, h2, h3, h4⟩, ht⟩ := ok
  have hl := Nat.eq_of_beq_eq_true hl
  have ht := Nat.eq_of_beq_eq_true ht
  subst hl
  have hM : 0 < ps.prod := List.prod_pos (fun p h => (hp p h).pos)
  rw [winLow_eq hp h1 h2 h3, repN_eq (Nat.succ_pos v), powTwo_eq, pk_mul, pk_mul, pk_add] at ht
  have key := pk_test (v := v) (n := ps.prod) (d := fun i => cnt (ind ps) g.len i + (2^v - 1 - K) * 1)
    (fun i _ => by
      have := cnt_le (ind_le ps) g.len i
      rw [pow_succ]; omega) (by simpa using ht)
  intro s
  rw [wheel_cnt hp, cnt_period]
  have := key (s % ps.prod) (Nat.mod_lt _ hM)
  simp only [Nat.mul_one] at this
  omega

theorem scanMin_sound {v E B k : ℕ} {ps : List ℕ} {g : Prog} (hp : ∀ p ∈ ps, p.Prime)
    (ok : scanMin v ps E g B k = true) : ∀ s, k ≤ wheelCount ps.prod s B := by
  simp only [scanMin, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hl, h1, h2, h3, h4⟩, ht⟩ := ok
  have hl := Nat.eq_of_beq_eq_true hl
  have ht := Nat.eq_of_beq_eq_true ht
  subst hl
  have hM : 0 < ps.prod := List.prod_pos (fun p h => (hp p h).pos)
  rw [winLow_eq hp h1 h2 h3, repN_eq (Nat.succ_pos v), powTwo_eq, pk_mul, pk_mul, pk_mul,
    pk_sub (fun i _ => by simpa using cnt_le (ind_le ps) g.len i), pk_add] at ht
  have key := pk_test (v := v) (n := ps.prod) (d := fun i => g.len * 1 - cnt (ind ps) g.len i + (2^v - 1 - (g.len - k)) * 1)
    (fun i _ => by
      have := cnt_le (ind_le ps) g.len i
      rw [pow_succ]; omega) (by simpa using ht)
  intro s
  rw [wheel_cnt hp, cnt_period]
  have := key (s % ps.prod) (Nat.mod_lt _ hM)
  have hc := cnt_le (ind_le ps) g.len (s % ps.prod)
  simp only [Nat.mul_one] at this
  omega

/-! ### A fixed family of addition chains -/

def small : ℕ → Prog
  | 0 => .nil
  | j+1 => .add (small j) .one

/-- `k` copies of `u` by binary doubling; `fuel` bounds the bit length of `k`. -/
def dbl (u : Prog) : ℕ → ℕ → Prog
  | 0, _ => .nil
  | f+1, k =>
    if k = 0 then .nil else
      if k % 2 = 0 then .add (dbl u f (k/2)) (dbl u f (k/2))
      else .add (.add (dbl u f (k/2)) (dbl u f (k/2))) u

/-- Chain for width `B`, in blocks of `c`. -/
def progOf (c B : ℕ) : Prog := .add (dbl (small c) 16 (B/c)) (small (B%c))

end Legendre.P2.Smooth.Wheel.PackedScan
