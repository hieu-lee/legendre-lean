import Legendre.Covariance

/-!
# Multiplicative translates of a balanced square-window mask

The mask is constant on each square row and has bounded partial sums on
the row indices. Averaging at the larger multiplier first yields decay in
the square root of the ratio of the two multipliers. All estimates are
finite and hold uniformly in the sign pattern of the rows.
-/

open Finset
namespace Legendre.Oscillation

/-- A uniformly bounded row mask. -/
structure Bounded (w : ℕ → ℚ) (K : ℚ) : Prop where
  nonneg : 0 ≤ K
  bounded : ∀ n, |w n| ≤ K

/-- A mask balanced on the square indices, not on all integers. -/
structure Balanced (w : ℕ → ℚ) (K : ℚ) : Prop extends Bounded w K where
  prefix_bound : ∀ N, |∑ n ∈ range N, w n| ≤ K

/-- Shift the partial-sum bound onto a multiplier of controlled variation. -/
theorem abel {N : ℕ} (a f v : ℕ → ℚ) {A B : ℚ}
    (hA : 0 ≤ A) (ha : ∀ i ≤ N, |∑ j ∈ range i, a j| ≤ A)
    (hf : |f N| ≤ B) (hv : ∀ i < N, |f (i+1) - f i| ≤ v (i+1) - v i) :
    |∑ i ∈ range N, a i * f i| ≤ A * (B + (v N - v 0)) := by
  let S (i : ℕ) := ∑ j ∈ range i, a j
  have he : (∑ i ∈ range N, a i * f i) =
      S N * f N - ∑ i ∈ range N, S (i+1) * (f (i+1) - f i) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    calc
      _ = ∑ i ∈ range N, (S (i+1)*f (i+1) - S i * f i) := by
        refine sum_congr rfl fun i _ => ?_
        rw [show S (i+1) = S i + a i from sum_range_succ a i]
        ring
      _ = _ := by rw [sum_range_sub (fun i => S i * f i)]; simp [S]
  rw [he,mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (ha N le_rfl) hf (abs_nonneg _) hA
  · rw [← sum_range_sub v N, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    exact mul_le_mul (ha (i+1) (mem_range.mp hi)) (hv i (mem_range.mp hi)) (abs_nonneg _) hA

/-- Row mask evaluated on labels, with the square assigned to the next row. -/
def label (w : ℕ → ℚ) (m : ℕ) := w m.sqrt

theorem label_row {n m : ℕ} (w : ℕ → ℚ) (hm : m ∈ Ico (n^2) ((n+1)^2)) :
    label w m = w n := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hm
  have hs : n ≤ m.sqrt := (Nat.sqrt_eq n).symm.le.trans (Nat.sqrt_le_sqrt (by simpa [sq] using hl))
  have hs' : m.sqrt < n+1 := Nat.sqrt_lt.mpr (by simpa [sq] using hu)
  exact congrArg w (show m.sqrt = n by omega)

theorem complete_rows {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    (∑ m ∈ range (N^2), f m) =
      ∑ n ∈ range N, ∑ m ∈ Ico (n^2) ((n+1)^2), f m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,← ih,sum_range_add_sum_Ico f (Nat.pow_le_pow_left (by omega) _)]

private lemma label_complete {w : ℕ → ℚ} {K : ℚ} (hw : Balanced w K) (N : ℕ) :
    |∑ m ∈ range (N^2), label w m| ≤ K * (4*N+1) := by
  have he : (∑ m ∈ range (N^2), label w m) = ∑ n ∈ range N, w n * (2*n+1 : ℚ) := by
    rw [complete_rows]
    refine sum_congr rfl fun n _ => ?_
    have hc : (n+1)^2 - n^2 = 2*n+1 := by rw [show (n+1)^2 = n^2+(2*n+1) by ring]; omega
    rw [sum_congr rfl (fun m (hm : m ∈ Ico (n^2) ((n+1)^2)) => label_row w hm),
      sum_const,Nat.card_Ico,hc,nsmul_eq_mul]
    push_cast
    ring
  rw [he]
  refine (abel w (fun n => 2*n+1) (fun n => 2*n+1) hw.nonneg
    (N := N) (fun n _ => hw.prefix_bound n)
    (abs_of_nonneg (by positivity) : |2*(N:ℚ)+1| = 2*N+1).le ?_).trans_eq ?_
  · intro i _
    push_cast
    rw [abs_of_nonneg (by linarith : 0 ≤ 2*((i:ℚ)+1)+1-(2*i+1))]
  · push_cast
    ring

theorem label_partial {w : ℕ → ℚ} {K : ℚ} (hw : Balanced w K) (M : ℕ) :
    |∑ m ∈ range M, label w m| ≤ K * (6*M.sqrt+1) := by
  have hm := Nat.sqrt_le' M
  rw [← sum_range_add_sum_Ico _ hm]
  have hh : |∑ m ∈ Ico (M.sqrt^2) M, label w m| ≤ ∑ _ ∈ Ico (M.sqrt^2) M, K :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => hw.bounded m.sqrt)
  refine (abs_add_le _ _).trans ((add_le_add (label_complete hw _) hh).trans ?_)
  · rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
    have hc : M - M.sqrt^2 ≤ 2*M.sqrt := by
      have hh := Nat.lt_succ_sqrt M
      rw [show M.sqrt.succ * M.sqrt.succ = M.sqrt^2+2*M.sqrt+1 by simp only [Nat.succ_eq_add_one]; ring] at hh
      omega
    have hh : ((M - M.sqrt^2:ℕ):ℚ) ≤ 2*M.sqrt := by exact_mod_cast hc
    linarith only [mul_le_mul_of_nonneg_right hh hw.nonneg]

theorem variation {w : ℕ → ℚ} {K : ℚ} (hw : Bounded w K) {a b : ℕ} (h : a ≤ b) :
    |label w b - label w a| ≤ 2*K*((b.sqrt:ℚ)-a.sqrt) := by
  rcases (Nat.sqrt_le_sqrt h).eq_or_lt with he|hl
  · simp [label,he]
  calc
    _ ≤ K + K := (abs_sub _ _).trans (add_le_add (hw.bounded _) (hw.bounded _))
    _ ≤ _ := by
      have hm : (a.sqrt : ℚ) + 1 ≤ b.sqrt := by exact_mod_cast hl
      linarith only [mul_le_mul_of_nonneg_left hm hw.nonneg]

private def smooth (w : ℕ → ℚ) (p q : ℕ) : ℚ :=
  (∑ i ∈ range p, label w (p*q+i)) / p

private lemma smooth_sum (w : ℕ → ℚ) (p N : ℕ) :
    (∑ q ∈ range N, smooth w p q) = (∑ m ∈ range (p*N), label w m) / p := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.mul_succ,sum_range_add,add_div]
    rfl

private lemma smooth_error {w : ℕ → ℚ} {K : ℚ} (hw : Bounded w K) {p : ℕ} (hp : 0 < p) (q : ℕ) :
    |label w (p*(q+1)) - smooth w p q| ≤
      2*K*(((p*(q+1)).sqrt:ℚ) - (p*q).sqrt) := by
  have hp' : (0:ℚ) < p := by exact_mod_cast hp
  have eq : label w (p*(q+1)) - smooth w p q =
      (∑ i ∈ range p, (label w (p*(q+1)) - label w (p*q+i))) / p := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div,mul_comm (p:ℚ),
      mul_div_cancel_right₀ _ hp'.ne']
    rfl
  rw [eq,abs_div,abs_of_pos hp',div_le_iff₀ hp',mul_comm _ (p:ℚ)]
  have he (c : ℚ) : (p:ℚ)*c = ∑ _ ∈ range p, c := by rw [sum_const,card_range,nsmul_eq_mul]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hl := mem_range.mp hi
  refine (variation hw (by rw [Nat.mul_succ]; omega)).trans ?_
  have h : ((p*q).sqrt : ℚ) ≤ (p*q+i).sqrt := by
    exact_mod_cast Nat.sqrt_le_sqrt (Nat.le_add_right (p*q) i)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (mul_nonneg (by norm_num) hw.nonneg)

private lemma sqrt_cap {p P T N : ℕ} (hT : 0 < T)
    (hp : p ≤ 4*P^2) (hN : N ≤ 4*T^2+1) :
    ((p*N).sqrt:ℚ) ≤ 5*P*T := by
  have ha : p*N ≤ (5*P*T)*(5*P*T) := by
    have hc : 1 ≤ T^2 := Nat.one_le_pow _ _ hT
    calc
      _ ≤ 4*P^2*(4*T^2+1) := Nat.mul_le_mul hp hN
      _ ≤ 4*P^2*(5*T^2) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by nlinarith
  exact_mod_cast (Nat.sqrt_le_sqrt ha).trans_eq (Nat.sqrt_eq _)

private lemma smooth_bound {w : ℕ → ℚ} {K : ℚ} (hw : Balanced w K) {r R T N : ℕ}
    (hR : 0 < R) (hT : 0 < T) (hr : R^2 ≤ r) (hr' : r ≤ 4*R^2)
    (hN : N ≤ 4*T^2) :
    |∑ q ∈ range N, smooth w r q| ≤ 31*K*T/R := by
  have hr0 : (0:ℚ) < r := by exact_mod_cast (lt_of_lt_of_le (by positivity) hr)
  have hR0 : (0:ℚ) < R := by exact_mod_cast hR
  have hRT : (1:ℚ) ≤ (R:ℚ)*T := by exact_mod_cast Nat.mul_pos hR hT
  have hk := hw.nonneg
  have hr1 : (R:ℚ)^2 ≤ r := by exact_mod_cast hr
  rw [smooth_sum,abs_div,abs_of_pos hr0,div_le_div_iff₀ hr0 hR0]
  have hl := sqrt_cap hT hr' (hN.trans (by omega))
  calc
    _ ≤ K*(6*((r*N).sqrt:ℚ)+1)*R :=
      mul_le_mul_of_nonneg_right (label_partial hw _) hR0.le
    _ ≤ K*(31*(R:ℚ)*T)*R := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hk) hR0.le
    _ = 31*K*T*(R:ℚ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr1 (by positivity)

/-- A mask at an arbitrary resolution. A factor c in the partial-sum
bound is offset by factoring c out of the variation budget. Thus grouping
the rows in long constant blocks need not increase the correlation cost. -/
structure Sparse (w : ℕ → ℚ) (K : ℚ) (D : ℕ) : Prop extends Bounded w K where
  control : ∃ c : ℚ, 0 < c ∧ Balanced w (K*c) ∧ ∃ v : ℕ → ℚ,
    (∀ i, 0 ≤ v i) ∧ (∀ i, |(D:ℚ)*c*w i|+v i ≤ K*(2*i+2)) ∧
    ∀ a b, a ≤ b → |(D:ℚ)*c*w b - D*c*w a| ≤ v b - v a

/-- A balanced mask with total absolute weight at most K/D per row
on every prefix. The transport construction will take K = 2. -/
structure Narrow (w : ℕ → ℚ) (K : ℚ) (D : ℕ) : Prop extends Balanced w K where
  mass : ∀ N : ℕ, (D:ℚ) * (∑ i ∈ range N, |w i|) ≤ K * N

private def envelope (w : ℕ → ℚ) (D N : ℕ) : ℚ :=
  (D:ℚ) * ((∑ i ∈ range N, |w i|) + ∑ i ∈ range (N+1), |w i|)

private lemma envelope_nonneg (w : ℕ → ℚ) (D N : ℕ) : 0 ≤ envelope w D N :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun _ _ => abs_nonneg _))

private lemma envelope_delta {a b : ℕ} (w : ℕ → ℚ) (D : ℕ) (h : a ≤ b) :
    |(D:ℚ)*w b - D*w a| ≤ envelope w D b - envelope w D a := by
  rcases h.eq_or_lt with he|hl
  · simp [he]
  have h₁ : ∑ i ∈ range (a+1), |w i| ≤ ∑ i ∈ range b, |w i| :=
    sum_le_sum_of_subset_of_nonneg (range_mono hl) fun _ _ _ => abs_nonneg _
  unfold envelope
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) D),← mul_sub]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (Nat.cast_nonneg _)
  rw [sum_range_succ] at h₁
  rw [sum_range_succ _ b,sum_range_succ _ a]
  linarith only [h₁]

theorem Narrow.sparse {w : ℕ → ℚ} {K : ℚ} {D : ℕ} (hw : Narrow w K D) :
    Sparse w K D := by
  refine ⟨hw.toBounded,1,by norm_num,by simpa using hw.toBalanced,
    envelope w D,envelope_nonneg _ _,?_,?_⟩
  · intro i
    rw [mul_one,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) D)]
    have hh := hw.mass (i+1)
    rw [sum_range_succ] at hh
    unfold envelope
    rw [sum_range_succ]
    push_cast at hh
    linarith only [hh]
  · intro a b hab
    simpa using envelope_delta w D hab

private lemma main_bound {w : ℕ → ℚ} {K : ℚ} {D : ℕ} (hw : Sparse w K D)
    {p r P R T N : ℕ}
    (hP : 0 < P) (hR : 0 < R) (hT : 0 < T) (hp : p ≤ 4*P^2)
    (hr : R^2 ≤ r) (hr' : r ≤ 4*R^2) (hN : N ≤ 4*T^2) :
    (D:ℚ) * |∑ q ∈ range N, smooth w r q * label w (p*(q+1))| ≤
      372*K^2*T^2*(P:ℚ)/R := by
  obtain ⟨c,hc,hb,v,hv₀,hv₁,hv₂⟩ := hw.control
  let V (q : ℕ) := v (p*(q+1)).sqrt
  have hk := hw.nonneg
  have hv (q : ℕ) (_ : q < N) : |(D:ℚ)*c*label w (p*(q+1+1)) - D*c*label w (p*(q+1))| ≤
      V (q+1) - V q := hv₂ _ _ (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  apply le_of_mul_le_mul_left _ hc
  have he : c * ((D:ℚ) * |∑ q ∈ range N, smooth w r q * label w (p*(q+1))|) =
      |∑ q ∈ range N, smooth w r q * (D*c*label w (p*(q+1)))| := by
    conv_lhs => rw [← mul_assoc,mul_comm c,← abs_of_nonneg
      (show (0:ℚ) ≤ D*c by positivity),← abs_mul,mul_sum]
    exact congrArg abs (sum_congr rfl fun _ _ => by ring)
  rw [he]
  refine (abel (smooth w r) (fun q => D*c*label w (p*(q+1))) V
    (by positivity) (fun i hi => smooth_bound hb hR hT hr hr' (hi.trans hN))
    le_rfl hv).trans ?_
  have hpt : (1:ℚ) ≤ (P:ℚ)*T := by exact_mod_cast Nat.mul_pos hP hT
  have hcap : |(D:ℚ)*c*label w (p*(N+1))| + (V N - V 0) ≤ 12*K*P*T := by
    have hl := sqrt_cap hT hp (show N+1 ≤ 4*T^2+1 by omega)
    rw [← add_sub_assoc]
    refine (sub_le_self _ (hv₀ _)).trans ((hv₁ _).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hpt hk,mul_le_mul_of_nonneg_left hl hk]
  calc
    _ ≤ 31*(K*c)*T/R * (12*K*P*T) := mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = _ := by ring

private lemma one_rounding {w : ℕ → ℚ} {K : ℚ} (hw : Bounded w K) {p r R T N : ℕ}
    (hT : 0 < T) (hr : 0 < r) (hr' : r ≤ 4*R^2) (hN : N ≤ 4*T^2) :
    |∑ q ∈ range N, (label w (r*(q+1))-smooth w r q)*label w (p*(q+1))| ≤
      10*K^2*R*T := by
  let v (q : ℕ) := ((r*q).sqrt:ℚ)
  have hk := hw.nonneg
  calc
    _ ≤ ∑ q ∈ range N, 2*K*(v (q+1)-v q)*K := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (smooth_error hw hr _) (hw.bounded _) (abs_nonneg _)
        ((abs_nonneg _).trans (smooth_error hw hr _))
    _ = 2*K*(v N - v 0)*K := by rw [← sum_mul,← mul_sum,sum_range_sub]
    _ ≤ 2*K*(5*R*T)*K := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hk
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans (sqrt_cap hT hr' (by omega))
    _ = _ := by ring

private lemma plain_bound {w : ℕ → ℚ} {K : ℚ} {D : ℕ} (hw : Sparse w K D) {p r P R T N : ℕ}
    (hP : 0 < P) (hR : 0 < R) (hT : 0 < T) (hp : p ≤ 4*P^2)
    (hr : R^2 ≤ r) (hr' : r ≤ 4*R^2) (hN : N ≤ 4*T^2) :
    (D:ℚ)*|∑ q ∈ range N, label w (r*(q+1)) * label w (p*(q+1))| ≤
      372*K^2*T^2*(P:ℚ)/R + 10*K^2*D*R*T := by
  have H := main_bound hw hP hR hT hp hr hr' hN
  have J := one_rounding (p := p) hw.toBounded hT (lt_of_lt_of_le (by positivity) hr) hr' hN
  have h := abs_add_le (∑ q ∈ range N, smooth w r q * label w (p*(q+1)))
    (∑ q ∈ range N, (label w (r*(q+1))-smooth w r q)*label w (p*(q+1)))
  simp_rw [sub_mul,sum_sub_distrib,add_sub_cancel] at h
  simp_rw [sub_mul,sum_sub_distrib] at J
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)).trans ?_
  rw [mul_add]
  refine add_le_add H ?_
  exact (mul_le_mul_of_nonneg_left J (Nat.cast_nonneg D)).trans_eq (by ring)

private lemma pair_change {w : ℕ → ℚ} {K : ℚ} (hw : Bounded w K) (p r q : ℕ) :
    |label w (r*(q+1+1))*label w (p*(q+1+1)) -
      label w (r*(q+1))*label w (p*(q+1))| ≤
      2*K^2*(((r*(q+1+1)).sqrt:ℚ)+(p*(q+1+1)).sqrt)
        - 2*K^2*(((r*(q+1)).sqrt:ℚ)+(p*(q+1)).sqrt) := by
  let a := label w (r*(q+1+1))
  let b := label w (p*(q+1+1))
  let c := label w (r*(q+1))
  let d := label w (p*(q+1))
  have hr := variation hw (Nat.mul_le_mul_left r (Nat.le_succ (q+1)))
  have hp := variation hw (Nat.mul_le_mul_left p (Nat.le_succ (q+1)))
  change |a*b-c*d| ≤ _
  rw [show a*b-c*d = a*(b-d) + (a-c)*d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul (show |a| ≤ K from hw.bounded _) hp (abs_nonneg _) hw.nonneg
  have h₂ := mul_le_mul hr (show |d| ≤ K from hw.bounded _) (abs_nonneg _)
    ((abs_nonneg _).trans hr)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

private lemma weighted_loss {w : ℕ → ℚ} {K : ℚ} (hw : Bounded w K)
    {V : ℕ → ℚ} {ρ E : ℚ} (hE : 0 ≤ E)
    (hV : ∀ i, |∑ q ∈ range i, (V (q+1)-ρ)| ≤ E) {p r R T N : ℕ}
    (hR : 0 < R) (hT : 0 < T) (hp : p ≤ 4*R^2) (hr : r ≤ 4*R^2) (hN : N ≤ 4*T^2) :
    |∑ q ∈ range N, (V (q+1)-ρ) * (label w (r*(q+1))*label w (p*(q+1)))| ≤
      21*K^2*E*R*T := by
  let v (q : ℕ) := 2*K^2*(((r*(q+1)).sqrt:ℚ)+(p*(q+1)).sqrt)
  have hk := hw.nonneg
  have hprod : |label w (r*(N+1))*label w (p*(N+1))| ≤ K^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (hw.bounded _) (hw.bounded _) (abs_nonneg _) hk
  refine (abel _ (fun q => label w (r*(q+1))*label w (p*(q+1))) v
    hE (fun i _ => hV i) hprod (fun q _ => pair_change hw p r q)).trans ?_
  have hcap : K^2 + (v N - v 0) ≤ 21*K^2*R*T := by
    have hl := sqrt_cap hT hp (show N+1 ≤ 4*T^2+1 by omega)
    have hu := sqrt_cap hT hr (show N+1 ≤ 4*T^2+1 by omega)
    have hrt : (1:ℚ) ≤ (R:ℚ)*T := by exact_mod_cast Nat.mul_pos hR hT
    have hpos : 0 ≤ v 0 := by unfold v; positivity
    unfold v at *
    linarith only [mul_le_mul_of_nonneg_left hrt (sq_nonneg K),
      mul_le_mul_of_nonneg_left hl (sq_nonneg K),
      mul_le_mul_of_nonneg_left hu (sq_nonneg K),hpos]
  exact (mul_le_mul_of_nonneg_left hcap hE).trans_eq (by ring)

/-- A finite large-scale correlation estimate for square masks. The two
multipliers have scales P² and R²; the sampling variable runs to 4T².
The signed weight V may be any sequence with discrepancy E from density ρ. -/
theorem correlation {w : ℕ → ℚ} {K : ℚ} {D : ℕ} (hw : Sparse w K D)
    {V : ℕ → ℚ} {ρ E : ℚ} (hρ : 0 ≤ ρ) (hE : ρ ≤ E)
    (hV : ∀ i, |∑ q ∈ range i, (V (q+1)-ρ)| ≤ E) {p r P R T : ℕ}
    (hP : 0 < P) (hPR : P ≤ R) (hT : 0 < T) (hp : p ≤ 4*P^2)
    (hr : R^2 ≤ r) (hr' : r ≤ 4*R^2) :
    (D:ℚ)*|∑ q ∈ range (4*T^2), V (q+1) * (label w (r*(q+1))*label w (p*(q+1)))| ≤
      372*K^2*ρ*T^2*(P:ℚ)/R + 31*K^2*D*E*R*T := by
  have hR := hP.trans_le hPR
  have h := weighted_loss hw.toBounded (hρ.trans hE) hV hR hT
    (hp.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hPR 2))) hr' le_rfl
  have j := plain_bound hw hP hR hT hp hr hr' le_rfl
  simp_rw [sub_mul,sum_sub_distrib,← mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left j hρ
  rw [mul_left_comm ρ] at hh
  conv_lhs at hh => rw [← abs_of_nonneg hρ,← abs_mul]
  have ht := abs_add_le
    ((∑ q ∈ range (4*T^2), V (q+1)*(label w (r*(q+1))*label w (p*(q+1)))) -
      ρ*∑ q ∈ range (4*T^2), label w (r*(q+1))*label w (p*(q+1)))
    (ρ*∑ q ∈ range (4*T^2), label w (r*(q+1))*label w (p*(q+1)))
  rw [sub_add_cancel] at ht
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg D)).trans ?_
  rw [mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)) hh).trans ?_
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right hE
    (show (0:ℚ) ≤ K^2*D*R*T by positivity)]

end Legendre.Oscillation
