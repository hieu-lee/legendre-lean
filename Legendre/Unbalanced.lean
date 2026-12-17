import Legendre.AdaptiveClass

/-!
# Large prime factors on squarefree P₃ labels

Count the small prime places of a label, with the same coefficient for
each place. The cost in each logarithmic band uses the exact quotient
precision there. A trapezoid bound for reciprocal mass follows from the
joint factorial charge in `FactorShell`. Two cutoffs yield a large prime
divisor, or tighter control over the two largest primes of any triple.
-/

namespace Legendre.Unbalanced
open Finset Rough LinearSieve

/-- Summing the log-mass bound up to each intermediate exponent. -/
private theorem moment {l b : ℕ} (hlb : l ≤ b) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2^l < p) :
    (∑ p ∈ P, ((b - Nat.log 2 p : ℕ) : ℚ) * ((Nat.log 2 p : ℚ) / p)) ≤
      ((b:ℚ)-l) * ((b:ℚ)-l+5) / 2 := by
  induction b, hlb using Nat.le_induction with
  | base =>
    have hz : (∑ p ∈ P, ((l - Nat.log 2 p : ℕ) : ℚ) * ((Nat.log 2 p : ℚ) / p)) = 0 := by
      refine sum_eq_zero fun p h => ?_
      have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (hp p h).2.le
      simp only [Nat.sub_eq_zero_of_le hl,Nat.cast_zero,zero_mul]
    rw [hz,sub_self,zero_mul,zero_div]
  | succ b hb ih =>
    have hstep : (∑ p ∈ P, ((b+1 - Nat.log 2 p : ℕ) : ℚ) * ((Nat.log 2 p : ℚ) / p)) =
        (∑ p ∈ P, ((b - Nat.log 2 p : ℕ) : ℚ) * ((Nat.log 2 p : ℚ) / p)) +
          ∑ p ∈ P.filter (fun p => Nat.log 2 p ≤ b), (Nat.log 2 p : ℚ) / p := by
      rw [sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      split
      · rename_i h
        rw [show b+1-Nat.log 2 p = (b-Nat.log 2 p)+1 by omega,Nat.cast_add_one,add_mul,one_mul]
      · simp only [Nat.sub_eq_zero_of_le (by omega : b+1 ≤ Nat.log 2 p),
          Nat.sub_eq_zero_of_le (by omega : b ≤ Nat.log 2 p),Nat.cast_zero,zero_mul,add_zero]
    have hsub : ∀ p ∈ P.filter (fun p => Nat.log 2 p ≤ b),
        p.Prime ∧ 2^l < p ∧ p ≤ 2^(b+1) := by
      intro p h
      obtain ⟨hP,hb⟩ := mem_filter.mp h
      exact ⟨(hp p hP).1,(hp p hP).2,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le.trans
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hb))⟩
    rw [hstep]
    refine (add_le_add ih (FactorShell.log_mass (by omega : l ≤ b+1) hsub)).trans ?_
    push_cast
    linarith

/-- On [L,U], the chord majorizes the reciprocal: L U ≤ (L+U−t)t.
Apply it to each prime with t equal to its integral binary logarithm. -/
private theorem trapezoid {l b : ℕ} (hlb : l ≤ b) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2^l < p ∧ p ≤ 2^b) :
    (l:ℚ)*b*(∑ p ∈ P, 1/(p:ℚ)) ≤
      l*((b:ℚ)-l+2) + ((b:ℚ)-l)*((b:ℚ)-l+5)/2 := by
  have hm : (∑ p ∈ P, (Nat.log 2 p : ℚ) / p) ≤ (b:ℚ)-l+2 := by
    linarith only [FactorShell.log_mass hlb hp]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
    (moment hlb (P := P) (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p h
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (hp p h).2.1.le
  have hb : Nat.log 2 p ≤ b := by
    exact (Nat.log_mono_right (hp p h).2.2).trans_eq (Nat.log_pow (by decide) _)
  rw [Nat.cast_sub hb,mul_div_assoc',mul_div_assoc',mul_div_assoc',← add_div,mul_one]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hlo : (l:ℚ) ≤ Nat.log 2 p := by exact_mod_cast hl
  have hhi : (Nat.log 2 p:ℚ) ≤ b := by exact_mod_cast hb
  linarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

private def chord (i : ℕ) : ℚ := (2*(i:ℚ)+81)/(2*((i:ℚ)+40)*((i:ℚ)+41))

private theorem band_mass {i k : ℕ} (hk : 20000000 ≤ k) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2^((i+40)*k) < p ∧ p ≤ 2^((i+41)*k)) :
    (∑ p ∈ P, 1/(p:ℚ)) ≤ chord i * (1000001/1000000) := by
  have hk' : (20000000:ℚ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℚ) < k := by linarith
  have he := trapezoid (Nat.mul_le_mul_right _ (by omega : i+40 ≤ i+41)) hp
  push_cast at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((i:ℚ)+40)*k*(((i:ℚ)+41)*k))
  refine he.trans ?_
  have hround : (4*(i:ℚ)+165) ≤ (2*(i:ℚ)+81)*k/1000000 := by
    nlinarith only [hk',mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg i),
      Nat.cast_nonneg (α := ℚ) i]
  have hchord : ((i:ℚ)+40)*k*(((i:ℚ)+41)*k)*chord i = (2*(i:ℚ)+81)*k^2/2 := by
    unfold chord
    field_simp
  rw [← mul_assoc _ (chord i),hchord]
  linarith only [mul_le_mul_of_nonneg_right hround hk0.le]

private def rate (s i : ℕ) : ℚ := (1 + coarseFee false (s-(i+41))) * chord i

private theorem all_cost {s k : ℕ} (hk : 20000000 ≤ k) {A : Finset ℕ}
    {M : ℚ} (hM : 0 < M)
    (ha : ∀ m ∈ A, ∀ p ∈ through (2^(40*k)), ¬p ∣ m)
    (hc : ∀ t p : ℕ, t+2 ≤ s → p.Prime → p ≤ 2^(t*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤ (1+coarseFee false (s-t))*M/p)
    {i : ℕ} (hi : i+42 ≤ s) :
    (∑ p ∈ through (2^((i+40)*k)), ((A.filter (p ∣ ·)).card : ℚ)) ≤
      (∑ j ∈ range i, rate s j) * (1000001/1000000) * M := by
  induction i with
  | zero =>
    simp only [zero_add,range_zero,sum_empty,zero_mul]
    refine le_of_eq (sum_eq_zero fun p h => ?_)
    have hz : (A.filter (p ∣ ·)).card = 0 :=
      card_filter_eq_zero_iff.mpr fun m hm => ha m hm p h
    rw [hz,Nat.cast_zero]
  | succ i ih =>
    have hsub : through (2^((i+40)*k)) ⊆ through (2^((i+1+40)*k)) := by
      intro p h
      obtain ⟨hl,hp⟩ := mem_filter.mp h
      have hu := (mem_Ioc.mp hl).2.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.mul_le_mul_right k (by omega : i+40 ≤ i+1+40)))
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hu⟩,hp⟩
    rw [← sum_sdiff hsub,sum_range_succ,add_comm]
    conv_rhs => rw [add_mul,add_mul]
    refine add_le_add (ih (by omega)) ?_
    let P := through (2^((i+1+40)*k)) \ through (2^((i+40)*k))
    have hp : ∀ p ∈ P, p.Prime ∧ 2^((i+40)*k) < p ∧ p ≤ 2^((i+41)*k) := by
      intro p h
      obtain ⟨hh,hno⟩ := mem_sdiff.mp h
      obtain ⟨hI,hp⟩ := mem_filter.mp hh
      refine ⟨hp,?_,(mem_Ioc.mp hI).2⟩
      exact lt_of_not_ge fun hu => hno (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hu⟩,hp⟩)
    let F := 1+coarseFee false (s-(i+41))
    have hf : 0 ≤ F := add_nonneg zero_le_one (fee_nonneg false (2*(s-(i+41))))
    calc
      _ ≤ ∑ p ∈ P, F*M*(1/(p:ℚ)) := by
        apply sum_le_sum
        intro p h
        rw [← mul_div_assoc,mul_one]
        exact hc (i+41) p (by omega) (hp p h).1 (hp p h).2.2
      _ ≤ F*M*(chord i*(1000001/1000000)) := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (band_mass hk hp) (mul_nonneg hf hM.le)
      _ = _ := by dsimp [rate,F]; ring

/-- Lower bound for r times the retained fraction of the Euler mass.
A price certificate r ≤ d · margin leaves at least M/d candidates. -/
private def margin (s i r : ℕ) : ℚ :=
  r * (1 - coarseFee true s - 1/10000) - (∑ j ∈ range i, rate s j) * (1000001/1000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prices : 3 ≤ 48 * margin 376 325 3 ∧ 2 ≤ 68 * margin 251 161 2 := by
  decide +kernel

private theorem extract {k x i s r d c : ℕ} (hr : 0 < r)
    (hi : i+42 ≤ s) (hbudget : (r:ℚ) ≤ d * margin s i r)
    (hd : 139*40*d ≤ 100*c*s) (hk : 20000000 ≤ k) (hx : 0 < x)
    (hlog : s*k ≤ Nat.log 2 x) {A B : Finset ℕ}
    (ha : ∀ m ∈ A, ∀ p ∈ through (2^(40*k)), ¬p ∣ m)
    (hB : ∀ m ∈ A, (m.primeFactors.filter (· ≤ 2^((i+40)*k))).card < r → m ∈ B)
    (hroot : (1 - coarseFee true s - 1/10000) * (x * density (through (2^(40*k)))) ≤ A.card)
    (hc : ∀ t p : ℕ, t+2 ≤ s → p.Prime → p ≤ 2^(t*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤
        (1+coarseFee false (s-t)) * (x * density (through (2^(40*k)))) / p) :
    x ≤ c * Nat.log 2 x * B.card := by
  let S := through (2^(40*k))
  let M := (x:ℚ) * density S
  let P := through (2^((i+40)*k))
  have hM : 0 < M := mul_pos (by exact_mod_cast hx)
    (density_pos (fun _ hp => (mem_filter.mp hp).2))
  let cost := (∑ j ∈ range i, rate s j) * (1000001/1000000)
  have htotal : (∑ m ∈ A, ((P.filter (· ∣ m)).card : ℚ)) ≤ cost*M := by
    refine le_trans (le_of_eq ?_) (all_cost hk hM ha hc hi)
    simp_rw [← sum_boole]
    exact sum_comm
  have hb : (r:ℚ)*A.card ≤ cost*M + r*B.card := by
    calc
      _ = ∑ _m ∈ A, (r:ℚ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ m ∈ A, (((P.filter (· ∣ m)).card:ℚ) + if m ∈ B then (r:ℚ) else 0) := by
        apply sum_le_sum
        intro m hm
        split
        · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
        · rename_i hnot
          rw [add_zero]
          have hsub : m.primeFactors.filter (· ≤ 2^((i+40)*k)) ⊆ P.filter (· ∣ m) := by
            intro p hp
            obtain ⟨hP,hU⟩ := mem_filter.mp hp
            obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hP
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos,hU⟩,hpr⟩,hdiv⟩
          exact_mod_cast (show r ≤ (P.filter (· ∣ m)).card from
            (le_of_not_gt (mt (hB m hm) hnot)).trans (card_le_card hsub))
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (r:ℚ)]
        refine add_le_add htotal (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        exact_mod_cast (card_le_card (show A.filter (· ∈ B) ⊆ B from
          fun _ h => (mem_filter.mp h).2))
  have hcost : M ≤ d * (B.card : ℚ) := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hr : (0:ℚ) < r)
    have h1 := mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg (α := ℚ) r)
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hb) (Nat.cast_nonneg (α := ℚ) d)
    have h3 := mul_le_mul_of_nonneg_right hbudget hM.le
    dsimp only [margin] at h3
    dsimp only [cost] at h2
    dsimp only [M,S] at h2 h3 ⊢
    linarith only [h2,h3]
  exact Mertens.count_of_cost (z:=40) (k:=k) (by omega) hlog hd hcost

/-- Binary exponents s (positions), b (window index), and 40+i (cutoff),
in units of k. We allow fewer than r charged factors, and use M/d to
obtain x/(c log₂ x). The remaining fields describe the arithmetic target. -/
private structure Plan where
  s : ℕ
  b : ℕ
  i : ℕ
  r : ℕ
  d : ℕ
  c : ℕ
  u : ℕ
  v : ℕ
  e : ℕ
  α : ℕ
  β : ℕ

private def Plan.valid (w : Plan) : Prop :=
  202 ≤ w.s ∧ w.s ≤ 500 ∧ 0 < w.v ∧ (1000000+20010000*w.s)*w.v ≤ 10000000000*w.u ∧
  (20*w.s+1)*w.v ≤ 20*w.b*w.u ∧ w.b ≤ w.s+78 ∧
  w.i+42 ≤ w.s ∧ 0 < w.r ∧ w.r ≤ 3 ∧ 139*40*w.d ≤ 100*w.c*w.s ∧
  w.b ≤ 40*w.e ∧ 2*w.b ≤ 160+w.i*(5-w.r) ∧ 0 < w.β ∧
  (20*w.s+1)*w.α ≤ 20*(w.i+40)*w.β

private instance (w : Plan) : Decidable w.valid := by
  unfold Plan.valid
  infer_instance

private def Meets (w : Plan) (n x m : ℕ) : Prop :=
  Squarefree m ∧ m.primeFactorsList.length ≤ 3 ∧ n < m.minFac ^ w.e ∧
    (∃ p ∈ m.primeFactors, x^w.α < p^w.β) ∧
    (m.primeFactors.filter (fun p => p^w.β ≤ x^w.α)).card < w.r

private theorem qualify {w : Plan} (hw : w.valid) {n x k m : ℕ}
    (hn : n < 2^(w.b*k)) (hx : x^w.α ≤ (2^((w.i+40)*k))^w.β)
    (hcut : 2^((w.i+40)*k) ≤ n) (hl : n^2 < m) (hu : m < (n+1)^2)
    (hs : Squarefree m) (ha : ∀ p ∈ through (2^(40*k)), ¬p ∣ m)
    (hc : (m.primeFactors.filter (· ≤ 2^((w.i+40)*k))).card < w.r) :
    Meets w n x m := by
  obtain ⟨_,_,_,_,_,_,_,_,hr,_,hemin,hsize,hβ,_⟩ := hw
  let S := m.primeFactors.filter (· ≤ 2^((w.i+40)*k))
  let T := m.primeFactors.filter (fun p => ¬p ≤ 2^((w.i+40)*k))
  have he : S.card + T.card = m.primeFactors.card := card_filter_add_card_filter_not _
  have hlo (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : 2^(40*k) < p := by
    exact lt_of_not_ge fun h => ha p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,h⟩,hp⟩) hd
  have prod : (∏ p ∈ S, p) * ∏ p ∈ T, p = m :=
    (prod_filter_mul_prod_filter_not m.primeFactors (· ≤ 2^((w.i+40)*k)) id).trans
      (Nat.prod_primeFactors_of_squarefree hs)
  have htot : 2^((40*S.card+(w.i+40)*T.card)*k) ≤ m := by
    calc
      _ = (2^(40*k))^S.card * (2^((w.i+40)*k))^T.card := by
        rw [← pow_mul,← pow_mul,← pow_add]; congr 1; ring
      _ ≤ (∏ p ∈ S, p) * ∏ p ∈ T, p := by
        rw [← prod_const,← prod_const]
        apply Nat.mul_le_mul
        · apply prod_le_prod (fun p _ => Nat.zero_le _)
          intro p hp
          obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
          exact (hlo p hp hd).le
        · exact prod_le_prod (fun p _ => Nat.zero_le _)
            (fun p hp => (lt_of_not_ge (mem_filter.mp hp).2).le)
      _ = m := prod
  have hmax : m < 2^(2*w.b*k) := by
    refine hu.trans_le ((Nat.pow_le_pow_left hn 2).trans_eq ?_)
    rw [← pow_mul,show w.b*k*2 = 2*w.b*k by ring]
  have hbound := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (htot.trans_lt hmax)
  have hcard : 40*S.card+(w.i+40)*T.card < 2*w.b :=
    Nat.lt_of_mul_lt_mul_right hbound
  have hS : S.card < w.r := hc
  refine ⟨hs,?_,?_,?_,?_⟩
  · rw [Nat.primeFactors,List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs)] at he
    by_contra! h
    have hh := Nat.mul_le_mul_left w.i (by omega : 5 - w.r ≤ T.card)
    rw [add_mul] at hcard
    omega
  · have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hcut
    have hm1 : 1 < m := (Nat.one_le_iff_ne_zero.mpr hn0.ne').trans_lt
      ((Nat.le_self_pow (by decide : 2 ≠ 0) n).trans_lt hl)
    have hh := hlo m.minFac (Nat.minFac_prime hm1.ne') (Nat.minFac_dvd m)
    apply hn.trans_le
    exact le_trans (b := (2^(40*k))^w.e)
      (by
        rw [← pow_mul,mul_right_comm 40]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hemin))
      (Nat.pow_le_pow_left hh.le _)
  · have hT : T.Nonempty := by
      by_contra! h
      rw [h,prod_empty,mul_one] at prod
      have hle : m ≤ n^2 := by
        calc
          _ = ∏ p ∈ S, p := prod.symm
          _ ≤ ∏ _p ∈ S, n := prod_le_prod (fun _ _ => Nat.zero_le _)
            (fun _ hp => (mem_filter.mp hp).2.trans hcut)
          _ ≤ n^2 := by
            rw [prod_const]
            exact Nat.pow_le_pow_right (lt_of_lt_of_le (by positivity) hcut) (by omega)
      exact hl.not_ge hle
    obtain ⟨p,hp⟩ := hT
    obtain ⟨hP,hgt⟩ := mem_filter.mp hp
    exact ⟨p,hP,hx.trans_lt (Nat.pow_lt_pow_left (lt_of_not_ge hgt) hβ.ne')⟩
  · refine lt_of_le_of_lt (card_le_card ?_) hS
    intro p hp
    obtain ⟨hp,hpow⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,(Nat.pow_le_pow_iff_left hβ.ne').mp (hpow.trans hx)⟩

private theorem deliver (w : Plan) (hv : w.valid) (hprice : (w.r:ℚ) ≤ w.d * margin w.s w.i w.r)
    (G : ℕ → ℕ → ℕ → Prop) [∀ n x m, Decidable (G n x m)]
    (hG : ∀ n x m, Meets w n x m → G n x m) :
    ∀ n : ℕ, 10^10 ≤ Nat.log 2 n → ∀ a x q r : ℕ, 0 < q → Nat.Coprime r q →
      n^2 ≤ a → a+x*q ≤ n^2+2*n → n^w.u ≤ x^w.v →
      x ≤ w.c * Nat.log 2 x *
        ((Ioc a (a+x*q)).filter (fun m => G n x m ∧ m ≡ r [MOD q])).card := by
  have h := adaptive_class_cost 1000000 (by decide)
  intro n hn a x q r hq hcop ha hx hw
  have ⟨hs,hcap,hv',huv,hb,hb',hi,hr,_,hd,_,_,_,hsize⟩ := hv
  obtain ⟨k,T,hk,hl,hlog,hwide,hn',hhi,ht⟩ :=
    choose_scale (by omega : 0 < w.s) hcap hv' huv hb hb' hn hw
  obtain ⟨A,hA,hroot,hchild⟩ := h k w.s n a x q r hk hs hl ha hx hwide hq hcop
  have hpos : 0 < x := lt_of_lt_of_le (by positivity) hl
  have hpow : x^w.α ≤ (2^((w.i+40)*k))^w.β := by
    refine (Nat.pow_le_pow_left hhi.le _).trans ?_
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 20)
    linarith only [Nat.mul_le_mul_right w.α ht, Nat.mul_le_mul_right k hsize]
  have hcut : 2^((w.i+40)*k) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    have hlim := Nat.le_mul_of_pos_right x hq
    have hu : x ≤ 2*n := by omega
    rw [mul_comm 2, ← pow_succ]
    have htt := Nat.mul_le_mul_right k hi
    rw [add_mul] at htt
    have hlen : (w.i+40)*k+1 ≤ 1000000+w.s*k := by rw [add_mul]; omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hlen).trans (hl.trans hu)
  refine extract hr hi hprice hd hk hpos hlog (fun m hm => (hA m hm).2.2.2) ?_ hroot hchild
  intro m hm hc
  obtain ⟨hI,hmod,hs,hav⟩ := hA m hm
  obtain ⟨hlo,hup⟩ := mem_Ioc.mp hI
  refine mem_filter.mpr ⟨hI,hG _ _ _ (qualify hv hn' hpow hcut (ha.trans_lt hlo) ?_ hs hav hc),hmod⟩
  nlinarith only [hup,hx]

/-- The arithmetic conditions on an individual label, with no sieve parameters. -/
def Qualifies (n x m : ℕ) : Prop :=
  Squarefree m ∧ m.primeFactorsList.length ≤ 3 ∧ n < m.minFac ^ 11 ∧
    ∃ p ∈ m.primeFactors, x^33 < p^34

instance (n x m : ℕ) : Decidable (Qualifies n x m) := by
  unfold Qualifies
  infer_instance

/-- At most one distinct prime factor may lie below or at x^(4/5).
In particular, on a three-prime label at least two exceed that threshold. -/
def Sparse (n x m : ℕ) : Prop :=
  Squarefree m ∧ m.primeFactorsList.length ≤ 3 ∧ n < m.minFac ^ 8 ∧
    (m.primeFactors.filter (fun p => p^5 ≤ x^4)).card ≤ 1

instance (n x m : ℕ) : Decidable (Sparse n x m) := by
  unfold Sparse
  infer_instance

/-- Qualifying labels in the prescribed progression; `x` counts positions. -/
def goodResidue (n a x q r : ℕ) :=
  (Ioc a (a+x*q)).filter (fun m => Qualifies n x m ∧ m ≡ r [MOD q])

/-- Labels having at most one small prime factor, in the same progression. -/
def sparseResidue (n a x q r : ℕ) :=
  (Ioc a (a+x*q)).filter (fun m => Sparse n x m ∧ m ≡ r [MOD q])

/-- Every reduced progression of at least n^(13/14) positions in a large
square window contains many squarefree P₃s having a prime above x^(33/34).
In particular, x = n applies separately on either half of the window. -/
theorem large_factor_P3_mod :
    ∀ n : ℕ, 10^10 ≤ Nat.log 2 n → ∀ a x q r : ℕ, 0 < q → Nat.Coprime r q →
      n^2 ≤ a → a+x*q ≤ n^2+2*n → n^13 ≤ x^14 →
      x ≤ 8 * Nat.log 2 x * (goodResidue n a x q r).card := by
  refine deliver {
    s := 376, b := 405, i := 325, r := 3, d := 48, c := 8,
    u := 13, v := 14, e := 11, α := 33, β := 34 } (by decide) ?_ Qualifies ?_
  · simpa only [Nat.cast_ofNat] using prices.1
  · rintro n x m ⟨hs,hc,hl,hp,_⟩
    exact ⟨hs,hc,hl,hp⟩

/-- A shorter progression suffices for many squarefree P₃s whose
three-factor case must have at least two prime factors above x^(4/5). -/
theorem sparse_factor_P3_mod :
    ∀ n : ℕ, 10^10 ≤ Nat.log 2 n → ∀ a x q r : ℕ, 0 < q → Nat.Coprime r q →
      n^2 ≤ a → a+x*q ≤ n^2+2*n → n^11 ≤ x^14 →
      x ≤ 16 * Nat.log 2 x * (sparseResidue n a x q r).card := by
  refine deliver {
    s := 251, b := 320, i := 161, r := 2, d := 68, c := 16,
    u := 11, v := 14, e := 8, α := 4, β := 5 } (by decide) ?_ Sparse ?_
  · simpa only [Nat.cast_ofNat] using prices.2
  · rintro n x m ⟨hs,hc,hl,_,hp⟩
    exact ⟨hs,hc,hl,Nat.le_of_lt_succ hp⟩

end Legendre.Unbalanced
