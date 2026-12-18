import Legendre.AdaptiveClass
import Legendre.WeightedShell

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

private def rate (s i : ℕ) : ℚ := sliceRate s i * WeightedShell.chord i

private theorem all_cost {s k : ℕ} (hk : 20000000 ≤ k) {A : Finset ℕ}
    {M : ℚ} (hM : 0 < M)
    (ha : ∀ m ∈ A, ∀ p ∈ through (2^(40*k)), ¬p ∣ m)
    (hc : ∀ t p : ℕ, t+2 ≤ s → p.Prime → p ≤ 2^(t*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤ (1+coarseFee false (s-t))*M/p)
    {i : ℕ} (hi : i+42 ≤ s) :
    (∑ p ∈ through (2^((i+40)*k)), ((A.filter (p ∣ ·)).card : ℚ)) ≤
      (∑ j ∈ range i, rate s j) * (1000001/1000000) * M := by
  let P := through (2^((i+40)*k))
  have hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^((i+40)*k) :=
    fun p h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  let W := fun p : ℕ => ((A.filter (p ∣ ·)).card : ℚ)
  have hz : ∀ p ∈ P, p ≤ 2^(40*k) → W p = 0 := by
    intro p h hu
    have hh := (hp p h).1
    have he : (A.filter (p ∣ ·)).card = 0 := card_filter_eq_zero_iff.mpr fun m hm =>
      ha m hm p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.pos,hu⟩,hh⟩)
    simp only [W,he,Nat.cast_zero]
  have hscale : 5 ≤ (1000001/1000000-1:ℚ)*k := by
    linarith only [show (20000000:ℚ) ≤ k by exact_mod_cast hk]
  have h := WeightedShell.weighted_budget (A:=1) (B:=0) (F:=sliceRate s) hscale
    zero_le_one le_rfl (by simp) hM.le hp hz
    (fun j _ => add_nonneg zero_le_one (fee_nonneg false (2*(s-(j+41)))))
    (fun j hj p h => hc (j+41) p (by omega) (hp p h).1)
  simpa only [zero_div,zero_mul,sub_zero,mul_one,one_mul,W,P,rate] using h

/-- Lower bound for r times the retained fraction of the Euler mass.
A price certificate r ≤ d · margin leaves at least M/d candidates. -/
private def margin (s i r : ℕ) : ℚ :=
  r * (1 - coarseFee true s - 1/10000) - (∑ j ∈ range i, rate s j) * (1000001/1000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prices : 3 ≤ 44 * margin 376 325 3 ∧ 2 ≤ 59 * margin 251 161 2 := by
  decide +kernel

private theorem extract {k x i s r d c : ℕ} (hr : 0 < r)
    (hi : i+42 ≤ s) (hbudget : (r:ℚ) ≤ d * margin s i r)
    (hd : 101*40*d ≤ 80*c*s) (hk : 20000000 ≤ k) (hx : 0 < x)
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
  176 ≤ w.s ∧ w.s ≤ 500 ∧ 0 < w.v ∧ (1000000+20020000*w.s)*w.v ≤ 10000000000*w.u ∧
  (20*w.s+1)*w.v ≤ 20*w.b*w.u ∧ w.b ≤ w.s+79 ∧
  w.i+42 ≤ w.s ∧ 0 < w.r ∧ w.r ≤ 3 ∧ 101*40*w.d ≤ 80*w.c*w.s ∧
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
        · apply prod_le_prod₀ (fun p _ => Nat.zero_le _)
          intro p hp
          obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
          exact (hlo p hp hd).le
        · exact prod_le_prod₀ (fun p _ => Nat.zero_le _)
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
          _ ≤ ∏ _p ∈ S, n := prod_le_prod₀ (fun _ _ => Nat.zero_le _)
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
  have h := adaptive_class_cost
  intro n hn a x q r hq hcop ha hx hw
  have ⟨hs,hcap,hv',huv,hb,hb',hi,hr,_,hd,_,_,_,hsize⟩ := hv
  obtain ⟨k,T,hk,hl,hlog,hwide,hn',hhi,ht⟩ :=
    choose_scale (by omega : 0 < w.s) hcap hv' huv hb hb' hn hw
  obtain ⟨A,hA,hroot,hchild⟩ := h k w.s n a x q r hk hs hcap hl ha hx hwide hq hcop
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
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      (w.i+40)*k+1 ≤ 1000000+w.s*k+k/1000000)).trans (hl.trans hu)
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
      x ≤ 6 * Nat.log 2 x * (goodResidue n a x q r).card := by
  refine deliver {
    s := 376, b := 405, i := 325, r := 3, d := 44, c := 6,
    u := 13, v := 14, e := 11, α := 33, β := 34 } (by decide) ?_ Qualifies ?_
  · simpa only [Nat.cast_ofNat] using prices.1
  · rintro n x m ⟨hs,hc,hl,hp,_⟩
    exact ⟨hs,hc,hl,hp⟩

/-- A shorter progression suffices for many squarefree P₃s whose
three-factor case must have at least two prime factors above x^(4/5). -/
theorem sparse_factor_P3_mod :
    ∀ n : ℕ, 10^10 ≤ Nat.log 2 n → ∀ a x q r : ℕ, 0 < q → Nat.Coprime r q →
      n^2 ≤ a → a+x*q ≤ n^2+2*n → n^11 ≤ x^14 →
      x ≤ 12 * Nat.log 2 x * (sparseResidue n a x q r).card := by
  refine deliver {
    s := 251, b := 320, i := 161, r := 2, d := 59, c := 12,
    u := 11, v := 14, e := 8, α := 4, β := 5 } (by decide) ?_ Sparse ?_
  · simpa only [Nat.cast_ofNat] using prices.2
  · rintro n x m ⟨hs,hc,hl,_,hp⟩
    exact ⟨hs,hc,hl,Nat.le_of_lt_succ hp⟩

end Legendre.Unbalanced
