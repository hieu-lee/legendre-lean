import Legendre.PrimeStrips
import Legendre.Sharp

/-!
# Comparing primes with all rough labels

The least prime factor peels off uniquely from every rough composite.
The unrestricted cofactor profile is exact after extension by zero.
On the other hand, the fundamental sieve controls the full rough count
in each row with arbitrary relative precision.
-/

open Finset
namespace Legendre.Oscillation
open Rough Density

private lemma in_cofactors {k q M : ℕ} (hq : 1 < q) (hl : 2^k < q.minFac) (hu : q ≤ M) :
    q ∈ cofactors k M := by
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq,hu⟩, fun p hp hd => ?_⟩
  obtain ⟨hh,hp'⟩ := mem_filter.mp hp
  exact hl.not_ge ((Nat.minFac_le_of_dvd hp'.two_le hd).trans (mem_Ioc.mp hh).2)

private lemma first_factor {p q : ℕ} (hp : p.Prime) (hq : 1 < q) (hle : p ≤ q.minFac) :
    (p*q).minFac = p := by
  have hn : 1 < p*q := hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hr := Nat.minFac_prime hn.ne'
  have hu := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hr.dvd_mul.mp (Nat.minFac_dvd _) with h|h
  · exact (Nat.dvd_prime hp).mp h |>.resolve_left hr.ne_one
  · exact hu.antisymm (hle.trans (Nat.minFac_le_of_dvd hr.two_le h))

private lemma composite_split (k M : ℕ) {w : ℕ → ℚ} (hz : ∀ m > M, label w m = 0) :
    (∑ m ∈ cofactors k M with ¬m.Prime, label w m / m) =
      ∑ q ∈ cofactors k M, profile w (multipliers k q) q / q := by
  let S := cofactors k M
  let B := S.sigma (fun q => multipliers k q)
  let F (z : Σ _ : ℕ, ℕ) := z.2*z.1
  let G (m : ℕ) : Σ _ : ℕ, ℕ := ⟨m/m.minFac,m.minFac⟩
  have hleft (m : ℕ) : F (G m) = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have he (z : Σ _ : ℕ, ℕ) (h : z ∈ B) :
      1 < F z ∧ ¬(F z).Prime ∧ (F z).minFac = z.2 ∧ 2^k < z.2 := by
    obtain ⟨hq,hp⟩ := mem_sigma.mp h
    obtain ⟨hl,hu⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hl
    have hq' := (cofactor_min hq).1
    exact ⟨hu.one_lt.trans_le (Nat.le_mul_of_pos_right _ (by omega)),
      Nat.not_prime_mul hu.ne_one hq'.ne',first_factor hu hq' h₂,h₁⟩
  have hright (z : Σ _ : ℕ, ℕ) (h : z ∈ B) : G (F z) = z := by
    have hh := (he z h).2.2
    have hz' : 0 < z.2 := lt_of_le_of_lt (Nat.zero_le _) hh.2
    unfold G
    rw [hh.1]
    simp [F, Nat.mul_div_cancel_left _ hz']
  have hm (m : ℕ) (h : m ∈ S.filter (fun t => ¬t.Prime)) : G m ∈ B := by
    obtain ⟨h₀,h₁⟩ := mem_filter.mp h
    obtain ⟨hn,hc,hM⟩ := cofactor_min h₀
    have hp := Nat.minFac_prime hn.ne'
    have hq : 1 < m/m.minFac := by
      have hh := Nat.minFac_sq_le_self (show 0 < m by omega) h₁
      rw [sq] at hh
      exact hp.one_lt.trans_le ((Nat.le_div_iff_mul_le hp.pos).mpr hh)
    have hle : m.minFac ≤ (m/m.minFac).minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime hq.ne').two_le
        ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd m)))
    exact mem_sigma.mpr ⟨in_cofactors hq (hc.trans_le hle) ((Nat.div_le_self _ _).trans hM),
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hc,hle⟩,hp⟩⟩
  calc
    _ = ∑ z ∈ B with F z ≤ M, label w (F z)/(F z) := by
      refine sum_nbij' G F ?_ ?_ (fun _ _ => hleft _) ?_ ?_
      · intro m h
        exact mem_filter.mpr ⟨hm m h, (hleft m).le.trans (cofactor_min (mem_filter.mp h).1).2.2⟩
      · intro z h
        obtain ⟨h₀,h₁⟩ := mem_filter.mp h
        obtain ⟨hl,hn,hp,hk⟩ := he z h₀
        exact mem_filter.mpr ⟨in_cofactors hl (hp.symm ▸ hk) h₁,hn⟩
      · exact fun z h => hright z (mem_filter.mp h).1
      · intro m _
        rw [hleft]
    _ = ∑ z ∈ B, label w (F z)/(F z) := by
      refine sum_subset (filter_subset _ _) fun z h₀ h₁ => ?_
      have ht : M < F z := lt_of_not_ge (fun h => h₁ (mem_filter.mpr ⟨h₀,h⟩))
      rw [hz _ ht,zero_div]
    _ = _ := by
      unfold B F S
      rw [sum_sigma]
      refine sum_congr rfl fun q _ => ?_
      unfold profile
      simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,sum_mul]
      exact sum_congr rfl fun p _ => by ring

/-- Prime and rough sums differ exactly by a triangular cofactor sum. -/
private theorem rough_split (k M : ℕ) {w : ℕ → ℚ} (hz : ∀ m > M, label w m = 0) :
    (∑ m ∈ cofactors k M, label w m / m) =
      (∑ p ∈ Ioc (2^k) M with p.Prime, label w p / p) +
      ∑ q ∈ cofactors k M, profile w (multipliers k q) q / q := by
  have hs : (cofactors k M).filter Nat.Prime = (Ioc (2^k) M).filter Nat.Prime := by
    ext p
    rw [mem_filter,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨hh,hp⟩
      obtain ⟨_,hl,hu⟩ := cofactor_min hh
      exact ⟨⟨by rwa [hp.minFac_eq] at hl,hu⟩,hp⟩
    · rintro ⟨⟨hl,hu⟩,hp⟩
      exact ⟨in_cofactors hp.one_lt (by rwa [hp.minFac_eq]) hu,hp⟩
  rw [← hs,← composite_split k M hz,sum_filter_add_sum_filter_not]

/-- The mask vanishes outside a contiguous strip of square rows. -/
def Supported (w : ℕ → ℚ) (X Y : ℕ) := ∀ n ∉ Ico X Y, w n = 0

theorem Supported.high {w : ℕ → ℚ} {X Y : ℕ} (h : Supported w X Y) {m : ℕ}
    (hm : Y^2 ≤ m) : label w m = 0 :=
  h _ (fun h' => (Nat.le_sqrt'.mpr hm).not_gt (mem_Ico.mp h').2)

theorem by_rows {w : ℕ → ℚ} {X Y : ℕ} (h : Supported w X Y)
    (F : Finset ℕ) :
    (∑ m ∈ F, label w m/m) =
      ∑ n ∈ Ico X Y, w n * (∑ m ∈ Ico (n^2) ((n+1)^2) with m ∈ F, 1/(m:ℚ)) := by
  let f (m : ℕ) := if m ∈ F then label w m/m else 0
  have he : (∑ m ∈ F, label w m/m) = ∑ m ∈ range (Y^2), f m := by
    unfold f
    rw [← sum_filter]
    symm
    refine sum_subset (fun m hm => (mem_filter.mp hm).2) fun m hm h₁ => ?_
    have h₂ : Y^2 ≤ m := le_of_not_gt fun h' => h₁ (mem_filter.mpr ⟨mem_range.mpr h',hm⟩)
    rw [h.high h₂,zero_div]
  rw [he,complete_rows]
  symm
  refine sum_subset_zero_on_sdiff (fun n hn => mem_range.mpr (mem_Ico.mp hn).2) ?_ ?_
  · intro n hn
    have hh := h n (mem_sdiff.mp hn).2
    refine sum_eq_zero fun m hm => ?_
    simp [f,label_row w hm,hh]
  · intro n _
    rw [sum_filter,mul_sum]
    refine sum_congr rfl fun m hm => ?_
    simp only [f,label_row w hm,mul_ite,mul_zero,mul_one_div]

private lemma sieve_primes (k : ℕ) (p : ℕ) (hp : p ∈ through (2^k)) :
    p.Prime ∧ p ≤ 2^k := ⟨(mem_filter.mp hp).2,(mem_Ioc.mp (mem_filter.mp hp).1).2⟩

private lemma rho_bound {k : ℕ} (hk : 1000000 ≤ k) :
    (k:ℚ) * density (through (2^k)) ≤ 6 := by
  let x := 2^(k*(9+1))
  let S := through (2^k)
  let d := density S
  let c : ℚ := (sift S 0 (0+x)).card
  have hx : 2^k ≤ x := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : (k:ℚ)*c ≤ 289/100*(x:ℚ) :=
    sifted_upper 0 hk hx (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by positivity))
  have hl : 2^1 * |c - (x:ℚ)*d| ≤ x*d :=
    Sharp.sift_dyadic (by omega : 0 < k) 1 0 x le_rfl S (sieve_primes k)
  have hh : (x:ℚ)*d ≤ 2*c := by
    linarith only [hl,neg_le_abs (c-(x:ℚ)*d)]
  have he : 0 < (x:ℚ) := by unfold x; positivity
  apply le_of_mul_le_mul_left _ he
  change (x:ℚ)*(k*d) ≤ x*6
  linarith only [hc,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k),he]

private def survivors (k n : ℕ) :=
  sift (through (2^k)) (n^2-1) (n^2-1+(2*n+1))

private lemma survivor_range {k n m : ℕ} (hn : 0 < n) :
    m ∈ survivors k n ↔ m ∈ Ico (n^2) ((n+1)^2) ∧ ∀ p ∈ through (2^k), ¬p ∣ m := by
  rw [survivors,sift,mem_filter,mem_Ioc,mem_Ico,show (n+1)^2 = n^2+2*n+1 by ring]
  have h₀ : 0 < n^2 := by positivity
  have hh : n^2-1+1 = n^2 := Nat.sub_add_cancel h₀
  exact and_congr_left (fun _ => by omega)

private lemma row_round {k n : ℕ} (hn : 0 < n) :
    |(n:ℚ)^2 * size (survivors k n) - (survivors k n).card| ≤ 6 := by
  let S := survivors k n
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  have he : |(n:ℚ)^2 * size S - S.card| =
      |∑ m ∈ S, ((n:ℚ)^2 * (1/m) - 1)| := by
    rw [size,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
  change |(n:ℚ)^2 * size S - S.card| ≤ 6
  rw [he]
  have hcard : S.card ≤ 3*n := by
    have hh := card_le_card (show S ⊆ Ico (n^2) ((n+1)^2) from
      fun _ h => ((survivor_range hn).mp h).1)
    rw [Nat.card_Ico,show (n+1)^2 = n^2+2*n+1 by ring] at hh
    omega
  calc
    _ ≤ ∑ _ ∈ S, (2:ℚ)/n := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
      obtain ⟨hl,hu⟩ := mem_Ico.mp ((survivor_range hn).mp hm).1
      have hl' : (n:ℚ)^2 ≤ m := by exact_mod_cast hl
      have hu' : (m:ℚ) ≤ (n:ℚ)^2+2*n := by
        rw [show (n+1)^2 = n^2+2*n+1 by ring] at hu
        exact_mod_cast (show m ≤ n^2+2*n by omega)
      have hm' : (0:ℚ) < m := lt_of_lt_of_le (by positivity) hl'
      rw [mul_one_div,abs_of_nonpos (sub_nonpos.mpr (div_le_one_of_le₀ hl' hm'.le))]
      field_simp
      nlinarith only [hl',mul_le_mul_of_nonneg_right hu' hn'.le]
    _ ≤ 6 := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hn']
      have hc : (S.card:ℚ) ≤ 3*n := by exact_mod_cast hcard
      linarith

private lemma row_cost {n k s : ℕ} (hn : 0 < n) (hk : 1000000 ≤ k)
    (hx : 2^(k*(9+s)) ≤ n) (hy : k*2^s ≤ n) :
    |size (survivors k n) - 2*density (through (2^k))/n| ≤
      30 / ((k:ℚ)*2^s) * (1/n) := by
  let d := density (through (2^k))
  let C : ℚ := (survivors k n).card
  let S := size (survivors k n)
  have he : (2:ℚ)^s * |C - (2*n+1)*d| ≤ (2*n+1)*d := by
    have hh := Sharp.sift_dyadic (by omega : 0 < k) s (n^2-1) (2*n+1) (by omega)
      (through (2^k)) (sieve_primes k)
    push_cast at hh
    exact hh
  have hk' : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hn' : (1:ℚ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℚ) < n := by linarith
  have hp' : (0:ℚ) < k := by linarith
  have hd : 0 < d := density_pos (fun p h => (sieve_primes k p h).1)
  have hd' : (k:ℚ)*d ≤ 6 := rho_bound hk
  have hd'' : d ≤ 6 := by linarith only [hd',mul_le_mul_of_nonneg_right hk' hd.le]
  have hb : (k:ℚ)*2^s ≤ n := by exact_mod_cast hy
  have hc : (k:ℚ)*2^s*|C - (2*n+1)*d| ≤ 18*n := by
    have hh := mul_le_mul_of_nonneg_left he hp'.le
    linarith only [hh,mul_le_mul_of_nonneg_left hd'
      (show (0:ℚ) ≤ 2*n+1 by positivity),hn']
  have hr : |(n:ℚ)^2*S-C| ≤ 6 := row_round hn
  have ha : (k:ℚ)*2^s*|(n:ℚ)^2*S-2*d*n| ≤ 30*n := by
    have ht : |(n:ℚ)^2*S-2*d*n| ≤ 12+|C - (2*n+1)*d| := by
      rw [show (n:ℚ)^2*S-2*d*n = ((n:ℚ)^2*S-C)+(C - (2*n+1)*d)+d by ring]
      refine (abs_add_le _ d).trans ((add_le_add (abs_add_le _ _) (abs_of_pos hd).le).trans ?_)
      linarith only [hr,hd'']
    linarith only [mul_le_mul_of_nonneg_left ht (show (0:ℚ) ≤ k*2^s by positivity),hb,hc]
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < k*2^s*n^2 by positivity)
  change (k:ℚ)*2^s*n^2*|S - 2*d/n| ≤ _
  rw [mul_assoc ((k:ℚ)*2^s),← abs_of_nonneg (sq_nonneg (n:ℚ)),← abs_mul]
  rw [show (n:ℚ)^2*(S-2*d/n) = n^2*S-2*d*n by field_simp,
    abs_of_nonneg (sq_nonneg (n:ℚ))]
  exact ha.trans_eq (by field_simp)

/-- Each complete dyadic shell contributes at most one. -/
private theorem row_harmonic (t : ℕ) :
    (∑ n ∈ Ico ((2:ℕ)^t) (2^(2*t)), 1/(n:ℚ)) ≤ t := by
  suffices hh : ∀ j : ℕ, (∑ n ∈ Ico ((2:ℕ)^t) (2^(t+j)), 1/(n:ℚ)) ≤ j by
    simpa [two_mul] using hh t
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    let a := (2:ℕ)^(t+j)
    have ha : 0 < (a:ℚ) := by unfold a; positivity
    have hu : (∑ n ∈ Ico a (a*2),1/(n:ℚ)) ≤ 1 := by
      calc
        _ ≤ ∑ _ ∈ Ico a (a*2), 1/(a:ℚ) := by
          refine sum_le_sum fun n hn => ?_
          exact one_div_le_one_div_of_le ha (by exact_mod_cast (mem_Ico.mp hn).1)
        _ = _ := by
          rw [sum_const,Nat.card_Ico,show a*2-a = a by omega,nsmul_eq_mul,mul_one_div,
            div_self ha.ne']
    rw [← Nat.add_assoc,← sum_Ico_consecutive _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_add_right t j)) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ (t+j))),
      pow_succ 2 (t+j),Nat.cast_succ]
    exact add_le_add ih hu

private lemma row_main {w : ℕ → ℚ} {K : ℚ} {X Y : ℕ}
    (hw : Balanced w K) (hs : Supported w X Y) (hX : 0 < X) :
    |∑ n ∈ Ico X Y, w n * (1/(n:ℚ))| ≤ K * (1/X) := by
  let f (n : ℕ) : ℚ := 1/(max X n : ℕ)
  have he : (∑ n ∈ Ico X Y, w n * (1/(n:ℚ))) = ∑ n ∈ range Y, w n*f n := by
    refine sum_subset_zero_on_sdiff (fun n hn => mem_range.mpr (mem_Ico.mp hn).2) ?_ ?_
    · intro n hn
      rw [hs n (mem_sdiff.mp hn).2,zero_mul]
    · intro n hn
      unfold f
      rw [max_eq_right (mem_Ico.mp hn).1]
  have hv (n : ℕ) (_ : n < Y) : |f (n+1)-f n| ≤ -f (n+1) - -f n := by
    have h : f (n+1) ≤ f n := one_div_le_one_div_of_le
      (by exact_mod_cast (hX.trans_le (le_max_left X n)))
      (by exact_mod_cast max_le_max le_rfl (Nat.le_succ n))
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact le_of_eq (by ring)
  rw [he]
  refine (abel w f (fun n => -f n) hw.nonneg (fun n _ => hw.prefix_bound n)
    (abs_of_nonneg (by unfold f; positivity)).le hv).trans_eq ?_
  simp [f]

private lemma row_as_survivors {k n X Y M : ℕ} (hX : 2 ≤ X) (hY : Y^2 ≤ M) (hn : n ∈ Ico X Y) :
    {m ∈ Ico (n^2) ((n+1)^2) | m ∈ cofactors k M} = survivors k n := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  ext m
  rw [mem_filter,survivor_range (by omega : 0 < n)]
  unfold cofactors sift
  rw [mem_filter]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp h₁
    exact ⟨h₁,mem_Ioc.mpr ⟨(by nlinarith),h₄.le.trans ((Nat.pow_le_pow_left hu _).trans hY)⟩,h₂⟩

private theorem scale_large {k s t : ℕ} (hk : 0 < k) (ht : (9+s)*k ≤ t) :
    2^(k*(9+s)) ≤ (2:ℕ)^t ∧ k*2^s ≤ (2:ℕ)^t := by
  have hs : k+s ≤ t := by nlinarith
  refine ⟨Nat.pow_le_pow_right (by decide) ((Nat.mul_comm _ _).le.trans ht),?_⟩
  exact (Nat.mul_le_mul_right (2^s) Nat.lt_two_pow_self.le).trans
    ((pow_add 2 k s).ge.trans (Nat.pow_le_pow_right (by decide) hs))

/-- The selected square-row range lies within the rough cofactor sieve. -/
theorem strip_endpoint {t A k : ℕ} (ht : t ≤ A*k) : ((2:ℕ)^(2*t))^2 ≤ 4^(2*A*k) := by
  rw [← pow_mul,Nat.mul_comm (2*t) 2,pow_mul 2 2,Nat.mul_assoc 2 A]
  exact Nat.pow_le_pow_right (by decide : 0 < 2^2) (Nat.mul_le_mul_left 2 ht)

/-- Uniform signed discrepancy of *all* rough labels across a broad strip. -/
private theorem sift_mask {w : ℕ → ℚ} {K : ℚ} (hw : Balanced w K) {A k s t : ℕ}
    (hk : 1000000 ≤ k) (hA : 2 ≤ A) (hl : (9+s)*k ≤ t) (ht : t ≤ A*k)
    (hs : Supported w (2^t) (2^(2*t))) :
    |∑ m ∈ cofactors k (4^(2*A*k)), label w m/m| ≤ 42*K*A/2^s := by
  let X := (2:ℕ)^t
  let Y := (2:ℕ)^(2*t)
  let d := density (through (2^k))
  have hk' : 0 < k := by omega
  have hk'' : (1:ℚ) ≤ k := by exact_mod_cast hk'
  have hk₀ : (0:ℚ) < k := by exact_mod_cast hk'
  have hK := hw.nonneg
  have hA' : (1:ℚ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  have he : Y^2 ≤ 4^(2*A*k) := strip_endpoint ht
  have hX : 2 ≤ X := (by decide : 2 ≤ (2:ℕ)^1).trans
    (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have hx : 0 < X := by omega
  have hd : 0 < d := density_pos (fun p h => (sieve_primes k p h).1)
  have hd' : d ≤ 6 := by
    have hh : (k:ℚ)*d ≤ 6 := rho_bound hk
    linarith only [hh,mul_le_mul_of_nonneg_right hk'' hd.le]
  have hscale := scale_large hk' hl
  have hrown (n : ℕ) (hn : n ∈ Ico X Y) :
      |w n * (size (survivors k n) - 2*d/n)| ≤ K*(30/((k:ℚ)*2^s))*(1/n) := by
    have hh := (mem_Ico.mp hn).1
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (hw.bounded _) (row_cost (hx.trans_le hh) hk
      (hscale.1.trans hh) (hscale.2.trans hh)) (abs_nonneg _) hK
  have hrow :
      |∑ n ∈ Ico X Y, w n * (size (survivors k n) - 2*d/n)| ≤ 30*K*A/2^s := by
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hrown)).trans ?_
    rw [← mul_sum]
    have hh := (row_harmonic t).trans (Nat.cast_le.mpr ht)
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
    push_cast
    field_simp
  have hmain : |∑ n ∈ Ico X Y, w n * (2*d/n)| ≤ 12*K*A/2^s := by
    have hh : (∑ n ∈ Ico X Y, w n * (2*d/n)) =
        2*d*∑ n ∈ Ico X Y, w n*(1/n) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hh,abs_mul,abs_of_pos (show 0 < 2*d by positivity)]
    have h₁ : (2:ℚ)^s ≤ X := by
      exact_mod_cast ((Nat.le_mul_of_pos_left (2^s) hk').trans hscale.2)
    calc
      _ ≤ 2*d * (K * (1/X)) := mul_le_mul_of_nonneg_left (row_main hw hs hx) (by positivity)
      _ ≤ 2*6 * (K * (1/2^s)) := by gcongr
      _ = 12*K/2^s := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hA')
        (by positivity)
  have htotal := (abs_add_le _ _).trans (add_le_add hrow hmain)
  simp_rw [mul_sub,sum_sub_distrib] at htotal
  rw [sub_add_cancel] at htotal
  rw [by_rows hs _]
  have heq : (∑ n ∈ Ico X Y, w n *
      (∑ m ∈ Ico (n^2) ((n+1)^2) with m ∈ cofactors k (4^(2*A*k)), 1/(m:ℚ))) =
        ∑ n ∈ Ico X Y, w n * size (survivors k n) := by
    exact sum_congr rfl fun n hn => by rw [row_as_survivors hX he hn]; rfl
  rw [heq]
  exact htotal.trans_eq (by ring)

/-- Weighted cancellation of the prime indicator against any sparse
square-row mask. The endpoint t is free within the calibrated strip. -/
theorem prime_mask {w : ℕ → ℚ} {K ε : ℚ} {D : ℕ} (hw : Sparse w K D) {r A s t : ℕ}
    (hD : 0 < D) (hD' : D ≤ 2^r) (hA : 2 ≤ A) (hl : 20 ≤ r) (hr : r ≤ 2*A)
    (ht : (9+s)*2^r ≤ t) (ht' : t ≤ A*2^r) (he : 0 < ε)
    (h₁ : K*(29+4*r) ≤ ε*2^r) (h₂ : 995328000*K^2*A^7 ≤ ε^2*2^r*D)
    (hs : Supported w (2^t) (2^(2*t))) :
    |∑ p ∈ Ioc (2^(2^r)) (4^(2*A*2^r)) with p.Prime, label w p/p| ≤
      42*K*A/2^s + 50*A*ε := by
  have hk : 1000000 ≤ 2^r := (by decide : 1000000 ≤ 2^20).trans
    (Nat.pow_le_pow_right (by decide) hl)
  have hz (m : ℕ) (hm : 4^(2*A*2^r) < m) : label w m = 0 :=
    hs.high ((strip_endpoint ht').trans hm.le)
  have h := sift_mask hw.toBalanced hk hA ht ht' hs
  rw [rough_split _ _ hz] at h
  have hh : |∑ q ∈ cofactors (2^r) (4^(2*A*2^r)), profile w (multipliers (2^r) q) q /q|
      ≤ 50*A*ε := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) _)]
    exact cofactor_bound hw hD hD' hA hl hr he h₁ h₂
  have ht := (abs_sub _ _).trans (add_le_add h hh)
  rwa [add_sub_cancel_right] at ht

end Legendre.Oscillation
