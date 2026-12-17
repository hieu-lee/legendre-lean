import Legendre.PrimeStrips
import Legendre.Sharp
import Legendre.Mesh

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

private lemma composite_split (k M g : ℕ) {w : ℕ → ℚ} (hz : ∀ m > M, mark w g m = 0) :
    (∑ m ∈ cofactors k M with ¬m.Prime, mark w g m / m) =
      ∑ q ∈ cofactors k M, profile w g (multipliers k q) q / q := by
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
    _ = ∑ z ∈ B with F z ≤ M, mark w g (F z)/(F z) := by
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
    _ = ∑ z ∈ B, mark w g (F z)/(F z) := by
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
private theorem rough_split (k M g : ℕ) {w : ℕ → ℚ} (hz : ∀ m > M, mark w g m = 0) :
    (∑ m ∈ cofactors k M, mark w g m / m) =
      (∑ p ∈ Ioc (2^k) M with p.Prime, mark w g p / p) +
      ∑ q ∈ cofactors k M, profile w g (multipliers k q) q / q := by
  have hs : (cofactors k M).filter Nat.Prime = (Ioc (2^k) M).filter Nat.Prime := by
    ext p
    rw [mem_filter,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨hh,hp⟩
      obtain ⟨_,hl,hu⟩ := cofactor_min hh
      exact ⟨⟨by rwa [hp.minFac_eq] at hl,hu⟩,hp⟩
    · rintro ⟨⟨hl,hu⟩,hp⟩
      exact ⟨in_cofactors hp.one_lt (by rwa [hp.minFac_eq]) hu,hp⟩
  rw [← hs,← composite_split k M g hz,sum_filter_add_sum_filter_not]

/-- The mask vanishes outside a contiguous strip of square rows. -/
def Supported (w : ℕ → ℚ) (X Y : ℕ) := ∀ n ∉ Ico X Y, w n = 0

theorem Supported.high {w : ℕ → ℚ} {X Y g : ℕ} (h : Supported w X (g*Y)) {m : ℕ}
    (hm : Y^2 ≤ m) : mark w g m = 0 := by
  have hh : (g*Y)^2 ≤ g^2*m := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hm
  exact h _ (fun h' => (Nat.le_sqrt'.mpr hh).not_gt (mem_Ico.mp h').2)

theorem by_cells {w : ℕ → ℚ} {g X Y : ℕ} (hg : 0 < g) (hx : 0 < X)
    (h : Supported w X Y) (F : Finset ℕ) :
    (∑ m ∈ F, mark w g m/m) =
      ∑ n ∈ Ico X Y, w n * (∑ m ∈ cell g n with m ∈ F, 1/(m:ℚ)) := by
  let f (m : ℕ) := (g^2*m).sqrt
  have he : (∑ m ∈ F, mark w g m/m) =
      ∑ m ∈ F with f m ∈ Ico X Y, mark w g m/m := by
    symm
    refine sum_subset (filter_subset _ _) fun m hm h₁ => ?_
    have hw : w (f m) = 0 := h _ (fun h' => h₁ (mem_filter.mpr ⟨hm,h'⟩))
    change w (f m)/(m:ℚ) = 0
    rw [hw,zero_div]
  rw [he,← sum_fiberwise_eq_sum_filter]
  refine sum_congr rfl fun n hn => ?_
  have hn' := hx.trans_le (mem_Ico.mp hn).1
  have hs : (cell g n).filter (· ∈ F) = F.filter (fun m => f m = n) := by
    ext m
    rw [mem_filter,mem_filter,mem_cell_sqrt hg hn',and_comm]
  rw [hs,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  change w (f m)/(m:ℚ) = _
  rw [(mem_filter.mp hm).2,mul_one_div]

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

private def survivors (k g n : ℕ) :=
  sift (through (2^k)) (cut g n) (cut g n + width g n)

private lemma survivor_range {k g n m : ℕ} :
    m ∈ survivors k g n ↔ m ∈ cell g n ∧ ∀ p ∈ through (2^k), ¬p ∣ m := by
  rw [survivors,sift,cut_width,mem_filter,cell]

private lemma row_round {k g n : ℕ} (hg : 0 < g) (hn : g^2 ≤ n) :
    |(n:ℚ)^2 * size (survivors k g n) - (g:ℚ)^2*(survivors k g n).card| ≤ 8*(g:ℚ)^2 := by
  let S := survivors k g n
  have hn₀ : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn₀
  have he : (n:ℚ)^2 * size S - (g:ℚ)^2*S.card =
      ∑ m ∈ S, ((n:ℚ)^2 * (1/m) - (g:ℚ)^2) := by
    rw [size,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,mul_comm ((g:ℚ)^2)]
  change |(n:ℚ)^2 * size S - (g:ℚ)^2*S.card| ≤ 8*(g:ℚ)^2
  rw [he]
  have hcard : S.card ≤ 4*n := by
    have hh := card_le_card (show S ⊆ cell g n from
      fun _ h => (survivor_range.mp h).1)
    rw [cell,Nat.card_Ioc] at hh
    have hle : width g n ≤ g^2 * width g n := Nat.le_mul_of_pos_left _ (by positivity)
    exact hh.trans (hle.trans (width_bounds hg hn).2.1)
  calc
    _ ≤ ∑ _ ∈ S, 2*(g:ℚ)^2/n := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
      obtain ⟨hl,hu⟩ := (mem_cell hg hn₀).mp (survivor_range.mp hm).1
      have hl' : (n:ℚ)^2 ≤ (g:ℚ)^2*m := by exact_mod_cast hl
      have hu' : (g:ℚ)^2*m ≤ (n:ℚ)^2+2*n := by
        rw [show (n+1)^2 = n^2+2*n+1 by ring] at hu
        exact_mod_cast (show g^2*m ≤ n^2+2*n by omega)
      have hm' : 0 < (m:ℚ) := by
        exact_mod_cast Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hl)
      rw [mul_one_div,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hm').mpr hl'))]
      field_simp
      nlinarith only [hl',mul_le_mul_of_nonneg_right hu' hn'.le]
    _ ≤ 8*(g:ℚ)^2 := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hn']
      have hc : (S.card:ℚ) ≤ 4*n := by exact_mod_cast hcard
      linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (g:ℚ))]

private lemma row_cost {n k g s : ℕ} (hg : 0 < g) (hn : g^2 ≤ n) (hk : 1000000 ≤ k)
    (hx : 2^(k*(9+s)) ≤ width g n) (hy : k*2^s*g^2 ≤ n) :
    |size (survivors k g n) - 2*density (through (2^k))/n| ≤
      48 / ((k:ℚ)*2^s) * (1/n) := by
  let d := density (through (2^k))
  let C : ℚ := (survivors k g n).card
  let S := size (survivors k g n)
  have he : (2:ℚ)^s * |C - (width g n:ℚ)*d| ≤ width g n*d :=
    Sharp.sift_dyadic (by omega : 0 < k) s (cut g n) (width g n) hx
      (through (2^k)) (sieve_primes k)
  have hk' : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hn₀ : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hp : (0:ℚ) < n := by exact_mod_cast hn₀
  have hp' : (0:ℚ) < k := by linarith
  have hd : 0 < d := density_pos (fun p h => (sieve_primes k p h).1)
  have hd' : (k:ℚ)*d ≤ 6 := rho_bound hk
  have hd'' : d ≤ 6 := by linarith only [hd',mul_le_mul_of_nonneg_right hk' hd.le]
  have hb : (k:ℚ)*2^s*(g:ℚ)^2 ≤ n := by exact_mod_cast hy
  have hw : (g:ℚ)^2*width g n ≤ 4*n := by exact_mod_cast (width_bounds hg hn).2.1
  have hc : (k:ℚ)*2^s*((g:ℚ)^2*|C - (width g n:ℚ)*d|) ≤ 24*n := by
    linarith only [mul_le_mul_of_nonneg_left he
      (show (0:ℚ) ≤ (k:ℚ)*(g:ℚ)^2 by positivity),
      mul_le_mul_of_nonneg_left hd' (show (0:ℚ) ≤ (g:ℚ)^2*(width g n) by positivity),hw]
  have hr : |(n:ℚ)^2*S-(g:ℚ)^2*C| ≤ 8*(g:ℚ)^2 := row_round hg hn
  have ha : (k:ℚ)*2^s*|(n:ℚ)^2*S-2*d*n| ≤ 48*n := by
    have hh : |(n:ℚ)^2*S-2*d*n| ≤ 20*(g:ℚ)^2+(g:ℚ)^2*|C - (width g n:ℚ)*d| := by
      rw [show (n:ℚ)^2*S-2*d*n = ((n:ℚ)^2*S-(g:ℚ)^2*C)+(g:ℚ)^2*(C - (width g n:ℚ)*d)+
        ((g:ℚ)^2*width g n-2*(n:ℚ))*d by ring]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (g:ℚ)),abs_of_pos hd]
      have h := mul_le_mul (width_bounds hg hn).2.2 hd'' hd.le (by positivity)
      linarith only [hr,h]
    linarith only [mul_le_mul_of_nonneg_left hh (show (0:ℚ) ≤ k*2^s by positivity),hb,hc,hp]
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < k*2^s*n^2 by positivity)
  change (k:ℚ)*2^s*n^2*|S - 2*d/n| ≤ _
  rw [mul_assoc ((k:ℚ)*2^s),← abs_of_nonneg (sq_nonneg (n:ℚ)),← abs_mul]
  rw [show (n:ℚ)^2*(S-2*d/n) = n^2*S-2*d*n by field_simp,
    abs_of_nonneg (sq_nonneg (n:ℚ))]
  exact ha.trans_eq (by field_simp)

/-- Each complete dyadic shell contributes at most one. -/
private theorem row_harmonic (t : ℕ) {g : ℕ} (hg : 0 < g) :
    (∑ n ∈ Ico (g*2^t) (g*2^(2*t)), 1/(n:ℚ)) ≤ t := by
  suffices hh : ∀ j : ℕ, (∑ n ∈ Ico (g*2^t) (g*2^(t+j)), 1/(n:ℚ)) ≤ j by
    simpa [two_mul] using hh t
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    let a := g*2^(t+j)
    have ha : 0 < (a:ℚ) := by unfold a; positivity
    have hu : (∑ n ∈ Ico a (a*2),1/(n:ℚ)) ≤ 1 := by
      calc
        _ ≤ ∑ _ ∈ Ico a (a*2), 1/(a:ℚ) := by
          refine sum_le_sum fun n hn => ?_
          exact one_div_le_one_div_of_le ha (by exact_mod_cast (mem_Ico.mp hn).1)
        _ = _ := by
          rw [sum_const,Nat.card_Ico,show a*2-a = a by omega,nsmul_eq_mul,mul_one_div,
            div_self ha.ne']
    rw [← Nat.add_assoc,← sum_Ico_consecutive _ (Nat.mul_le_mul_left g (Nat.pow_le_pow_right
      (by decide : 0 < 2) (Nat.le_add_right t j)))
      (Nat.mul_le_mul_left g (Nat.pow_le_pow_right (by decide) (Nat.le_succ (t+j)))),
      pow_succ 2 (t+j),← Nat.mul_assoc,Nat.cast_succ]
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

private lemma row_as_survivors {k g n X Y M : ℕ} (hg : 0 < g) (hX : 2 ≤ X)
    (hY : Y^2 ≤ M) (hn : n ∈ Ico (g*X) (g*Y)) :
    {m ∈ cell g n | m ∈ cofactors k M} = survivors k g n := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hn' := lt_of_lt_of_le (Nat.mul_pos hg (show 0 < X by omega)) hl
  ext m
  rw [mem_filter,survivor_range]
  unfold cofactors sift
  rw [mem_filter]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨h₃,h₄⟩ := (mem_cell hg hn').mp h₁
    have h₅ := (Nat.pow_le_pow_left hl 2).trans h₃
    have h₆ := h₄.trans_le (Nat.pow_le_pow_left hu 2)
    rw [mul_pow] at h₅ h₆
    have hp : 0 < g^2 := by positivity
    have hl' : X^2 ≤ m := Nat.le_of_mul_le_mul_left h₅ hp
    have hu' : m < Y^2 := Nat.lt_of_mul_lt_mul_left h₆
    exact ⟨h₁,mem_Ioc.mpr ⟨by nlinarith,hu'.le.trans hY⟩,h₂⟩

private lemma scale_large {k s t g n : ℕ} (hk : 0 < k) (hg : 0 < g)
    (hg' : g ≤ k) (ht : (10+s)*k ≤ t) (hn : g*2^t ≤ n) :
    g^2 ≤ n ∧ 2^(k*(9+s)) ≤ width g n ∧ k*2^s*g^2 ≤ n := by
  have hs : k+s+k ≤ t := by nlinarith
  have hu : k*2^s*g ≤ 2^t := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      (hg'.trans Nat.lt_two_pow_self.le)).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) hs
  have hy : k*2^s*g^2 ≤ n := by
    rw [show k*2^s*g^2=g*(k*2^s*g) by ring]
    exact (Nat.mul_le_mul_left g hu).trans hn
  have h₀ : g^2 ≤ n := (Nat.le_mul_of_pos_left _ (by positivity)).trans hy
  refine ⟨h₀,?_,hy⟩
  have he : g*2^(k*(9+s)) ≤ 2^t := by
    refine (Nat.mul_le_mul_right _ (hg'.trans Nat.lt_two_pow_self.le)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < g^2 by positivity)
  rw [show g^2*2^(k*(9+s)) = g*(g*2^(k*(9+s))) by ring]
  exact ((Nat.mul_le_mul_left g he).trans hn).trans (width_bounds hg h₀).1

/-- The selected square-row range lies within the rough cofactor sieve. -/
theorem strip_endpoint {t A k : ℕ} (ht : t ≤ A*k) : ((2:ℕ)^(2*t))^2 ≤ 4^(2*A*k) := by
  rw [← pow_mul,Nat.mul_comm (2*t) 2,pow_mul 2 2,Nat.mul_assoc 2 A]
  exact Nat.pow_le_pow_right (by decide : 0 < 2^2) (Nat.mul_le_mul_left 2 ht)

/-- Uniform signed discrepancy of *all* rough labels across a broad strip. -/
private theorem sift_mask {w : ℕ → ℚ} {K : ℚ} (hw : Bounded w K) {A k s t g : ℕ}
    (hb : Balanced w (K*2^k))
    (hg : 0 < g) (hg' : g ≤ k)
    (hk : 1000000 ≤ k) (hA : 2 ≤ A) (hl : (10+s)*k ≤ t) (ht : t ≤ A*k)
    (hs : Supported w (g*2^t) (g*2^(2*t))) :
    |∑ m ∈ cofactors k (4^(2*A*k)), mark w g m/m| ≤ 60*K*A/2^s := by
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
  have hrown (n : ℕ) (hn : n ∈ Ico (g*X) (g*Y)) :
      |w n * (size (survivors k g n) - 2*d/n)| ≤ K*(48/((k:ℚ)*2^s))*(1/n) := by
    have hh := (mem_Ico.mp hn).1
    obtain ⟨hn',h₁,h₂⟩ := scale_large hk' hg hg' hl hh
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (hw.bounded _) (row_cost hg hn' hk h₁ h₂) (abs_nonneg _) hK
  have hrow :
      |∑ n ∈ Ico (g*X) (g*Y), w n * (size (survivors k g n) - 2*d/n)| ≤ 48*K*A/2^s := by
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hrown)).trans ?_
    rw [← mul_sum]
    have hh := (row_harmonic t hg).trans (Nat.cast_le.mpr ht)
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
    push_cast
    field_simp
  have hmain : |∑ n ∈ Ico (g*X) (g*Y), w n * (2*d/n)| ≤ 12*K*A/2^s := by
    have hh : (∑ n ∈ Ico (g*X) (g*Y), w n * (2*d/n)) =
        2*d*∑ n ∈ Ico (g*X) (g*Y), w n*(1/n) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hh,abs_mul,abs_of_pos (show 0 < 2*d by positivity)]
    have h₁ : (2:ℚ)^s*2^k ≤ ↑(g*X) := by
      rw [← pow_add]
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (show s+k ≤ t by nlinarith)).trans
        (Nat.le_mul_of_pos_left _ hg)
    calc
      _ ≤ 2*d * ((K*2^k) * (1/(g*X:ℕ))) := mul_le_mul_of_nonneg_left
        (row_main hb hs (Nat.mul_pos hg hx)) (by positivity)
      _ ≤ 2*6 * ((K*2^k) * (1/(2^s*2^k))) := by gcongr
      _ = 12*K/2^s := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hA')
        (by positivity)
  have htotal := (abs_add_le _ _).trans (add_le_add hrow hmain)
  simp_rw [mul_sub,sum_sub_distrib] at htotal
  rw [sub_add_cancel] at htotal
  rw [by_cells hg (Nat.mul_pos hg hx) hs _]
  have heq : (∑ n ∈ Ico (g*X) (g*Y), w n *
      (∑ m ∈ cell g n with m ∈ cofactors k (4^(2*A*k)), 1/(m:ℚ))) =
        ∑ n ∈ Ico (g*X) (g*Y), w n * size (survivors k g n) := by
    exact sum_congr rfl fun n hn => by rw [row_as_survivors hg hX he hn]; rfl
  rw [heq]
  exact htotal.trans_eq (by ring)

/-- Weighted cancellation of the prime indicator against any sparse
square-row mask. The endpoint t is free within the calibrated strip. -/
theorem prime_mask {w : ℕ → ℚ} {K ε : ℚ} {D : ℕ} (hw : Sparse w K D) {r A s t g : ℕ}
    (hb : Balanced w (K*2^(2^r)))
    (hg : 0 < g) (hg' : g ≤ 2^r)
    (hD : 0 < D) (hD' : D ≤ 2^r) (hA : 2 ≤ A) (hl : 20 ≤ r) (hr : r ≤ 2*A)
    (ht : (10+s)*2^r ≤ t) (ht' : t ≤ A*2^r) (he : 0 < ε)
    (h₁ : K*(29+6*r) ≤ ε*2^r) (h₂ : 995328000*K^2*A^7 ≤ ε^2*2^r*D)
    (hs : Supported w (g*2^t) (g*2^(2*t))) :
    |∑ p ∈ Ioc (2^(2^r)) (4^(2*A*2^r)) with p.Prime, mark w g p/p| ≤
      60*K*A/2^s + 50*A*ε := by
  have hk : 1000000 ≤ 2^r := (by decide : 1000000 ≤ 2^20).trans
    (Nat.pow_le_pow_right (by decide) hl)
  have hz (m : ℕ) (hm : 4^(2*A*2^r) < m) : mark w g m = 0 :=
    hs.high ((strip_endpoint ht').trans hm.le)
  have h := sift_mask hw.toBounded hb hg hg' hk hA ht ht' hs
  rw [rough_split _ _ _ hz] at h
  have hh : |∑ q ∈ cofactors (2^r) (4^(2*A*2^r)), profile w g (multipliers (2^r) q) q /q|
      ≤ 50*A*ε := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) _)]
    exact cofactor_bound hw hg hg' hD hD' hA hl hr he h₁ h₂
  have ht := (abs_sub _ _).trans (add_le_add h hh)
  rwa [add_sub_cancel_right] at ht

end Legendre.Oscillation
