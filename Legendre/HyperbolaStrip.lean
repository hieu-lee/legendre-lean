import Legendre.PairSieve
import Legendre.HyperbolaPhase
import Legendre.AggregateError

/-!
# Congruence counts in a dyadic hyperbolic strip

Remove both moduli exactly before expanding the two endpoints.
The surviving harmonic block has logarithmic mass up to an explicit
endpoint error, while the two sawtooth sums use the reciprocal phase.
-/

open Finset
namespace Legendre.PairSieve

/-- All factor representations, with no primality conditions. -/
def strip (n U : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ioc U (2*U)).sigma fun p => Ioc (n^2/p) ((n^2+2*n)/p)

theorem mem_strip {n U p q : ℕ} : (⟨p,q⟩ : Σ _ : ℕ, ℕ) ∈ strip n U ↔
    U < p ∧ p ≤ 2*U ∧ n^2 < p*q ∧ p*q ≤ n^2+2*n := by
  simp only [strip,mem_sigma,mem_Ioc]
  by_cases hp : 0 < p
  · rw [Nat.div_lt_iff_lt_mul hp,Nat.le_div_iff_mul_le hp,Nat.mul_comm q p]
    omega
  · omega

private def divided (n U d c : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ioc (U/d) (2*U/d)).sigma fun u => Ioc (n^2/(u*d*c)) ((n^2+2*n)/(u*d*c))

private theorem mem_divided {n U d c u v : ℕ} (hd : 0 < d) (hc : 0 < c) :
    (⟨u,v⟩ : Σ _ : ℕ, ℕ) ∈ divided n U d c ↔
      (⟨u*d,v*c⟩ : Σ _ : ℕ, ℕ) ∈ strip n U := by
  simp only [divided,mem_sigma,mem_Ioc,mem_strip,Nat.div_lt_iff_lt_mul hd,Nat.le_div_iff_mul_le hd]
  by_cases hu : 0 < u
  · have hm := Nat.mul_pos (Nat.mul_pos hu hd) hc
    rw [Nat.div_lt_iff_lt_mul hm,Nat.le_div_iff_mul_le hm,
      show v*(u*d*c)=u*d*(v*c) by ring]
    omega
  · rw [show u=0 by omega,zero_mul]; omega

private theorem joint_count {d c : ℕ} (hd : 0 < d) (hc : 0 < c) (n U : ℕ) :
    (joint (strip n U) Sigma.fst Sigma.snd d c).card = (divided n U d c).card := by
  symm
  refine card_bij (fun z _ => ⟨z.1*d,z.2*c⟩) ?_ ?_ ?_
  · rintro ⟨u,v⟩ hz
    exact mem_filter.mpr ⟨(mem_divided hd hc).mp hz,dvd_mul_left _ _,dvd_mul_left _ _⟩
  · rintro ⟨u,v⟩ _ ⟨u',v'⟩ _ h
    have hu : u*d = u'*d := congrArg Sigma.fst h
    have hv : v*c = v'*c := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) h
    rw [Nat.eq_of_mul_eq_mul_right hd hu,Nat.eq_of_mul_eq_mul_right hc hv]
  · rintro ⟨p,q⟩ hz
    obtain ⟨h,hdv,hcv⟩ := mem_filter.mp hz
    change d ∣ p at hdv
    change c ∣ q at hcv
    obtain ⟨u,rfl⟩ := exists_eq_mul_left_of_dvd hdv
    obtain ⟨v,rfl⟩ := exists_eq_mul_left_of_dvd hcv
    exact ⟨⟨u,v⟩,(mem_divided hd hc).mpr h,rfl⟩

private theorem log_increment {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ Real.log (x+1) - Real.log x ∧
    Real.log (x+1) - Real.log x ≤ 1/x := by
  have hp : 0 < (x+1)/x := by positivity
  rw [← Real.log_div (by positivity) hx.ne']
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
    rw [inv_div]
    exact le_of_eq (by field_simp; ring)
  · refine (Real.log_le_sub_one_of_pos hp).trans ?_
    exact le_of_eq (by field_simp; ring)

private theorem harmonic_diff {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    let L := Real.log b - Real.log a - ∑ u ∈ Ioc a b, 1/(u:ℝ)
    0 ≤ L ∧ L ≤ 1/(a:ℝ)-1/(b:ℝ) := by
  dsimp only
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ioc_succ_top hb,Nat.cast_succ]
    obtain ⟨hl,hu⟩ := log_increment (by exact_mod_cast ha.trans_le hb : 0 < (b:ℝ))
    constructor <;> linarith only [ih.1,ih.2,hl,hu]

private theorem harmonic_box {a b : ℕ} (ha : 0 < a) (hb : 2*a ≤ b) (hb' : b ≤ 2*a+1) :
    |(∑ u ∈ Ioc a b, 1/(u:ℝ)) - Real.log 2| ≤ 1/(a:ℝ) := by
  have hh := harmonic_diff ha (show a ≤ 2*a by omega)
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) ha'.ne'] at hh
  have hpos : 0 ≤ 1/(2*(a:ℝ)) := by positivity
  rcases eq_or_lt_of_le hb with h|h
  · rw [←h,abs_le]
    constructor <;> linarith only [hh.1,hh.2,hpos,show 0 ≤ 1/(a:ℝ) by positivity]
  rw [show b = 2*a+1 by omega,sum_Ioc_succ_top (by omega),abs_le]
  have hnew : 0 ≤ 1/((2*a+1:ℕ):ℝ) := by positivity
  have hhi : 1/((2*a+1:ℕ):ℝ) ≤ 1/(a:ℝ) :=
    one_div_le_one_div_of_le ha' (by exact_mod_cast (show a ≤ 2*a+1 by omega))
  constructor <;> linarith only [hh.1,hh.2,hpos,hnew,hhi]

private noncomputable def saw (U d c : ℕ) (Y : ℝ) :=
  ∑ u ∈ Ioc (U/d) (2*U/d), (Int.fract (Y/(u*d*c:ℝ))-1/2)

private theorem joint_identity {d c : ℕ} (hd : 0 < d) (hc : 0 < c) (n U : ℕ) :
    ((joint (strip n U) Sigma.fst Sigma.snd d c).card:ℝ) =
      2*n/((d:ℝ)*c) * (∑ u ∈ Ioc (U/d) (2*U/d), 1/(u:ℝ)) +
        saw U d c ((n:ℝ)^2) - saw U d c ((n:ℝ)^2+2*n) := by
  rw [joint_count hd hc,divided,card_sigma,Nat.cast_sum,mul_sum,saw,saw,
    ←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  have h : n^2/(u*d*c) ≤ (n^2+2*n)/(u*d*c) := Nat.div_le_div_right (by omega)
  rw [Nat.card_Ioc,Nat.cast_sub h,LinearSieve.floor_count (n^2+2*n) (u*d) c,
    LinearSieve.floor_count (n^2) (u*d) c]
  push_cast
  ring

noncomputable def target (n : ℕ) := ⌊(2*n:ℝ)*Real.log 2⌋₊

theorem target_upper (n : ℕ) : (target n:ℚ) ≤ (1387/1000:ℚ)*n := by
  have hlog : Real.log 2 ≤ 1387/2000 := by
    refine (Real.log_le_iff_le_exp (by norm_num)).mpr
      (le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1387/2000) 6))
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h₀ : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he : (target n:ℝ) ≤ (1387/1000:ℝ)*n := by
    refine (Nat.floor_le (by positivity : 0 ≤ (2*n:ℝ)*Real.log 2)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) n)]
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact he

private theorem main_error {a b d c r n : ℕ} (ha : 2^r ≤ a) (hb : 2*a ≤ b)
    (hb' : b ≤ 2*a+1) (hn : 2^r ≤ n) (hd : 0 < d) (hc : 0 < c) :
    |2*n/((d:ℝ)*c) * (∑ u ∈ Ioc a b, 1/(u:ℝ)) - target n/((d:ℝ)*c)| ≤
      3 * ((n:ℝ)/2^r / ((d:ℝ)*c)) := by
  have h₀ : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h₁ : (target n:ℝ) ≤ (2*n:ℝ)*Real.log 2 :=
    Nat.floor_le (by positivity)
  have h₂ : (2*n:ℝ)*Real.log 2 < (target n:ℝ)+1 := Nat.lt_floor_add_one _
  have hx : (1:ℝ) ≤ n/2^r := by rw [le_div_iff₀ (by positivity),one_mul]; exact_mod_cast hn
  have hdc : (0:ℝ) < d*c := by positivity
  have hh := (harmonic_box (lt_of_lt_of_le (by positivity) ha) hb hb').trans
    (one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^r) (by exact_mod_cast ha))
  have hleft := mul_le_mul_of_nonneg_left (abs_le.mp hh).1 (show (0:ℝ) ≤ 2*n by positivity)
  have hright := mul_le_mul_of_nonneg_left (abs_le.mp hh).2 (show (0:ℝ) ≤ 2*n by positivity)
  rw [div_mul_eq_mul_div,←sub_div,abs_div,abs_of_pos hdc,←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hdc.le
  rw [mul_neg,←mul_div_assoc,mul_one,mul_div_assoc] at hleft
  rw [←mul_div_assoc,mul_one,mul_div_assoc] at hright
  rw [abs_le]
  constructor <;> linarith only [hleft,hright,h₁,h₂,hx]

/-- Joint divisor counts at adaptive width. Large second-coordinate
moduli do not require a matching lower bound on U. -/
theorem box_error {r s g n U d c : ℕ} (hr : 3 ≤ r)
    (hn : 2^(2*s+2*r) ≤ n) (hu : U ≤ n)
    (hd : 0 < d) (hc : 0 < c) (hd' : 2^r*d ≤ U) (hc' : c*2^r ≤ 2^g) (hg : g ≤ s) :
    let V := (1200:ℚ)*(g+1)
    |((joint (strip n U) Sigma.fst Sigma.snd d c).card:ℚ) - target n/((d:ℚ)*c)| ≤
      (V*n/2^r)/((d:ℚ)*c) + V*n/2^s := by
  have hn' := (Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 2*s+2*r by omega)).trans hn
  have ha := (Nat.le_div_iff_mul_le hd).mpr hd'
  have hdU := (Nat.le_mul_of_pos_left d (by positivity)).trans hd'
  obtain ⟨_,h₂,h₃,_⟩ := divided_box hd hdU
  have hmain := main_error ha h₂ h₃ hn' hd hc
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans hn
  have htop : (n:ℝ)^2 + 2*n ≤ 4*n^2 := by nlinarith
  have hlow : (n:ℝ)^2 ≤ (n:ℝ)^2 + 2*n := le_add_of_nonneg_right (by positivity)
  have h₀ := endpoint_bound hr hn hu hd hc hdU hc' hg le_rfl (hlow.trans htop)
  have h₁ := endpoint_bound hr hn hu hd hc hdU hc' hg hlow htop
  dsimp only
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  rw [joint_identity hd hc,show ∀ x y z w : ℝ, x + y - z - w = (x-w)+(y-z) by intros; ring]
  refine (abs_add_le _ _).trans ((add_le_add hmain
    ((abs_sub _ _).trans (add_le_add h₀ h₁))).trans ?_)
  have ha : (0:ℝ) ≤ n/2^r/((d:ℝ)*c) := by positivity
  have hb : (0:ℝ) ≤ n/2^s := by positivity
  conv_rhs => rw [mul_div_assoc,mul_div_assoc,mul_div_assoc (1200*((g:ℝ)+1)) (n:ℝ)]
  linarith only [ha,hb,mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) g),
    mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) g)]

/-- A two-coordinate upper sieve for *all* rough representations in
the dyadic box, without primality or squarefreeness assumptions. -/
theorem rough_box {r n U : ℕ} (hr : 3 ≤ r)
    (hn : 2^(132*r) ≤ n) (hu : 2^(33*r) ≤ U) (hu' : U ≤ n)
    {R : Finset (Σ _ : ℕ, ℕ)} (hs : R ⊆ strip n U)
    (hR : ∀ z ∈ R, ∀ p ∈ Rough.through (2^(16*r)), ¬p ∣ z.1 ∧ ¬p ∣ z.2) :
    (R.card:ℚ) ≤ (7/5*n)/(Density.mass (2^(16*r)))^2 +
      1200*(33*r+1)*n/2^r * ((16*(r:ℚ)+1)^15+1) := by
  let V := (1200:ℚ)*(33*r+1)
  have he : (2^(16*r):ℕ)^2 = 2^(32*r) := by rw [←pow_mul]; congr 1; omega
  have hmod (d : ℕ) (hd : d ≤ (2^(16*r))^2) : 2^r*d ≤ 2^(33*r) := by
    refine le_trans (Nat.mul_le_mul_left _ (hd.trans_eq he)) ?_
    rw [←pow_add,show r+32*r=33*r by omega]
  have hn' : 2^(2*(65*r)+2*r) ≤ n := by rwa [show 2*(65*r)+2*r=132*r by omega]
  have hc := tensor_bound (k:=16*r) (by omega) _ _ _ _
    (X:=target n) (A:=V*n/2^r) (B:=V*n/2^(65*r)) (by unfold V; positivity) hs hR
    (fun d c hd hc hd' hc' => by
      have hh := box_error hr hn' hu' hd hc ((hmod _ hd').trans hu)
        (by rw [Nat.mul_comm]; exact hmod c hc' : c*2^r ≤ 2^(33*r)) (by omega)
      push_cast at hh
      exact hh)
  refine hc.trans ?_
  have hpow : V*n/2^(65*r)*(2:ℚ)^(4*(16*r)) = V*n/2^r := by
    rw [show 65*r = r+4*(16*r) by omega,pow_add]
    field_simp
  rw [hpow]
  push_cast
  unfold V
  have htarget : (target n:ℚ) ≤ 7/5*n := by
    linarith only [target_upper n,Nat.cast_nonneg (α:=ℚ) n]
  linarith only [div_le_div_of_nonneg_right htarget (sq_nonneg (Density.mass (2^(16*r))))]

/-- Sieving just the second coordinate permits doubling the exponent
of the sieve cutoff, uniformly for U between 2^r and n. -/
theorem single_box {r k n U : ℕ} (hr : 3 ≤ r) (hk : 4 ≤ k)
    (hn : 2^(4*k+4*r) ≤ n) (hu : 2^r ≤ U) (hu' : U ≤ n)
    {R : Finset (Σ _ : ℕ, ℕ)} (hs : R ⊆ strip n U)
    (hR : ∀ z ∈ R, ∀ p ∈ Rough.through (2^k), ¬p ∣ z.2) :
    (R.card:ℚ) ≤ (1387/1000*n)/Density.mass (2^k) +
      1200*(2*k+r+1)*n/2^r * (((k:ℚ)+1)^3+1) := by
  let V := (1200:ℚ)*(2*k+r+1)
  have hn' : 2^(2*(2*k+r)+2*r) ≤ n := by rwa [show 2*(2*k+r)+2*r=4*k+4*r by omega]
  have hc := single_bound hk _ _ Sigma.fst _
    (X:=target n) (A:=V*n/2^r) (B:=V*n/2^(2*k+r)) (by unfold V; positivity) hs hR
    (fun c hc hc' => by
      have hh := box_error hr hn' hu' (by decide : 0 < 1) hc (by simpa using hu)
        (by rw [←pow_mul,Nat.mul_comm k] at hc'
            rw [pow_add]
            exact Nat.mul_le_mul_right _ hc') le_rfl
      push_cast at hh
      simpa only [one_mul,V] using hh)
  have hpow : V*n/2^(2*k+r)*(2:ℚ)^(2*k) = V*n/2^r := by
    rw [pow_add]
    field_simp
  rw [hpow] at hc
  have hm : 0 ≤ Density.mass (2^k) := by
    linarith only [Density.mass_lower hk,Nat.cast_nonneg (α:=ℚ) k]
  refine hc.trans ?_
  unfold V
  linarith only [div_le_div_of_nonneg_right (target_upper n) hm]

end Legendre.PairSieve
