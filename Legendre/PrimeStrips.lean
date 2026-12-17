import Legendre.CofactorEnergy

/-!
# Discretizing the least-prime-factor condition

For q rough beyond 2^k, strip off a prime p no greater than the least
factor of q. We replace that variable upper cutoff by one of O(L)
prefixes. The discarded prime mass is O(1/L) and the cofactor energy
controls all the prefixes together. Here k = L^4.
-/

open Finset
namespace Legendre.Oscillation
open Rough Density

/-- Available prime multipliers of a rough cofactor q. -/
def multipliers (k q : ℕ) := (Ioc (2^k) q.minFac).filter Nat.Prime

/-- All rough cofactors greater than one, with a prescribed endpoint. -/
def cofactors (k M : ℕ) := sift (through (2^k)) 1 M

theorem cofactor_min {k q M : ℕ} (hq : q ∈ cofactors k M) :
    1 < q ∧ 2^k < q.minFac ∧ q ≤ M := by
  obtain ⟨hl,hu⟩ := mem_filter.mp hq
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hl
  refine ⟨h₁,lt_of_not_ge (fun he => ?_),h₂⟩
  have hp := Nat.minFac_prime h₁.ne'
  exact hu q.minFac (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,he⟩,hp⟩) (Nat.minFac_dvd _)

private def bucket (L q : ℕ) := Nat.log 2 q.minFac / L^3 - 6

private def rounded (L b : ℕ) :=
  (Ioc (2^(L^4)) (2^(b*L^3))).filter Nat.Prime

private def prefixSet (L j b : ℕ) := (rounded L b).filter
  (fun p => 4^(L^3)*p.sqrt*L^3*L^4 ≤ 2^j)

private lemma bucket_bounds {L q M : ℕ} (hL : 32 ≤ L) (hq : q ∈ cofactors (L^4) M) :
    (bucket L q + 6)*L^3 ≤ Nat.log 2 q.minFac ∧
    Nat.log 2 q.minFac < (bucket L q + 7)*L^3 := by
  have h₀ : 0 < L := by omega
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (cofactor_min hq).2.1.le
  have h₂ : 6 ≤ Nat.log 2 q.minFac / L^3 :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr
      (le_trans (Nat.mul_le_mul_right _ (show 6 ≤ L by omega)) (by rw [← pow_succ']; exact hl))
  unfold bucket
  rw [show Nat.log 2 q.minFac / L^3 - 6 + 7 = Nat.log 2 q.minFac / L^3 + 1 by omega,
    Nat.sub_add_cancel h₂,add_mul,one_mul]
  exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add (by positivity)⟩

private lemma bucket_le {L A q : ℕ} (hL : 32 ≤ L)
    (hq : q ∈ cofactors (L^4) (4^(2*A*L^4))) :
    bucket L q ≤ 4*A*L := by
  have h₀ : 0 < L := by omega
  have hx := (Nat.minFac_le (show 0 < q from (cofactor_min hq).1.le.trans' (by decide))).trans
    (cofactor_min hq).2.2
  have hh := Nat.log_mono_right (b:=2) hx
  rw [show (4:ℕ)^(2*A*L^4) = 2^(2*(2*A*L^4)) by rw [pow_mul 2 2]; norm_num,
    Nat.log_pow (by decide : 1 < 2)] at hh
  have hr := (bucket_bounds hL hq).1.trans hh
  rw [show 2 * (2*A*L^4) = 4*A*L*L^3 by ring] at hr
  have hl := Nat.le_of_mul_le_mul_right hr (by positivity)
  omega

private lemma cutoff_power {L : ℕ} (hL : 32 ≤ L) :
    4^(L^3)*L^3*L^4*2 ≤ 2^(3*L^3) := by
  have h₀ : 0 < L := by omega
  have he : 2*L^3 + 7*L + 1 ≤ 3*L^3 := by
    have hh := Nat.mul_le_mul_right (L^2) hL
    have hl := Nat.mul_le_mul_right L hL
    nlinarith
  calc
    _ = 2^(2*L^3)*L^7*2 := by rw [pow_mul 2 2]; norm_num; ring
    _ ≤ 2^(2*L^3)*(2^L)^7*2 := by gcongr; exact Nat.lt_two_pow_self.le
    _ = (2:ℕ)^(2*L^3+7*L+1) := by rw [← pow_mul 2 L 7, Nat.mul_comm L 7,pow_succ 2 (2*L^3+7*L),pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

private lemma prefix_exact {L j q : ℕ} (hL : 32 ≤ L)
    (hq : q ∈ cofactors (L^4) (4^(j+1))) :
    prefixSet L j (bucket L q) = rounded L (bucket L q) := by
  apply filter_true_of_mem
  intro p hp
  have hp' := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hq' := cofactor_min hq
  have hl : 2^((bucket L q + 6)*L^3) ≤ 4^(j+1) :=
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (bucket_bounds hL hq).1).trans
      (Nat.pow_log_le_self _ (Nat.minFac_prime hq'.1.ne').ne_zero)).trans
      ((Nat.minFac_le (by omega)).trans hq'.2.2)
  have he : p.sqrt * 2^(3*L^3) ≤ 2^j*2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [add_mul,pow_add,show 6*L^3 = 3*L^3*2 by ring,pow_mul 2 (3*L^3) 2] at hl
    rw [mul_pow,← pow_succ 2 j,← pow_mul 2 (j+1) 2,Nat.mul_comm (j+1) 2,pow_mul 2 2]
    exact (Nat.mul_le_mul_right _ ((Nat.sqrt_le' p).trans hp')).trans hl
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  rw [show 4^(L^3)*p.sqrt*L^3*L^4*2 = p.sqrt*(4^(L^3)*L^3*L^4*2) by ring]
  exact (Nat.mul_le_mul_left _ (cutoff_power hL)).trans he

private lemma rounded_le {L q M : ℕ} (hL : 32 ≤ L) (hq : q ∈ cofactors (L^4) M) :
    rounded L (bucket L q) ⊆ multipliers (L^4) q := by
  intro p hp
  obtain ⟨hl,hu⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hl
  have hh := (Nat.mul_le_mul_right (L^3) (Nat.le_add_right (bucket L q) 6)).trans
    (bucket_bounds hL hq).1
  have hf := Nat.minFac_prime (cofactor_min hq).1.ne'
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂.trans ((Nat.pow_le_pow_right (by decide) hh).trans
    (Nat.pow_log_le_self _ hf.ne_zero))⟩,hu⟩

private lemma discarded {L q M : ℕ} (hL : 32 ≤ L) (hq : q ∈ cofactors (L^4) M) :
    size (multipliers (L^4) q \ rounded L (bucket L q)) ≤ 9/(L:ℚ) := by
  let b := bucket L q
  let l := max (L^4) (b*L^3)
  have h₀ : 0 < L := by omega
  have hl : 0 < l := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hh : q.minFac < 2^(l+7*L^3) := by
    have hu := (bucket_bounds hL hq).2
    rw [add_mul] at hu
    exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.minFac_prime
      (cofactor_min hq).1.ne').ne_zero).mp (hu.trans_le (Nat.add_le_add_right (le_max_right _ _) _))
  have hs (p : ℕ) (hp : p ∈ multipliers (L^4) q \ rounded L b) :
      p.Prime ∧ 2^l < p ∧ p ≤ 2^(l+7*L^3) := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hm
    obtain ⟨hc,hd⟩ := mem_Ioc.mp ha
    refine ⟨hb,?_,hd.trans hh.le⟩
    have he : 2^(b*L^3) < p := lt_of_not_ge fun h =>
      hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hc,h⟩,hb⟩)
    unfold l
    rcases le_total (L^4) (b*L^3) with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  refine (FactorShell.reciprocal hl (Nat.le_add_right _ _) hs).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (l+7*L^3-l+2)*L ≤ 9*l := by
    rw [show l+7*L^3-l+2 = 7*L^3+2 by omega]
    have h₁ : 1 ≤ L^3 := Nat.one_le_pow _ _ h₀
    exact le_trans (Nat.mul_le_mul_right L (show 7*L^3+2 ≤ 9*L^3 by omega))
      ((show 9*L^3*L = 9*L^4 by ring).le.trans (Nat.mul_le_mul_left 9 (le_max_left _ _)))
  exact_mod_cast he

private lemma profile_gap {w : ℕ → ℚ} {K : ℚ} (hw : Balanced w K) {L q M : ℕ}
    (hL : 32 ≤ L) (hq : q ∈ cofactors (L^4) M) :
    |profile w (multipliers (L^4) q) q| ≤
      |profile w (rounded L (bucket L q)) q| + 9*K/L := by
  let P := multipliers (L^4) q
  let B := rounded L (bucket L q)
  have hd : profile w P q - profile w B q = profile w (P \ B) q :=
    (sum_sdiff_eq_sub (rounded_le hL hq)).symm
  have hh : |profile w (P \ B) q| ≤ 9*K/L := by
    calc
      _ ≤ K*size (P \ B) := by
        unfold profile size
        rw [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
        rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) p),mul_one_div]
        exact div_le_div_of_nonneg_right (hw.bounded _) (Nat.cast_nonneg _)
      _ ≤ K*(9/L) := mul_le_mul_of_nonneg_left (discarded hL hq) hw.nonneg
      _ = _ := by ring
  change |profile w P q| ≤ |profile w B q| + _
  rw [← sub_add_cancel (profile w P q) (profile w B q),hd,add_comm]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hh)

private def segment (L j : ℕ) := sift (through (2^(L^4))) (4^j) (4^(j+1))

private lemma segment_sub {L j q : ℕ} (h : q ∈ segment L j) :
    q ∈ cofactors (L^4) (4^(j+1)) := by
  obtain ⟨hl,hu⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hl
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt (one_le_pow₀ (by decide)) h₁,h₂⟩,hu⟩

private lemma segment_mass {L : ℕ} (hL : 32 ≤ L) (j : ℕ) :
    (L:ℚ)^4*size (segment L j) ≤ 12 := by
  let k := L^4
  by_cases hh : (segment L j).Nonempty
  · obtain ⟨q,hq⟩ := hh
    have hc := cofactor_min (segment_sub hq)
    have h₁ : 2^k ≤ 4^(j+1) :=
      (hc.2.1.le.trans (Nat.minFac_le (by omega))).trans hc.2.2
    have h₂ : 1000000 ≤ k := le_trans (by decide : 1000000 ≤ 32^4) (Nat.pow_le_pow_left hL _)
    have h₃ : 2^k ≤ (2^k:ℕ)^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have hu := sifted_upper 0 h₂ h₁ h₃
    rw [zero_add] at hu
    have hle : size (segment L j) ≤ (sift (through (2^k)) 0 (4^(j+1))).card / (4:ℚ)^j := by
      calc
        _ ≤ ∑ _ ∈ segment L j, 1/(4:ℚ)^j := by
          refine sum_le_sum fun r hr => ?_
          have hq' := (mem_Ioc.mp (mem_filter.mp hr).1).1
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq'.le)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,mul_one_div]
          refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
          intro r hr
          obtain ⟨hl,hh⟩ := mem_filter.mp hr
          obtain ⟨h₁',h₂'⟩ := mem_Ioc.mp hl
          exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) h₁',h₂'⟩,hh⟩
    rw [show (L:ℚ)^4 = k by unfold k; push_cast; rfl]
    refine (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    push_cast at hu
    rw [pow_succ (4:ℚ) j] at hu
    linarith only [hu,show (0:ℚ) ≤ 4^j by positivity]
  · simp [size,not_nonempty_iff_eq_empty.mp hh]

private lemma prefix_mass {L A j b : ℕ} (hL : 32 ≤ L) (hA : 2 ≤ A)
    (hb : b ≤ 4*A*L) : size (prefixSet L j b) ≤ 5*A := by
  have h₀ : 0 < L := by omega
  have hk : L^4 ≤ 4*A*L^4 := Nat.le_mul_of_pos_left _ (by omega)
  have hp (p : ℕ) (h : p ∈ prefixSet L j b) :
      p.Prime ∧ 2^(L^4) < p ∧ p ≤ 2^(4*A*L^4) := by
    obtain ⟨hl,hu⟩ := mem_filter.mp (mem_filter.mp h).1
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hl
    have h₃ := (Nat.mul_le_mul_right (L^3) hb).trans_eq
      (show 4*A*L*L^3 = 4*A*L^4 by ring)
    exact ⟨hu,h₁,h₂.trans (Nat.pow_le_pow_right (by decide) h₃)⟩
  refine (FactorShell.reciprocal (by positivity) hk hp).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have he : 4*A*L^4 - L^4 + 2 ≤ 5*A*L^4 := by
    have h₁ : 1 ≤ L^4 := Nat.one_le_pow _ _ h₀
    rw [show 5*A*L^4 = 4*A*L^4 + A*L^4 by ring]
    have h₂ := Nat.mul_le_mul_right (L^4) hA
    omega
  exact_mod_cast he

private lemma prefix_energy {w : ℕ → ℚ} {K : ℚ} (hw : Balanced w K) {L A j b : ℕ}
    (hL : 32 ≤ L) (hA : 2 ≤ A) (hb : b ≤ 4*A*L) :
    (L:ℚ)^7 * (∑ q ∈ segment L j, (profile w (prefixSet L j b) q)^2/q)
      ≤ 550000*K^2*A^2 := by
  let P := prefixSet L j b
  let S := sift (through (2^(L^4))) 0 (4*(2^j)^2)
  have he : (4:ℕ)*(2^j)^2 = 4^(j+1) := by
    rw [pow_succ' 4 j,← pow_mul 2 j 2,Nat.mul_comm j 2,pow_mul 2 2]; norm_num
  have hh : (∑ q ∈ segment L j, (profile w P q)^2/q) ≤
      (∑ q ∈ S, (profile w P q)^2) / (4:ℚ)^j := by
    rw [div_eq_mul_inv,sum_mul]
    have hs : segment L j ⊆ S := by
      unfold S
      rw [he]
      intro q hq
      obtain ⟨hl,hu⟩ := mem_filter.mp hq
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hl
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) h₁,h₂⟩,hu⟩
    refine le_trans (b := ∑ q ∈ segment L j, (profile w P q)^2*((4:ℚ)^j)⁻¹)
      ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
    refine sum_le_sum fun q hq => ?_
    have h₁ := (mem_Ioc.mp (mem_filter.mp hq).1).1
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by exact_mod_cast h₁.le)
  have h₀ : 0 < L := by omega
  have hu : 4 ≤ L^3 := le_trans (by decide : 4 ≤ 32^3) (Nat.pow_le_pow_left hL _)
  have huk : L^3 ≤ L^4 := Nat.pow_le_pow_right h₀ (by decide)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2^(L^4) < p ∧ 4^(L^3)*p.sqrt*L^3*L^4 ≤ 2^j := by
    obtain ⟨hl,hc⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hl
    exact ⟨h₂,(mem_Ioc.mp h₁).1,hc⟩
  have hm : size P ≤ 5*A := prefix_mass hL hA hb
  have hf := cofactor_energy hw hu huk (by positivity) P hP
    (by exact_mod_cast (show 1 ≤ 5*A by omega)) hm
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he' : ((2^j:ℕ):ℚ)^2 = 4^j := by
    rw [Nat.cast_pow,← pow_mul, Nat.mul_comm j 2,pow_mul]
    norm_num
  have hj : (L:ℚ)^7 * (∑ q ∈ S, (profile w P q)^2) ≤
      22000*K^2*4^j*(5*A)*size P := by
    rw [← he', show (L:ℚ)^7 = ((L^3:ℕ):ℚ)*((L^4:ℕ):ℚ) by push_cast; ring]
    exact hf
  exact hj.trans ((mul_le_mul_of_nonneg_left hm
    (show (0:ℚ) ≤ 22000*K^2*4^j*(5*A) by positivity)).trans_eq (by ring))

private def truncated (w : ℕ → ℚ) (L q : ℕ) :=
  profile w (rounded L (bucket L q)) q

private lemma segment_energy {w : ℕ → ℚ} {K : ℚ} (hw : Balanced w K) {L A j : ℕ}
    (hL : 32 ≤ L) (hA : 2 ≤ A) (hj : j < 2*A*L^4) :
    (L:ℚ)^7 * (∑ q ∈ segment L j, (truncated w L q)^2/q)
      ≤ 2750000*K^2*A^3*L := by
  let B := range (4*A*L+1)
  have hcmp : (∑ q ∈ segment L j, (truncated w L q)^2/q) ≤
      ∑ b ∈ B, ∑ q ∈ segment L j, (profile w (prefixSet L j b) q)^2/q := by
    rw [sum_comm]
    refine sum_le_sum fun q hq => ?_
    have hh := segment_sub hq
    have hh' : q ∈ cofactors (L^4) (4^(2*A*L^4)) := by
      obtain ⟨hl,hu⟩ := mem_filter.mp hh
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hl
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂.trans (Nat.pow_le_pow_right (by decide) hj)⟩,hu⟩
    have hb : bucket L q ∈ B := mem_range.mpr (Nat.lt_succ_iff.mpr (bucket_le hL hh'))
    unfold truncated
    rw [← prefix_exact hL hh]
    exact single_le_sum (f := fun b => (profile w (prefixSet L j b) q)^2/q)
      (fun _ _ => by positivity) hb
  refine (mul_le_mul_of_nonneg_left hcmp (by positivity)).trans ?_
  rw [mul_sum]
  have h₁ : 4*A*L+1 ≤ 5*A*L := by
    have h₂ : 0 < A*L := Nat.mul_pos (by omega) (by omega)
    rw [show 5*A*L = 4*A*L + A*L by ring]; omega
  calc
    _ ≤ ∑ _ ∈ B, 550000*K^2*A^2 :=
      sum_le_sum fun b hb => prefix_energy hw hL hA (Nat.lt_succ_iff.mp (mem_range.mp hb))
    _ = ((4*A*L+1:ℕ):ℚ) * (550000*K^2*A^2) := by rw [sum_const,nsmul_eq_mul]; simp [B]
    _ ≤ (5*A*L)*(550000*K^2*A^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) (by positivity)
    _ = _ := by ring

private lemma by_segments (L M : ℕ) (f : ℕ → ℚ) :
    (∑ q ∈ cofactors (L^4) (4^M), f q) = ∑ j ∈ range M, ∑ q ∈ segment L j, f q := by
  induction M with
  | zero => simp [cofactors,sift]
  | succ M ih =>
    rw [sum_range_succ,← ih]
    unfold cofactors segment sift
    simp only [sum_filter]
    exact (sum_Ioc_consecutive _ (one_le_pow₀ (by decide : 1 ≤ (4:ℕ)))
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ M))).symm

private lemma total_mass {L : ℕ} (hL : 32 ≤ L) (A : ℕ) :
    size (cofactors (L^4) (4^(2*A*L^4))) ≤ 24*A := by
  have h₀ : 0 < L := by omega
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < L^4 by positivity)
  rw [size,by_segments,mul_sum]
  calc
    _ ≤ ∑ _ ∈ range (2*A*L^4), (12:ℚ) := sum_le_sum fun j _ => segment_mass hL j
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]; push_cast; ring

private lemma total_energy {w : ℕ → ℚ} {K : ℚ} (hw : Balanced w K) {L A : ℕ}
    (hL : 32 ≤ L) (hA : 2 ≤ A) :
    (L:ℚ)^2 * (∑ q ∈ cofactors (L^4) (4^(2*A*L^4)), (truncated w L q)^2/q)
      ≤ 5500000*K^2*A^4 := by
  have h₀ : 0 < L := by omega
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < L^5 by positivity)
  rw [← mul_assoc,← pow_add,by_segments,mul_sum]
  calc
    _ ≤ ∑ _ ∈ range (2*A*L^4), 2750000*K^2*A^3*L :=
      sum_le_sum fun j hj => segment_energy hw hL hA (mem_range.mp hj)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]; push_cast; ring

/-- Uniform smallness of the entire triangular rough-cofactor contribution.
The scale L can be made arbitrarily large at fixed A, K and target ε. -/
theorem cofactor_bound {w : ℕ → ℚ} {K ε : ℚ} (hw : Balanced w K) {L A : ℕ}
    (hL : 32 ≤ L) (hA : 2 ≤ A) (he : 0 < ε)
    (h₁ : 9*K ≤ ε*L) (h₂ : 5500000*K^2*A^4 ≤ ε^2*L^2) :
    (∑ q ∈ cofactors (L^4) (4^(2*A*L^4)), |profile w (multipliers (L^4) q) q|/q)
      ≤ 50*A*ε := by
  let S := cofactors (L^4) (4^(2*A*L^4))
  have h₀ : (0:ℚ) < L := by exact_mod_cast (show 0 < L by omega)
  have he' : (∑ q ∈ S, (truncated w L q)^2/q) ≤ ε^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos h₀)
    exact (total_energy hw hL hA).trans (h₂.trans_eq (mul_comm _ _))
  have ht (q : ℕ) (hq : q ∈ S) :
      |profile w (multipliers (L^4) q) q| ≤ 2*ε + (truncated w L q)^2/ε := by
    have hh := profile_gap hw hL hq
    have ha : 9*K/L ≤ ε := (div_le_iff₀ h₀).mpr h₁
    have hb : |truncated w L q| ≤ ε + (truncated w L q)^2/ε := by
      rw [← sub_le_iff_le_add',le_div_iff₀ he]
      nlinarith only [sq_nonneg (|truncated w L q|-ε),sq_abs (truncated w L q),
        sq_nonneg ε,sq_nonneg (truncated w L q)]
    unfold truncated at *
    linarith only [hh,ha,hb]
  calc
    _ ≤ ∑ q ∈ S, (2*ε*(1/(q:ℚ)) + (truncated w L q)^2/q*ε⁻¹) := by
      refine sum_le_sum fun q hq => ?_
      exact (div_le_div_of_nonneg_right (ht q hq) (Nat.cast_nonneg _)).trans_eq (by ring)
    _ = 2*ε*size S + (∑ q ∈ S, (truncated w L q)^2/q)*ε⁻¹ := by
      rw [sum_add_distrib,← mul_sum,← sum_mul,size]
    _ ≤ 2*ε*(24*A) + ε^2*ε⁻¹ := add_le_add
      (mul_le_mul_of_nonneg_left (total_mass hL A) (by positivity))
      (mul_le_mul_of_nonneg_right he' (by positivity))
    _ ≤ _ := by
      rw [show ε^2*ε⁻¹ = ε by field_simp]
      have hA' : (2:ℚ) ≤ A := by exact_mod_cast hA
      linarith only [mul_le_mul_of_nonneg_right hA' he.le,he]

end Legendre.Oscillation
