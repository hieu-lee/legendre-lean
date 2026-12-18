import Legendre.Maximal

/-!
# Rough multipliers in shells of unequal resolution

A prime p stripped from a composite pq must not exceed the least
prime factor of q. We truncate once, losing a short range of prime
exponents, then split the rest into annuli of exponentially increasing
width. Each annulus can use a sieve whose level grows with that width.
The prefix energy estimate controls the moving least-factor boundary.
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

private def segment (k j : ℕ) := sift (through (2^k)) (4^j) (4^(j+1))

private lemma segment_sub {k j q : ℕ} (h : q ∈ segment k j) :
    q ∈ cofactors k (4^(j+1)) := by
  obtain ⟨hl,hu⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hl
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt (one_le_pow₀ (by decide)) h₁,h₂⟩,hu⟩

private def stage (r j u : ℕ) :=
  (Ioc (2^(2^r)) (2^(2*j-(6*u+6*r)))).filter Nat.Prime

private def piece (r j h : ℕ) :=
  if h+2 = r then stage r j (2^r)
  else stage r j (2^(h+2)) \ stage r j (2^(h+3))

private lemma dyadic (j : ℕ) : (4:ℕ)^j = 2^(2*j) := by
  rw [pow_mul]
  norm_num

private lemma local_size {l n k : ℕ} (hk : 0 < k) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 2^k < p ∧ 2^l < p ∧ p ≤ 2^(l+n)) :
    (k:ℚ)*size P ≤ n+2 := by
  let a := max k l
  have ha : 0 < a := hk.trans_le (le_max_left _ _)
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ 2^a < p ∧ p ≤ 2^(a+n) := by
    obtain ⟨hh,h₁,h₂,h₃⟩ := hP p h
    refine ⟨hh,?_,h₃.trans (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (le_max_right _ _) _))⟩
    unfold a
    rcases le_total k l with ht|ht
    · rwa [max_eq_right ht]
    · rwa [max_eq_left ht]
  have h := FactorShell.reciprocal ha (Nat.le_add_right _ _) hp
  rw [le_div_iff₀ (by exact_mod_cast ha : (0:ℚ) < a),mul_comm] at h
  have hn : (a+n-a+2:ℕ) = n+2 := by omega
  rw [hn] at h
  exact (mul_le_mul_of_nonneg_right (show (k:ℚ) ≤ a by exact_mod_cast le_max_left k l)
    (show 0 ≤ size P by unfold size; positivity)).trans (by push_cast at h; exact h)

private def rounded (r j q : ℕ) := (stage r j 4).filter
  (fun p => Nat.log 2 p < Nat.log 2 q.minFac)

private lemma rounded_le {r q M : ℕ} (hq : q ∈ cofactors (2^r) M) (j : ℕ) :
    rounded r j q ⊆ multipliers (2^r) q := by
  intro p hp
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_filter.mp ha
  have hf := Nat.minFac_prime (cofactor_min hq).1.ne'
  have he := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hu.ne_zero).mp hb
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hl).1,
    he.le.trans (Nat.pow_log_le_self _ hf.ne_zero)⟩,hu⟩

private lemma discarded {r j q : ℕ} (hq : q ∈ cofactors (2^r) (4^(j+1))) :
    ((2^r:ℕ):ℚ)*size (multipliers (2^r) q \ rounded r j q) ≤ 29+6*r := by
  let b := Nat.log 2 q.minFac
  let m := 2*j-(6*4+6*r)
  let l := min (b-1) m
  have hc := cofactor_min hq
  have hb : b ≤ 2*(j+1) := by
    have hh := Nat.log_mono_right (b:=2) ((Nat.minFac_le (show 0 < q by omega)).trans hc.2.2)
    rwa [dyadic,Nat.log_pow (by decide : 1 < 2)] at hh
  have hb' : 1 ≤ b := by
    exact (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans
      (Nat.le_log_of_pow_le (by decide : 1 < 2) hc.2.1.le)
  have hl : q.minFac ≤ 2^(l+(27+6*r)) := by
    refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q.minFac).le.trans
      (Nat.pow_le_pow_right (by decide) ?_)
    change b+1 ≤ l+(27+6*r)
    unfold l m
    omega
  have hs (p : ℕ) (hp : p ∈ multipliers (2^r) q \ rounded r j q) :
      p.Prime ∧ 2^(2^r) < p ∧ 2^l < p ∧ p ≤ 2^(l+(27+6*r)) := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hh,hb₀⟩ := mem_filter.mp ha
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hh
    refine ⟨hb₀,h₁,lt_of_not_ge (fun he => hn ?_),h₂.trans hl⟩
    have hp' := Nat.log_mono_right (b:=2) he
    rw [Nat.log_pow (by decide : 1 < 2)] at hp'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,he.trans
      (Nat.pow_le_pow_right (by decide) (min_le_right _ _))⟩,hb₀⟩,
      show Nat.log 2 p < b by unfold l at hp'; omega⟩
  exact (local_size (by positivity) hs).trans_eq (by push_cast; ring)

private def approximate (w : ℕ → ℚ) (g r q : ℕ) :=
  front w g (stage r (Nat.log 4 (q-1)) 4) q

private lemma profile_gap {w : ℕ → ℚ} {K ε : ℚ} (hw : Bounded w K) (g : ℕ) {r q M : ℕ}
    (hε : K*(29+6*r) ≤ ε*2^r) (hq : q ∈ cofactors (2^r) M) :
    |profile w g (multipliers (2^r) q) q| ≤ |approximate w g r q| + ε := by
  let j := Nat.log 4 (q-1)
  let P := multipliers (2^r) q
  let B := rounded r j q
  have hq' : q ∈ cofactors (2^r) (4^(j+1)) := by
    have hh : q-1 < 4^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) _
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(cofactor_min hq).1,by omega⟩,(mem_filter.mp hq).2⟩
  have hd : profile w g P q - profile w g B q = profile w g (P \ B) q :=
    (sum_sdiff_eq_sub (rounded_le hq j)).symm
  have hh : |profile w g (P \ B) q| ≤ ε := by
    calc
      _ ≤ K*size (P \ B) := by
        unfold profile size
        rw [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
        rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) p),mul_one_div]
        exact div_le_div_of_nonneg_right (hw.bounded _) (Nat.cast_nonneg _)
      _ ≤ ε := by
        apply le_of_mul_le_mul_right _ (show (0:ℚ) < 2^r by positivity)
        rw [mul_assoc,mul_comm (size _)]
        have hh := discarded hq'
        rw [Nat.cast_pow,Nat.cast_ofNat] at hh
        exact (mul_le_mul_of_nonneg_left hh hw.nonneg).trans hε
  change |profile w g P q| ≤ |profile w g B q| + _
  rw [← sub_add_cancel (profile w g P q) (profile w g B q),hd,add_comm]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hh)

private lemma segment_mass {k : ℕ} (hk : 1000000 ≤ k) (j : ℕ) :
    (k:ℚ)*size (segment k j) ≤ 12 := by
  by_cases hh : (segment k j).Nonempty
  · obtain ⟨q,hq⟩ := hh
    have hc := cofactor_min (segment_sub hq)
    have h₁ : 2^k ≤ 4^(j+1) :=
      (hc.2.1.le.trans (Nat.minFac_le (by omega))).trans hc.2.2
    have h₃ : 2^k ≤ (2^k:ℕ)^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have hu := sifted_upper 0 hk h₁ h₃
    rw [zero_add] at hu
    have hle : size (segment k j) ≤ (sift (through (2^k)) 0 (4^(j+1))).card / (4:ℚ)^j := by
      calc
        _ ≤ ∑ _ ∈ segment k j, 1/(4:ℚ)^j := by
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
    refine (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    push_cast at hu
    rw [pow_succ (4:ℚ) j] at hu
    linarith only [hu,show (0:ℚ) ≤ 4^j by positivity]
  · simp [size,not_nonempty_iff_eq_empty.mp hh]

private lemma stage_spacing {r j u p D g : ℕ} (hg : g ≤ 2^r)
    (hD : D ≤ 2^r) (hp : p ∈ stage r j u) :
    4^u*p.sqrt*u*(2^r)*g*D ≤ 2^j := by
  obtain ⟨hl,hu⟩ := mem_filter.mp hp
  have hh := (mem_Ioc.mp hl).2
  have hc : 6*u+6*r ≤ 2*j := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),pow_zero] at hh
    exact hu.one_lt.not_ge hh
  have he : p.sqrt*2^(3*u+3*r) ≤ 2^j := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,← pow_mul 2 (3*u+3*r) 2,← pow_mul 2 j 2,
      show (3*u+3*r)*2 = 6*u+6*r by ring,Nat.mul_comm j 2]
    refine (Nat.mul_le_mul_right _ ((Nat.sqrt_le' p).trans hh)).trans_eq ?_
    rw [← pow_add,Nat.sub_add_cancel hc]
  calc
    _ ≤ 4^u*p.sqrt*2^u*(2^r)*2^r*2^r := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        Nat.lt_two_pow_self.le)) hg) hD
    _ = p.sqrt*2^(3*u+3*r) := by
      rw [dyadic,show 3*u+3*r = (2*u+u)+r+r+r by ring,
        pow_add 2 (2*u+u+r+r) r,
        pow_add 2 (2*u+u+r) r,pow_add 2 (2*u+u) r,pow_add 2 (2*u) u]
      ring
    _ ≤ _ := he

private lemma piece_sub {r j h : ℕ} : piece r j h ⊆ stage r j (2^(h+2)) := by
  unfold piece
  split_ifs with hh
  · rw [hh]
  · exact sdiff_subset

private lemma prime_cap {r j A : ℕ} (hj : j < 2*A*2^r) (u : ℕ)
    (p : ℕ) (hp : p ∈ stage r j u) : p ≤ 2^(4*A*2^r) := by
  exact (mem_Ioc.mp (mem_filter.mp hp).1).2.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.sub_le _ _).trans ((Nat.mul_le_mul_left 2 hj.le).trans_eq (by ring))))

private lemma piece_mass {r j A : ℕ} (hA : 2 ≤ A) (hj : j < 2*A*2^r) (h : ℕ) :
    ((2^r:ℕ):ℚ)*size (piece r j h) ≤ 8*A*↑(2^(h+2):ℕ) := by
  let k := (2:ℕ)^r
  let u := (2:ℕ)^(h+2)
  have hk : 0 < k := by unfold k; positivity
  by_cases he : h+2 = r
  · have hs (p : ℕ) (hp : p ∈ piece r j h) :
        p.Prime ∧ 2^k < p ∧ 2^0 < p ∧ p ≤ 2^(0+4*A*k) := by
      obtain ⟨hl,hu⟩ := mem_filter.mp (piece_sub hp)
      rw [pow_zero,zero_add]
      exact ⟨hu,(mem_Ioc.mp hl).1,hu.one_lt,prime_cap hj _ _ (piece_sub hp)⟩
    rw [he]
    refine (local_size (l:=0) (n:=4*A*k) hk hs).trans ?_
    have ha := Nat.mul_le_mul_right k hA
    have hh : 4*A*k+2 ≤ 8*A*k := by rw [Nat.mul_assoc 4 A,Nat.mul_assoc 8 A]; omega
    exact_mod_cast hh
  · let l := 2*j-(6*(2^(h+3))+6*r)
    have hs (p : ℕ) (hp : p ∈ piece r j h) :
        p.Prime ∧ 2^k < p ∧ 2^l < p ∧ p ≤ 2^(l+6*u) := by
      rw [piece,ite_eq_right he] at hp
      obtain ⟨hh,hno⟩ := mem_sdiff.mp hp
      obtain ⟨hl,hu⟩ := mem_filter.mp hh
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hl
      refine ⟨hu,ha,lt_of_not_ge (fun h' => hno
        (mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,h'⟩,hu⟩)),hb.trans (Nat.pow_le_pow_right (by decide) ?_)⟩
      unfold l u
      rw [pow_succ 2 (h+2)]
      omega
    refine (local_size hk hs).trans ?_
    have ha := Nat.mul_le_mul_right u hA
    have hh : 6*u+2 ≤ 8*A*u := by
      have hu : 0 < u := by unfold u; positivity
      rw [Nat.mul_assoc 8 A]
      omega
    exact_mod_cast hh

private lemma piece_sum (w : ℕ → ℚ) (g : ℕ) {r : ℕ} (hr : 2 ≤ r) (j q : ℕ) :
    front w g (stage r j 4) q =
      ∑ h ∈ range (r-2+1), front w g (piece r j h) q := by
  let F (i : ℕ) := front w g (stage r j (2^(i+2))) q
  have hdiff (h : ℕ) (hh : h ∈ range (r-2)) :
      front w g (piece r j h) q = F h - F (h+1) := by
    have hl := mem_range.mp hh
    rw [piece,ite_eq_right (by omega)]
    have hs : stage r j (2^(h+3)) ⊆ stage r j (2^(h+2)) := by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_filter.mp hp
      obtain ⟨hc,hd⟩ := mem_Ioc.mp ha
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hc,hd.trans (Nat.pow_le_pow_right (by decide) ?_)⟩,hb⟩
      rw [pow_succ 2 (h+2)]
      omega
    let B (p : ℕ) := Nat.log 2 p < Nat.log 2 q.minFac
    have he : (stage r j (2^(h+2)) \ stage r j (2^(h+3))).filter B =
        (stage r j (2^(h+2))).filter B \ (stage r j (2^(h+3))).filter B := by
      ext p
      simp only [mem_sdiff,mem_filter]
      tauto
    unfold F front profile
    rw [he]
    exact sum_sdiff_eq_sub (filter_subset_filter _ hs)
  rw [sum_range_succ,sum_congr rfl hdiff,sum_range_sub' F,
    piece,ite_eq_left (Nat.sub_add_cancel hr)]
  have he : F (r-2) = front w g (stage r j (2^r)) q := by unfold F; rw [Nat.sub_add_cancel hr]
  rw [he,sub_add_cancel]
  rfl

private lemma piece_energy {w : ℕ → ℚ} {K : ℚ} {D : ℕ} (hw : Sparse w K D)
    {g r A j h : ℕ} (hg : 0 < g) (hg' : g ≤ 2^r) (hD : D ≤ 2^r) (hA : 2 ≤ A) (hr : r ≤ 2*A)
    (hj : j < 2*A*2^r) (hh : h+2 ≤ r) :
    (2:ℚ)^(2*r)*D * (∑ q ∈ segment (2^r) j, front w g (piece r j h) q ^ 2/q)
      ≤ 124416000*K^2*A^4 := by
  let k := (2:ℕ)^r
  let u := (2:ℕ)^(h+2)
  let H := 6*A+2
  let P := piece r j h
  let S := sift (through (2^k)) 0 (4*(2^j)^2)
  have he : (4:ℕ)*(2^j)^2 = 4^(j+1) := by
    rw [pow_succ' 4 j,← pow_mul 2 j 2,Nat.mul_comm j 2,pow_mul 2 2]; norm_num
  have hh : (∑ q ∈ segment k j, (front w g P q)^2/q) ≤
      (∑ q ∈ S, (front w g P q)^2) / (4:ℚ)^j := by
    rw [div_eq_mul_inv,sum_mul]
    have hs : segment k j ⊆ S := by
      unfold S
      rw [he]
      intro q hq
      obtain ⟨hl,hu⟩ := mem_filter.mp hq
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hl
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) h₁,h₂⟩,hu⟩
    refine le_trans (b := ∑ q ∈ segment k j, (front w g P q)^2*((4:ℚ)^j)⁻¹)
      ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
    refine sum_le_sum fun q hq => ?_
    have h₁ := (mem_Ioc.mp (mem_filter.mp hq).1).1
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by exact_mod_cast h₁.le)
  have hu : 4 ≤ u := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have huk : u ≤ k := Nat.pow_le_pow_right (by decide) (by omega)
  have hk : 0 < k := by unfold k; positivity
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2^k < p ∧ 4^u*p.sqrt*u*k*g*D ≤ 2^j := by
    obtain ⟨hl,hc⟩ := mem_filter.mp (piece_sub hp)
    exact ⟨hc,(mem_Ioc.mp hl).1,stage_spacing hg' hD (piece_sub hp)⟩
  have hH (p : ℕ) (hp : p ∈ P) : Nat.log 2 p < 2^H := by
    have hl := Nat.log_mono_right (b:=2) (prime_cap hj _ _ (piece_sub hp))
    rw [Nat.log_pow (by decide : 1 < 2)] at hl
    have hn : 4*A*2^r < 2^H := by
      calc
        _ < 4*2^A*2^r := by gcongr; exact Nat.lt_two_pow_self
        _ = (2:ℕ)^(2+A+r) := by rw [pow_add,pow_add]; norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold H; omega)
    exact hl.trans_lt hn
  have hm : (k:ℚ)*size P ≤ 8*A*u := piece_mass hA hj h
  have hc : size P ≤ 8*A := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hk : (0:ℚ)<k)
    rw [mul_comm _ ((8:ℚ)*A)]
    exact hm.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr huk) (by positivity))
  have hf := front_energy hw hg hu huk (by positivity) P hP hH
    (by exact_mod_cast (show 1 ≤ 8*A by omega)) hc
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he' : ((2^j:ℕ):ℚ)^2 = 4^j := by
    rw [Nat.cast_pow,← pow_mul, Nat.mul_comm j 2,pow_mul]
    norm_num
  have he'' : (2:ℚ)^(2*r) = (k:ℚ)^2 := by
    unfold k
    rw [Nat.cast_pow,Nat.cast_ofNat,Nat.mul_comm 2 r,pow_mul]
  have hi : ((H:ℚ)+1)^2 ≤ (9*(A:ℚ))^2 := by
    exact_mod_cast Nat.pow_le_pow_left (show H+1 ≤ 9*A by unfold H; omega) 2
  rw [he'] at hf
  rw [he'']
  apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0 < u by omega) : (0:ℚ) < u)
  calc
    _ = (k:ℚ) * (u*k*D * (∑ q ∈ S, front w g P q ^ 2)) := by ring
    _ ≤ (k:ℚ)*(((H:ℚ)+1)^2*(24000*K^2*4^j*(8*A))*size P) :=
      mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)
    _ = ((H:ℚ)+1)^2*(24000*K^2*4^j*(8*A))*(k*size P) := by ring
    _ ≤ (9*(A:ℚ))^2*(24000*K^2*4^j*(8*A))*(8*A*u) := by
      have hp : 0 ≤ size P := by unfold size; positivity
      gcongr
    _ = _ := by ring

private lemma segment_energy {w : ℕ → ℚ} {K : ℚ} {D : ℕ} (hw : Sparse w K D)
    {g r A j : ℕ} (hg : 0 < g) (hg' : g ≤ 2^r) (hD : D ≤ 2^r) (hA : 2 ≤ A) (hl : 2 ≤ r) (hr : r ≤ 2*A)
    (hj : j < 2*A*2^r) :
    (2:ℚ)^(2*r)*D * (∑ q ∈ segment (2^r) j, approximate w g r q ^ 2/q)
      ≤ 497664000*K^2*A^6 := by
  let S := segment (2^r) j
  let B := range (r-2+1)
  have hc : (B.card:ℚ) ≤ 2*A := by
    unfold B
    rw [card_range]
    exact_mod_cast (show r-2+1 ≤ 2*A by omega)
  have he (q : ℕ) (hq : q ∈ S) :
      approximate w g r q ^ 2 / q ≤ (B.card:ℚ) * (∑ h ∈ B, front w g (piece r j h) q ^ 2 / q) := by
    obtain ⟨hh,hu⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    have hj' : Nat.log 4 (q-1) = j :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
    unfold approximate
    rw [hj',piece_sum w g hl]
    simp only [div_eq_mul_inv,← sum_mul,← mul_assoc]
    have hs := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℚ)) (fun h => front w g (piece r j h) q)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hs
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  have hs := sum_le_sum he
  rw [← mul_sum,sum_comm (s:=S) (t:=B)] at hs
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rw [mul_left_comm _ (B.card:ℚ),mul_sum]
  calc
    _ ≤ (B.card:ℚ) * (∑ _ ∈ B, 124416000*K^2*A^4) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun h hh => ?_) (Nat.cast_nonneg _)
      have hh' := mem_range.mp hh
      exact piece_energy hw hg hg' hD hA hr hj (by omega)
    _ = (B.card:ℚ)^2 * (124416000*K^2*A^4) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ (2*(A:ℚ))^2 * (124416000*K^2*A^4) := by gcongr
    _ = _ := by ring

private lemma by_segments (k M : ℕ) (f : ℕ → ℚ) :
    (∑ q ∈ cofactors (k) (4^M), f q) = ∑ j ∈ range M, ∑ q ∈ segment k j, f q := by
  induction M with
  | zero => simp [cofactors,sift]
  | succ M ih =>
    rw [sum_range_succ,← ih]
    unfold cofactors segment sift
    simp only [sum_filter]
    exact (sum_Ioc_consecutive _ (one_le_pow₀ (by decide : 1 ≤ (4:ℕ)))
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ M))).symm

private lemma total_mass {k : ℕ} (hk : 1000000 ≤ k) (A : ℕ) :
    size (cofactors k (4^(2*A*k))) ≤ 24*A := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0 < k by omega) : (0:ℚ)<k)
  rw [size,by_segments,mul_sum]
  calc
    _ ≤ ∑ _ ∈ range (2*A*k), (12:ℚ) := sum_le_sum fun j _ => segment_mass hk j
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]; push_cast; ring

private lemma total_energy {w : ℕ → ℚ} {K : ℚ} {D : ℕ} (hw : Sparse w K D)
    {g r A : ℕ} (hg : 0 < g) (hg' : g ≤ 2^r) (hD : D ≤ 2^r) (hA : 2 ≤ A) (hl : 2 ≤ r) (hr : r ≤ 2*A) :
    (2:ℚ)^r*D * (∑ q ∈ cofactors (2^r) (4^(2*A*2^r)), approximate w g r q ^ 2/q)
      ≤ 995328000*K^2*A^7 := by
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 2^r by positivity)
  rw [← mul_assoc,← mul_assoc,← pow_add,← two_mul,by_segments,mul_sum]
  calc
    _ ≤ ∑ _ ∈ range (2*A*2^r), 497664000*K^2*A^6 :=
      sum_le_sum fun j hj => segment_energy hw hg hg' hD hA hl hr (mem_range.mp hj)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]; push_cast; ring

/-- Uniform smallness of the entire triangular rough-cofactor contribution.
D measures the prefix sparsity, r controls the roughness exponent 2^r. -/
theorem cofactor_bound {w : ℕ → ℚ} {K ε : ℚ} {D : ℕ} (hw : Sparse w K D) {g r A : ℕ}
    (hg : 0 < g) (hg' : g ≤ 2^r)
    (hD : 0 < D) (hD' : D ≤ 2^r) (hA : 2 ≤ A) (hl : 20 ≤ r) (hr : r ≤ 2*A)
    (he : 0 < ε) (h₁ : K*(29+6*r) ≤ ε*2^r) (h₂ : 995328000*K^2*A^7 ≤ ε^2*2^r*D) :
    (∑ q ∈ cofactors (2^r) (4^(2*A*2^r)), |profile w g (multipliers (2^r) q) q|/q)
      ≤ 50*A*ε := by
  let S := cofactors (2^r) (4^(2*A*2^r))
  have hk : 1000000 ≤ 2^r := (by decide : 1000000 ≤ 2^20).trans
    (Nat.pow_le_pow_right (by decide) hl)
  have he' : (∑ q ∈ S, (approximate w g r q)^2/q) ≤ ε^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ)<2^r*D by positivity)
    exact (total_energy hw hg hg' hD' hA (by omega) hr).trans (h₂.trans_eq (by ring))
  have ht (q : ℕ) (hq : q ∈ S) :
      |profile w g (multipliers (2^r) q) q| ≤ 2*ε + (approximate w g r q)^2/ε := by
    have hh := profile_gap hw.toBounded g h₁ hq
    have hb : |approximate w g r q| ≤ ε + (approximate w g r q)^2/ε := by
      rw [← sub_le_iff_le_add',le_div_iff₀ he]
      nlinarith only [sq_nonneg (|approximate w g r q|-ε),sq_abs (approximate w g r q),
        sq_nonneg ε,sq_nonneg (approximate w g r q)]
    linarith only [hh,hb]
  calc
    _ ≤ ∑ q ∈ S, (2*ε*(1/(q:ℚ)) + (approximate w g r q)^2/q*ε⁻¹) := by
      refine sum_le_sum fun q hq => ?_
      exact (div_le_div_of_nonneg_right (ht q hq) (Nat.cast_nonneg _)).trans_eq (by ring)
    _ = 2*ε*size S + (∑ q ∈ S, (approximate w g r q)^2/q)*ε⁻¹ := by
      rw [sum_add_distrib,← mul_sum,← sum_mul,size]
    _ ≤ 2*ε*(24*A) + ε^2*ε⁻¹ := add_le_add
      (mul_le_mul_of_nonneg_left (total_mass hk A) (by positivity))
      (mul_le_mul_of_nonneg_right he' (by positivity))
    _ ≤ _ := by
      rw [show ε^2*ε⁻¹ = ε by field_simp]
      have hA' : (2:ℚ) ≤ A := by exact_mod_cast hA
      linarith only [mul_le_mul_of_nonneg_right hA' he.le,he]

end Legendre.Oscillation
