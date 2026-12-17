import Legendre.TripleRoot

/-! # Computing the cofactor charge

A short child interval can discard all but a small wheel. For long
intervals the signed profile has a sharper majorant. Both bounds are
converted into a charge per binary logarithm, rounded upwards.
-/
namespace Legendre.Triple.Block
open Finset Rough Repeated WeightedShell WeightedLabels Profile

private theorem wheel_ok {k b : ℕ} (h : sane k b) (v : ℕ) :
    let w := wheel k v
    w.1 ≤ k ∧ (through (2^w.1)).card ≤ w.2.1 ∧
      1000*density (through (2^w.1)) ≤ w.2.2 := by
  have hk : 4 ≤ k := by unfold sane at h; omega
  unfold wheel
  split_ifs
  all_goals exact ⟨by dsimp; omega,by decide +kernel⟩

private theorem rounded (a : ℕ) {d : ℕ} (hd : 0 < d) : a ≤ (a/d+1)*d := by
  rw [add_mul,one_mul]
  exact (Nat.lt_div_mul_add hd).le

private theorem direct_cost {k b j v a c : ℕ} {x : ℚ} (h : sane k b) (hj : 0 < j)
    (ha : aligned a c x) (hx : 2^v ≤ x) :
    (sift (through (2^k)) a c).card*(1000*(v:ℚ)) ≤
      direct k v j * (j:ℚ) * (x*density (through (2^k))) := by
  let w := wheel k v
  have hx0 : 0 ≤ x := (by positivity : (0:ℚ) ≤ 2^v).trans hx
  obtain ⟨h0,h1,h2⟩ := wheel_ok h v
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2) h0
  have hs := short_upper ha hu
  have hr : (2:ℚ)^((through (2^w.1)).card-1) ≤ 2^(w.2.1-1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right h1 1)
  have h3 : 1000*((sift (through (2^k)) a c).card:ℚ)*2^v ≤
      x*((w.2.2:ℚ)*2^v + 1000*2^(w.2.1-1)) := by
    change 1000*density (through (2^w.1)) ≤ (w.2.2:ℚ) at h2
    have hh := hs.trans (add_le_add le_rfl hr)
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : (0:ℚ) ≤ 2^v),
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ x*2^v),
      mul_le_mul_of_nonneg_right hx (by positivity : (0:ℚ) ≤ 2^(w.2.1-1))]
  have h4 : 1000*(v:ℚ)*((w.2.2:ℚ)*2^v + 1000*2^(w.2.1-1)) ≤
      (direct k v j:ℚ)*(base k * (2:ℚ)^v * j) := by
    have hv := base_pos h
    exact_mod_cast rounded (1000*v*(w.2.2*2^v+1000*2^(w.2.1-1)))
      (by positivity : 0 < base k * 2^v * j)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1000*(2:ℚ)^v)
  linarith only [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1000*(v:ℚ)),
    mul_le_mul_of_nonneg_left h4 hx0,
    mul_le_mul_of_nonneg_left (base_le h)
      (by positivity : 0 ≤ (direct k v j:ℚ)*2^v*j*x)]

private theorem smooth_cap {l v j : ℕ} (hl : 0 < l) (hv : 0 < v) (hj : 0 < j) :
    (1+upper ((v:ℚ)/(7/5*l)))*(1000*v) ≤ (smooth l v j:ℚ)*j := by
  have hl' : 0 < (l:ℚ) := by exact_mod_cast hl
  have hv' : 0 < (v:ℚ) := by exact_mod_cast hv
  have hc : ((v:ℚ)/(7/5*l) ≤ 4) ↔ 5*v ≤ 28*l := by
    rw [div_le_iff₀ (by positivity : 0 < 7/5*(l:ℚ))]
    have hh : ((5:ℚ)*v ≤ 28*l) ↔ 5*v ≤ 28*l := by exact_mod_cast Iff.rfl
    exact Iff.trans ⟨fun h => by linarith,fun h => by linarith⟩ hh
  simp only [upper,hc,smooth]
  split_ifs
  · have hh : (1+(5/((v:ℚ)/(7/5*l))-1))*(1000*v) = 7000*l := by field_simp; ring
    rw [hh]
    exact_mod_cast rounded (7000*l) hj
  · have hh : (1+256/((v:ℚ)/(7/5*l))^5)*(1000*v) =
        1000*(3125*(v:ℚ)^5+4302592*(l:ℚ)^5)/(3125*(v:ℚ)^4) := by field_simp; ring
    rw [hh,div_le_iff₀ (by positivity),mul_assoc]
    exact_mod_cast rounded (1000*(3125*v^5+4302592*l^5)) (by positivity : 0 < j*(3125*v^4))

private theorem quote_cost {k b v a c : ℕ} {x : ℚ} (h : sane k b) (hv : 0 < v) (hv' : v < b)
    (ha : aligned a c x) (hx : 2^v ≤ x) :
    (sift (through (2^k)) a c).card*(1000*(v:ℚ)) ≤
      quote k b v * ((b-v:ℕ):ℚ) * (x*density (through (2^k))) := by
  have hj : 0 < b-v := by omega
  have hd := direct_cost h hj ha hx
  rw [quote]
  split_ifs with hk
  · rcases min_choice (direct k v (b-v)) (smooth (k-1) v (b-v)) with he|he
    · rwa [he]
    rw [he]
    have hx0 : 0 ≤ x := (by positivity : (0:ℚ) ≤ 2^v).trans hx
    have hm : 0 ≤ x*density (through (2^k)) :=
      mul_nonneg hx0 (density_pos (fun _ f => (mem_filter.mp f).2)).le
    have h1 := (signed hk _ _ _ _ hv ha hx).1
    rw [discrepancy,← Nat.cast_one (R := ℚ),← Nat.cast_sub (by omega : 1 ≤ k)] at h1
    have h2 := smooth_cap (by omega : 0 < k-1) hv hj
    linarith only [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1000*(v:ℚ)),
      mul_le_mul_of_nonneg_right h2 hm]
  exact hd

theorem child {n k b p : ℕ} (h : sane k b) (hn : 2^b ≤ n)
    (hp : p ∈ shell k b) :
    (((clean n (2^k)).filter (p ∣ ·)).card:ℚ)*(1000*(fee b p:ℚ)) ≤
      (quote k b (fee b p):ℚ) * (Nat.log 2 p / (p:ℚ)) * main n k := by
  have hn0 := lt_of_lt_of_le (by positivity : 0 < 2^b) hn
  have hm := main_pos hn0 k
  have hp0 := (mem_filter.mp hp).2.pos
  have hq0 : 0 < (p:ℚ) := by exact_mod_cast hp0
  by_cases hv : 0 < fee b p
  case neg =>
    rw [show fee b p = 0 by omega,Nat.cast_zero,mul_zero,mul_zero]
    positivity
  have hj : k ≤ Nat.log 2 p :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  have hx : (2:ℚ)^(fee b p) ≤ 2*n/p := by
    rw [le_div_iff₀ hq0]
    have h1 : 2^(fee b p)*p ≤ 2*n := calc
      _ ≤ 2^(fee b p)*2^(Nat.log 2 p+1) :=
        Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
      _ = 2^(b+1) := by
        rw [← pow_add]
        congr 1
        unfold fee at *
        omega
      _ ≤ 2*n := by rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ hn
    exact_mod_cast h1
  have hvb : fee b p < b := by unfold sane at h; unfold fee at *; omega
  have h1 := quote_cost h hv hvb (aligned_div (aligned_square n) hp0) hx
  rw [show b-fee b p = Nat.log 2 p by unfold fee at *; omega] at h1
  have h2 : (((clean n (2^k)).filter (p ∣ ·)).card:ℚ) ≤
      (sift (through (2^k)) (n^2/p) ((n^2+2*n)/p)).card := by
    have hsub : clean n (2^k) ⊆ sift (through (2^k)) (n^2) (n^2+2*n) :=
      filter_subset _ _
    exact_mod_cast (card_le_card (filter_subset_filter (p ∣ ·) hsub)).trans (quotient_card hp0)
  refine (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1000*(fee b p:ℚ))).trans
    (h1.trans_eq ?_)
  unfold main
  ring

end Legendre.Triple.Block
