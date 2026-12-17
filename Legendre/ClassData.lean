import Legendre.Buchstab
import Legendre.APDiscrepancy
import Legendre.AdaptiveClass
import Mathlib.Data.Nat.Totient

/-!
# Coprime masks on a reduced arithmetic progression

Choose one translated index interval for every eligible divisor.
Primes dividing the progression step never divide its labels; delete
them from every sieve mask, retaining the exact volume factor q/φ(q).
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough Legendre.Reciprocal

/-- Volume after deleting the primes dividing the modulus. -/
def classVolume (x q : ℕ) : ℚ := (x:ℚ)*q/q.totient

private theorem classVolume_ge (x : ℕ) {q : ℕ} (hq : 0 < q) :
    (x:ℚ) ≤ classVolume x q := by
  have hp : (0:ℚ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  exact (le_div_iff₀ hp).mpr (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.totient_le q) (Nat.cast_nonneg x))

private def mask (q z : ℕ) : Finset ℕ := through z \ q.primeFactors

private theorem mem_mask {q z p : ℕ} (hq : 0 < q) :
    p ∈ mask q z ↔ p ∈ through z ∧ Nat.Coprime p q := by
  rw [mask,mem_sdiff]
  refine and_congr_right fun h => ?_
  have hp := (mem_filter.mp h).2
  rw [hp.coprime_iff_not_dvd,Nat.mem_primeFactors]
  simp only [hp,true_and]
  exact ⟨fun h hd => h ⟨hd,hq.ne'⟩,fun h hd => h hd.1⟩

private theorem class_mass (x : ℕ) {q z : ℕ} (hq : 0 < q) (hz : q ≤ z) :
    x*density (mask q z) = classVolume x q*density (through z) := by
  have hsub : q.primeFactors ⊆ through z := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,(Nat.le_of_dvd hq hd).trans hz⟩,hp⟩
  have hprod : density (mask q z)*density q.primeFactors = density (through z) :=
    prod_sdiff hsub
  have he : (q.totient:ℚ) = q*density q.primeFactors := by
    simpa only [density,one_div] using Nat.totient_eq_mul_prod_factors q
  have hpos : (0:ℚ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [classVolume,← hprod]
  field_simp
  rw [he]
  ring

/-- The arithmetic transport and endpoint congruences used by every
cofactor bound in the progression. -/
structure ClassGrid (n a x q b c : ℕ) (f : ℕ → ℕ) : Prop where
  pos : 0 < q
  right : a+x*q ≤ n^2+2*n
  rep : c ≤ a
  gap : a < c+q
  lift : c ≤ q*b
  align : ∀ d : ℕ, 0 < d → d ≤ 2^(2*Nat.log 2 n) → Nat.Coprime d q → d ∣ q*b-c
  inj : Set.InjOn f (↑(Ioc b (b+x)) : Set ℕ)
  points : ∀ u ∈ Ioc b (b+x), f u ∈ Ioc a (a+x*q)
  labels : ∀ u ∈ Ioc b (b+x), ∀ p : ℕ, p.Prime → p ≤ 2^(2*Nat.log 2 n) →
    (p ∣ f u ↔ Nat.Coprime p q ∧ p ∣ u)

private theorem transport {n a x q b c z : ℕ} {f : ℕ → ℕ}
    (g : ClassGrid n a x q b c f) (hz : z ≤ 2^(2*Nat.log 2 n)) :
    ((Ioc b (b+x)).image f).filter (fun m => ∀ p ∈ through z, ¬p ∣ m) =
      (sift (mask q z) b (b+x)).image f := by
  ext m
  constructor
  · intro hm
    obtain ⟨him,hs⟩ := mem_filter.mp hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp him
    refine mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,?_⟩,rfl⟩
    intro p hp hd
    obtain ⟨hp,hq⟩ := (mem_mask g.pos).mp hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    exact hs p hp ((g.labels u hu p hp' ((mem_Ioc.mp hi).2.trans hz)).mpr ⟨hq,hd⟩)
  · intro hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    obtain ⟨hi,hs⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨mem_image.mpr ⟨u,hi,rfl⟩,?_⟩
    intro p hp hd
    obtain ⟨hl,hp'⟩ := mem_filter.mp hp
    obtain ⟨hq,hd⟩ := (g.labels u hi p hp' ((mem_Ioc.mp hl).2.trans hz)).mp hd
    exact hs p ((mem_mask g.pos).mpr ⟨hp,hq⟩) hd

private theorem transport_child {n a x q b c z p : ℕ} {f : ℕ → ℕ}
    (g : ClassGrid n a x q b c f) (hz : z ≤ 2^(2*Nat.log 2 n))
    (hp : p.Prime) (hl : z < p) (hu : p ≤ 2^(2*Nat.log 2 n)) :
    ((samples ((Ioc b (b+x)).image f) z).filter (p ∣ ·)).card ≤
      (sift (mask q z) (b/p) ((b+x)/p)).card := by
  have hsub : (samples ((Ioc b (b+x)).image f) z).filter (p ∣ ·) ⊆
      ((sift (mask q z) b (b+x)).filter (p ∣ ·)).image f := by
    intro m hm
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    obtain ⟨hh,_⟩ := mem_filter.mp hm
    rw [transport g hz] at hh
    obtain ⟨u,hu₀,rfl⟩ := mem_image.mp hh
    have hu' := (g.labels u (mem_filter.mp hu₀).1 p hp hu).mp hd
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu₀,hu'.2⟩,rfl⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  let S := mask q z
  have hs : primes S := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have hnot : p ∉ S := fun h =>
    (not_le_of_gt hl) (mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp h).1).1).2
  have he : sift (insert p S) b (b+x) = (sift S b (b+x)).filter (fun m => ¬p ∣ m) := by
    ext m
    simp only [sift, mem_filter, forall_mem_insert]
    exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
  have hv := sift_insert hs hp hnot b (b+x)
  rw [he] at hv
  have hw := card_filter_add_card_filter_not (s:=sift S b (b+x)) (fun m => p ∣ m)
  change ((sift S b (b+x)).filter (p ∣ ·)).card ≤ (sift S (b/p) ((b+x)/p)).card
  omega

private theorem class_data {k n a x r q b c : ℕ} {f : ℕ → ℕ}
    (hk : 1000000 ≤ k) (seg : Segment k n a x r) (g : ClassGrid n a x q b c f)
    (hqs : q ≤ 2^(1000*k)) :
    SieveData k n r ((Ioc b (b+x)).image f) (classVolume x q) := by
  let I := (Ioc b (b+x)).image f
  have hI : I ⊆ Ioc (n^2) (n^2+2*n) := by
    intro m hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,hh⟩ := mem_Ioc.mp (g.points _ hu)
    exact mem_Ioc.mpr ⟨seg.left.trans_lt hl,hh.trans g.right⟩
  have hvol := classVolume_ge x g.pos
  have hdeep := seg.deep
  refine ⟨hdeep,(Nat.cast_nonneg _).trans hvol,?_⟩
  intro l hlow hhigh
  let z := 2^(l*k)
  let S := mask q z
  let A := samples I z
  let M := classVolume x q*density (through z)
  have hlo : 1000*k ≤ l*k := Nat.mul_le_mul_right k hlow
  have hhi : l*k ≤ 4500*k := Nat.mul_le_mul_right k hhigh
  have hqz : q ≤ z := hqs.trans (Nat.pow_le_pow_right (by decide) hlo)
  have hz : z ≤ 2^(2*Nat.log 2 n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hMass : (x:ℚ)*density S = M := class_mass x g.pos hqz
  have hmain : (x:ℚ)*density (through z) ≤ M :=
    mul_le_mul_of_nonneg_right hvol (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have hS : ∀ p ∈ S, p.Prime ∧ p ≤ 2^(l*k) := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    exact ⟨hp,(mem_Ioc.mp hi).2⟩
  have hcop : ∀ p ∈ S, Nat.Coprime p q := fun _ h => ((mem_mask g.pos).mp h).2
  have hl : 40 ≤ l*k := by omega
  constructor
  · intro j hj hbound
    have hwidth : 2^(sieveCost (l*k) j) ≤ (x:ℚ) := by
      have hprod := Nat.mul_le_mul_right k hbound
      rw [add_mul] at hprod
      have h3 := Nat.mul_le_mul_right j hlow
      have hc := sieveCost_le (k := k) (L := l*k) (s := j) hk
        (Nat.mul_le_mul_right k (by omega : l ≤ 2^22)) (by omega)
      rw [show l*k*j = l*j*k by ring] at hc
      have hh := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show sieveCost (l*k) j ≤ 10000*k by omega)).trans seg.wide
      exact_mod_cast hh
    have hroot := (fine_profile _ hl j _ _ _ hj
      (aligned_add b x) hwidth S hS).1
    rw [hMass] at hroot
    have hsq := square_loss_on hlow hhigh hk seg hI
    let T := I.filter fun m => ∀ p ∈ through z, ¬p ∣ m
    have he : T.card = (sift S b (b+x)).card := by
      rw [show T = (sift S b (b+x)).image f from transport g hz]
      exact card_image_of_injOn fun _ hu _ hv he =>
        g.inj (mem_coe.mpr (mem_filter.mp hu).1) (mem_coe.mpr (mem_filter.mp hv).1) he
    change (T.card:ℚ) ≤ A.card + x*density (through z)/10000000 at hsq
    rw [he] at hsq
    change (1-fine_fee true j-1/10000000)*M ≤ A.card
    linarith only [hroot,hsq,hmain]
  intro j v u hj hv hadm P w hw
  have hv' : v ≤ 15000 := by
    have ht := seg.top
    have hvk : v*k ≤ 15000*k := by rcases hadm with h | h <;> omega
    exact Nat.le_of_mul_le_mul_right hvk (by omega)
  have hd : 2^(sieveCost (l*k) j) ≤ (2:ℕ)^(v*k) := by
    have hprod := Nat.mul_le_mul_right k hv
    rw [add_mul,mul_assoc 320] at hprod
    have h3 := Nat.mul_le_mul_right j hlow
    have hc := sieveCost_le (k := k) (L := l*k) (s := j) hk
      (Nat.mul_le_mul_right k (by omega : l ≤ 2^22)) (by omega)
    rw [show l*k*j = l*j*k by ring] at hc
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hu := (aggregate_profile_coprime q _ _ b x _ hl hj hd P w
    (fun p h => (hw p h).2.2.2.1) S hS hcop).2
  have hup : u ≤ 2*Nat.log 2 n := by unfold admissible at hadm; omega
  have hbound : (∑ p ∈ P, w p*(A.filter (p ∣ ·)).card) ≤ B b x P w 1 S := by
    unfold B
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hw p hp).2.2.2.1
    rw [mul_one]
    obtain ⟨hp,hl,hp',_⟩ := hw p hp
    exact_mod_cast transport_child g hz hp hl (hp'.trans (Nat.pow_le_pow_right (by decide) hup))
  refine (hbound.trans hu).trans ?_
  have he : (1+fine_fee false j)*(X x P w*density S) =
      (1+fine_fee false j)*M*(∑ p ∈ P, w p/p) := by
    rw [← hMass]
    unfold X
    ring
  rw [he]
  have hr := ap_divisor_remainder (k:=k) (w:=w) (by omega)
    seg.pos seg.left g.right seg.width g.pos g.rep g.gap g.lift
    g.align seg.top hadm (P:=P) (fun p hp => by
    obtain ⟨hp,hl,hp',_⟩ := hw p hp
    exact ⟨hp.one_lt,hp',hp.coprime_iff_not_dvd.mpr fun hd =>
      (not_le_of_gt (hqz.trans_lt hl)) (Nat.le_of_dvd g.pos hd)⟩)
    (fun p h => (hw p h).2.2.2.2)
  have hres := residue_loss x hlow hhigh hk
    ((Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans seg.low)
  exact add_le_add_right ((hr.trans hres).trans
    (div_le_div_of_nonneg_right hmain (by norm_num))) _

/-- The arithmetic and analytic sides of one progression use the same
translated sample. Its volume is xq/φ(q) rather than x. -/
theorem progression_data {k n a x r q u : ℕ} (hk : 1000000 ≤ k)
    (ha : n^2 ≤ a) (hb : a+x*q ≤ n^2+2*n) (hq : 0 < q) (hu : Nat.Coprime u q)
    (hx : n ≤ x*2^r) (hdeep : 20000*k+3*r ≤ 2*Nat.log 2 n) (ht : Nat.log 2 n ≤ 11000*k) :
    ∃ I : Finset ℕ, I ⊆ Ioc a (a+x*q) ∧ (∀ m ∈ I, m ≡ u [MOD q]) ∧
      SieveData k n r I (classVolume x q) := by
  have hn : 0 < n := by
    by_contra! h
    rw [show n=0 by omega,Nat.log_zero_right] at hdeep
    omega
  have hqs : q ≤ 2^(1000*k) := by
    have hx' : 0 < x := Nat.pos_of_mul_pos_right (hn.trans_le hx)
    apply Nat.le_of_mul_le_mul_left _ hx'
    calc
      _ ≤ 2*n := by omega
      _ ≤ 2*(x*2^r) := Nat.mul_le_mul_left _ hx
      _ = x*2^(r+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hqa : q ≤ a := by
    refine hqs.trans ((Nat.pow_le_of_le_log hn.ne' (by omega)).trans ?_)
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans ha
  have hseg : Segment k n a x r := ⟨hn,ha,
    (Nat.add_le_add_left (Nat.le_mul_of_pos_right x hq) a).trans hb,hx,hdeep,ht⟩
  obtain ⟨c,b,f,hc,hgap,hlift,hdiv,hinj,hf⟩ :=
    progression_grid x u (2^(2*Nat.log 2 n)) hq hqa hu
  have g : ClassGrid n a x q b c f := ⟨hq,hb,hc,hgap,hlift,hdiv,hinj,
    fun j hj => (hf j hj).1,fun j hj => (hf j hj).2.2⟩
  refine ⟨_,?_,?_,class_data hk hseg g hqs⟩
  · intro m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact (hf j hj).1
  · intro m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact (hf j hj).2.1

end Legendre.LinearSieve
