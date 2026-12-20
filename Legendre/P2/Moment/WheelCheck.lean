import Legendre.P2.Moment.Wheel

/-! Small integer receipts for the distinct 210-wheel primitives. -/

namespace Legendre.P2.Moment

open Finset
open scoped ArithmeticFunction.Moebius

/-- The labels in the 210 wheel. -/
def wheelLabels : List ℕ := [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210]

theorem mem_wheelLabels {s : ℕ} : s ∈ wheelLabels ↔ s ∣ 210 := by
  have h : ∀ s : Fin 211, s.val ∈ wheelLabels ↔ s.val ∣ 210 := by decide +kernel
  have hmem : wheelLabels.all (fun s => decide (s ≤ 210)) = true := by decide +kernel
  constructor
  · intro hs
    have hle : s ≤ 210 := of_decide_eq_true (List.all_eq_true.mp hmem s hs)
    exact (h ⟨s, Nat.lt_succ_of_le hle⟩).mp hs
  · intro hs
    exact (h ⟨s, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hs)⟩).mpr hs

private def wheelDivs (s : ℕ) : List ℕ := wheelLabels.filter (fun d => decide (d ∣ s))

private theorem wheelDivs_nodup (s : ℕ) : (wheelDivs s).Nodup :=
  List.Nodup.filter _ (by decide : wheelLabels.Nodup)

private theorem wheelDivs_toFinset {s : ℕ} (hs : s ∣ 210) : (wheelDivs s).toFinset = s.divisors := by
  have hs₀ := ne_zero_of_dvd_ne_zero (by decide : (210 : ℕ) ≠ 0) hs
  ext d
  simp only [wheelDivs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_wheelLabels,
    Nat.mem_divisors]
  exact ⟨fun hd => ⟨hd.2, hs₀⟩, fun hd => ⟨hd.1.trans hs, hd.1⟩⟩

private theorem wheelSum {s : ℕ} (hs : s ∣ 210) (f : ℕ → ℤ) :
    ∑ d ∈ s.divisors, f d = ((wheelDivs s).map f).sum := by
  rw [← wheelDivs_toFinset hs, List.sum_toFinset f (wheelDivs_nodup s)]

private def signedDivisor : ℕ → ℤ
  | 1 => 1
  | 2 => -2
  | 3 => -3
  | 5 => -5
  | 6 => 6
  | 7 => -7
  | 10 => 10
  | 14 => 14
  | 15 => 15
  | 21 => 21
  | 30 => -30
  | 35 => 35
  | 42 => -42
  | 70 => -70
  | 105 => -105
  | 210 => 210
  | _ => 0

private theorem signedDivisor_eq {d : ℕ} (hd : d ∣ 210) :
    signedDivisor d = (μ d : ℤ) * d := by
  have h : ∀ d : Fin 211, d.val ∣ 210 → signedDivisor d.val = (μ d.val : ℤ) * d.val := by
    decide +kernel
  exact h ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd

private def fastGroupedCoeff (s t d : ℕ) : ℤ :=
  ((wheelDivs s).map fun i =>
    ((wheelDivs t).map fun j =>
      if i.lcm j = d then signedDivisor i * signedDivisor j else 0).sum).sum

private theorem fastGroupedCoeff_eq {s t : ℕ} (hs : s ∣ 210) (ht : t ∣ 210) (d : ℕ) :
    fastGroupedCoeff s t d = groupedCoeff s t d := by
  unfold fastGroupedCoeff groupedCoeff
  rw [← wheelSum hs, sum_filter, sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [← wheelSum ht]
  refine sum_congr rfl fun j hj => ?_
  rw [signedDivisor_eq ((Nat.dvd_of_mem_divisors hi).trans hs),
    signedDivisor_eq ((Nat.dvd_of_mem_divisors hj).trans ht)]
  by_cases h : i.lcm j = d
  · simp only [ite_eq_left h]
    ring
  · simp only [ite_eq_right h]

private def preparedTerms (g w : ℕ) : List (ℕ × ℤ) :=
  (wheelDivs w).map fun d => (d, wheelCoeff g w d * (w/d : ℕ))

private def termCurvature (terms : List (ℕ × ℤ)) : ℤ := -(terms.map Prod.snd).sum

private def fastSegment (terms : List (ℕ × ℤ)) (c : ℤ) (j : ℕ) : ℤ × ℤ × ℤ :=
  ((terms.map fun (d,a) => a * (j%d : ℕ) * ((d : ℤ) - (j%d : ℕ))).sum,
    (terms.map fun (d,a) => a * ((d : ℤ) - 2*(j%d : ℕ))).sum,
    c)

private theorem fastSegment_eq {g w : ℕ} (hw : w ∣ 210) (hgw : g ∣ w) (j : ℕ) :
    fastSegment (preparedTerms g w) (termCurvature (preparedTerms g w)) j = segment g w j := by
  unfold fastSegment termCurvature preparedTerms segment
  rw [Nat.lcm_eq_right_iff_dvd.mpr hgw]
  simp only [wheelSum hw, List.map_map]
  rfl

private def checkQuadratic (lo hi : ℤ) (den : ℕ) (abc : ℤ × ℤ × ℤ) : Bool :=
  let (a,b,c) := abc
  decide (c ≤ 0 ∧ lo ≤ a ∧ lo ≤ a+b+c ∧ a*den ≤ hi ∧ (a+b+c)*den ≤ hi) &&
    (if 0 < b ∧ b < -2*c then
      decide ((a*(-(4*c))+b^2)*den ≤ hi*(-(4*c)))
    else true)

private theorem checkQuadratic_sound {lo hi : ℤ} {den : ℕ} (hden : 0 < den)
    {abc : ℤ × ℤ × ℤ} (h : checkQuadratic lo hi den abc = true) :
    abc.2.2 ≤ 0 ∧ (lo : ℚ) ≤ segmentLower abc ∧ segmentUpper abc ≤ (hi : ℚ)/den := by
  rcases abc with ⟨a,b,c⟩
  simp only [checkQuadratic, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hl₀, hl₁, hh₀, hh₁⟩, hv⟩ := h
  have hd : (0 : ℚ) < den := by exact_mod_cast hden
  refine ⟨hc, ?_, ?_⟩
  · exact le_min (by exact_mod_cast hl₀) (by exact_mod_cast hl₁)
  · unfold segmentUpper
    dsimp
    by_cases hb : (0 : ℤ) < b ∧ b < -2*c
    · have hb' : (0 : ℚ) < b ∧ (b : ℚ) < -2*c :=
        ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
      have hc' : (0 : ℚ) < -(4*(c : ℚ)) := by linarith [hb'.1, hb'.2]
      simp only [ite_eq_left hb, decide_eq_true_eq] at hv
      rw [ite_eq_left hb']
      have he : (a : ℚ) - (b : ℚ)^2/(4*c) = (a * (-(4*c)) + b^2)/(-(4*c)) := by
        rw [add_div, mul_div_cancel_right₀ _ hc'.ne', div_neg, sub_eq_add_neg]
      rw [he]
      apply (div_le_div_iff₀ hc' hd).mpr
      exact_mod_cast hv
    · have hb' : ¬ ((0 : ℚ) < b ∧ (b : ℚ) < -2*c) :=
        fun h => hb ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      rw [ite_eq_right hb']
      exact max_le ((le_div_iff₀ hd).mpr (by exact_mod_cast hh₀))
        ((le_div_iff₀ hd).mpr (by exact_mod_cast hh₁))

/-- Exact extrema and the prepared integral terms of one canonical primitive. -/
structure WheelReceipt where
  lower : ℤ
  upperNumerator : ℤ
  upperDenominator : ℕ
  curvature : ℤ
  terms : List (ℕ × ℤ)

def WheelReceipt.bounds (r : WheelReceipt) : ℚ × ℚ :=
  ((r.lower : ℚ), (r.upperNumerator : ℚ)/r.upperDenominator)

/-- Check the local coefficients once and only the segments meeting the first half-period. -/
def checkWheelReceipt (g w : ℕ) (r : WheelReceipt) : Bool :=
  decide (0 < r.upperDenominator ∧ r.terms = preparedTerms g w ∧
      r.curvature = termCurvature r.terms) &&
    (wheelDivs w).all (fun d => decide (wheelCoeff g w d = fastGroupedCoeff g w d)) &&
    (List.range (w/2+1)).all fun j =>
      checkQuadratic r.lower r.upperNumerator r.upperDenominator (fastSegment r.terms r.curvature j)

theorem checkWheelReceipt_sound {g w : ℕ} (hg : g ∣ 210) (hw : w ∣ 210) (hgw : g ∣ w)
    {r : WheelReceipt} (h : checkWheelReceipt g w r = true) (x y : ℝ) :
    |pairPrimitive g w x - pairPrimitive g w y| ≤
      (((r.bounds.2-r.bounds.1) / (2 * (w : ℚ)) : ℚ) : ℝ) := by
  have hg₀ := ne_zero_of_dvd_ne_zero (by decide : (210 : ℕ) ≠ 0) hg
  have hw₀ := ne_zero_of_dvd_ne_zero (by decide : (210 : ℕ) ≠ 0) hw
  have hwg := Nat.lcm_eq_right_iff_dvd.mpr hgw
  simp only [checkWheelReceipt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hden, hterms, hcurvature⟩, hcoeff⟩, hrows⟩ := h
  have hc : coefficientsOK g w = true := by
    unfold coefficientsOK
    apply List.all_eq_true.mpr
    intro d _
    rw [hwg]
    by_cases hd : d ∈ w.divisors
    · have hm : d ∈ wheelDivs w :=
        List.mem_toFinset.mp ((wheelDivs_toFinset hw).symm ▸ hd)
      rw [ite_eq_left hd, decide_eq_true_eq, ← fastGroupedCoeff_eq hg hw]
      exact of_decide_eq_true (List.all_eq_true.mp hcoeff d hm)
    · rw [ite_eq_right hd]
  have hs (j : ℕ) (hj : j ≤ g.lcm w / 2) :
      (segment g w j).2.2 ≤ 0 ∧ r.bounds.1 ≤ segmentLower (segment g w j) ∧
        segmentUpper (segment g w j) ≤ r.bounds.2 := by
    rw [hwg] at hj
    have hrow := List.all_eq_true.mp hrows j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
    rw [hcurvature, hterms, fastSegment_eq hw hgw] at hrow
    exact checkQuadratic_sound hden hrow
  simpa only [hwg, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using
    wheel_oscillation_half hg₀ hw₀ hc hs x y

private theorem pairSum_move_coprime {u a b : ℕ} (hu : Squarefree u)
    (ha : u.Coprime a) (hb : u.Coprime b) (f : ℕ → ℝ) :
    Selberg.pairSum (u*a) b f = Selberg.pairSum a (u*b) f := by
  induction u using Nat.strong_induction_on generalizing a b with
  | _ u ih =>
    by_cases h₁ : u = 1
    · simp only [h₁, one_mul]
    let p := u.minFac
    let v := u/p
    have hp : p.Prime := Nat.minFac_prime h₁
    have he : p*v = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
    have hvlt : v < u := Nat.div_lt_self (Nat.pos_of_ne_zero hu.ne_zero) hp.one_lt
    obtain ⟨hpv, _, hv⟩ := Nat.squarefree_mul_iff.mp (he.symm ▸ hu)
    obtain ⟨hpa, hva⟩ := Nat.coprime_mul_iff_left.mp (he.symm ▸ ha)
    obtain ⟨hpb, hvb⟩ := Nat.coprime_mul_iff_left.mp (he.symm ▸ hb)
    have hpav : v.Coprime (p*a) := (Nat.coprime_mul_iff_left.mpr ⟨hpv, hva.symm⟩).symm
    have hn₁ : ¬ p ∣ a := hp.coprime_iff_not_dvd.mp hpa
    have hn₂ : ¬ p ∣ v*b :=
      hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mpr ⟨hpv.symm, hpb.symm⟩).symm
    calc
      _ = Selberg.pairSum (v*(p*a)) b f := by
        rw [← he, mul_assoc, mul_left_comm p v a]
      _ = Selberg.pairSum (p*a) (v*b) f := ih v hvlt hv hpav hvb
      _ = Selberg.pairSum a (p*(v*b)) f := by
        rw [Selberg.pairSum_prime_left hp hn₁ hn₂, Selberg.pairSum_comm a (p*(v*b)),
          Selberg.pairSum_prime_left hp hn₂ hn₁, Selberg.pairSum_comm (v*b) a f,
          Selberg.pairSum_comm (v*b) a (fun m => f (p*m))]
      _ = _ := by rw [← mul_assoc, he]

/-- The primitive depends only on the overlap and union of the two squarefree labels. -/
theorem pairPrimitive_canonical {s t : ℕ} (hs : Squarefree s) (ht : Squarefree t) (x : ℝ) :
    pairPrimitive s t x = pairPrimitive (s.gcd t) (s.lcm t) x := by
  let g := s.gcd t
  let u := s/g
  have hgu : g*u = s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s t)
  have hgsq : Squarefree (g*u) := hgu.symm ▸ hs
  have hcop := Nat.coprime_of_squarefree_mul hgsq
  have hut : u.Coprime t := Nat.coprime_div_gcd_of_squarefree hs ht.ne_zero
  have hpos : 0 < g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right ht.ne_zero)
  have hprod : u*t = s.lcm t := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      g*(u*t) = s*t := by rw [← mul_assoc, hgu]
      _ = g * s.lcm t := (Nat.gcd_mul_lcm s t).symm
  have hmove := pairSum_move_coprime hgsq.of_mul_right hcop.symm hut
    (fun m => (m : ℝ) * primitive (x/m))
  unfold pairPrimitive
  simpa only [mul_comm u g, hgu, hprod] using hmove

end Legendre.P2.Moment
