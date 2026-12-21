import Legendre.P2.Smooth.Discharge.Wheel.CountAtom
import Legendre.P2.Smooth.Discharge.Wheel.MaskTariff

namespace Legendre.P2.Smooth.Wheel

open Classical Finset Greaves PackedScan

structure RawTerm where
  divisor : ℕ
  coefficient : ℤ
  bound : ℕ
  /-- Upper span index plus one, or `0` for none. -/
  up : ℕ
  /-- Lower span index plus one, or `0` for none. -/
  down : ℕ
  deriving Inhabited

structure RawLPRun where
  width : ℕ
  cap : ℕ
  terms : List RawTerm

def RawLPRun.support (r : RawLPRun) : Finset ℕ := (r.terms.map RawTerm.divisor).toFinset

def RawLPRun.entry (r : RawLPRun) (d : ℕ) : RawTerm :=
  (r.terms.find? fun t => t.divisor == d).getD default

def rawTermAtom (B d : ℕ) (lam : ℤ) (v : ℕ) : CountAtom :=
  if lam < 0 then ⟨true,true,B/d,v⟩ else ⟨true,false,(B+d-1)/d,v⟩

def RawLPRun.atom (r : RawLPRun) (d : ℕ) : CountAtom :=
  rawTermAtom r.width d (r.entry d).coefficient (r.entry d).bound

/-- The divisors that occur in LP rows, each with the packed indicator
vector of the products `maskEs` that it divides. -/
structure MaskTable where
  entries : List (ℕ × ℕ)
  tgt : ℕ

def MaskTable.ok (T : MaskTable) : Bool :=
  (T.entries.all fun en =>
    decide (0 < en.1 ∧ en.1.Coprime modulus19 ∧ Squarefree en.1 ∧
      en.1.primeFactors ⊆ extraPrimes) &&
    fieldsEq maskBase (divInd en.1) maskEs en.2) &&
  fieldsEq maskBase (fun e => if e = 1 then 1 else 0) maskEs T.tgt

theorem MaskTable.ok_sound {T : MaskTable} (h : T.ok = true) :
    (∀ en ∈ T.entries, (0 < en.1 ∧ en.1.Coprime modulus19 ∧ Squarefree en.1 ∧
      en.1.primeFactors ⊆ extraPrimes) ∧ en.2 = packVal maskBase (maskEs.map (divInd en.1))) ∧
    T.tgt = packVal maskBase (maskEs.map fun e => if e = 1 then 1 else 0) := by
  simp only [MaskTable.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun en hen => ?_, fieldsEq_sound _ _ h.2⟩
  have h1 := h.1 en hen
  exact ⟨h1.1, fieldsEq_sound _ _ h1.2⟩

def MaskTable.chi (T : MaskTable) (d : ℕ) : Option ℕ :=
  (T.entries.find? fun en => en.1 == d).map Prod.snd

theorem MaskTable.chi_spec {T : MaskTable} {d c : ℕ} (h : T.chi d = some c) :
    ∃ en ∈ T.entries, en.1 = d ∧ en.2 = c := by
  unfold MaskTable.chi at h
  cases hf : T.entries.find? (fun en => en.1 == d) with
  | none => simp [hf] at h
  | some en =>
    rw [hf] at h
    have hc : en.2 = c := Option.some.inj h
    exact ⟨en, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, hc⟩

def packTerms (T : MaskTable) : List RawTerm → Option (ℕ × ℕ)
  | [] => some (0, 0)
  | t :: ts =>
    match T.chi t.divisor, packTerms T ts with
    | some c, some (p, n) =>
      some (p + t.coefficient.toNat * c, n + (-t.coefficient).toNat * c)
    | _, _ => none

def increasingDiv : ℕ → List RawTerm → Bool
  | _, [] => true
  | a, t :: ts => decide (a < t.divisor) && increasingDiv t.divisor ts

theorem increasingDiv_sound : ∀ (ts : List RawTerm) (a : ℕ), increasingDiv a ts = true →
    (ts.map RawTerm.divisor).Nodup ∧ ∀ t ∈ ts, a < t.divisor := by
  intro ts
  induction ts with
  | nil => intro a _; exact ⟨List.nodup_nil, by simp⟩
  | cons t ts ih =>
    intro a h
    simp only [increasingDiv, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hn, hlt⟩ := ih t.divisor h.2
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, hn⟩
      obtain ⟨s, hs, hse⟩ := List.mem_map.mp hmem
      have := hlt s hs
      omega
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact h.1
      · exact h.1.trans (hlt s hs)

theorem maskEs_length : maskEs.length = 1024 := by decide +kernel

def RawLPRun.maskOK (T : MaskTable) (r : RawLPRun) : Bool :=
  match packTerms T r.terms with
  | none => false
  | some (P, N) =>
    decide ((r.terms.map fun t => t.coefficient.natAbs).sum + 1 < maskBase) &&
      fieldsLe maskBase 1024 P (N + T.tgt)

def RawLPRun.check (T : MaskTable) (r : RawLPRun) : Bool :=
  increasingDiv 0 r.terms &&
  decide ((r.terms.map fun t => t.coefficient * (t.bound : ℤ)).sum < (r.cap : ℤ)+1) &&
  r.maskOK T

/-- `RawLPRun.check` from the packed sums given as literals. Passing `packTerms` to
`fieldsLe` unevaluated makes the kernel rebuild the packed words at every field. -/
theorem RawLPRun.check_of_pack {T : MaskTable} {r : RawLPRun} {P N : ℕ}
    (hinc : increasingDiv 0 r.terms = true)
    (hobj : decide ((r.terms.map fun t => t.coefficient * (t.bound : ℤ)).sum < (r.cap : ℤ)+1) = true)
    (hpack : packTerms T r.terms = some (P, N))
    (hw : decide ((r.terms.map fun t => t.coefficient.natAbs).sum + 1 < maskBase) = true)
    (hf : fieldsLe maskBase 1024 P (N + T.tgt) = true) : r.check T = true := by
  simp only [RawLPRun.check, RawLPRun.maskOK, hinc, hobj, hpack, hw, hf, Bool.and_self]

theorem packTerms_spec {T : MaskTable} (hT : T.ok = true) :
    ∀ (ts : List RawTerm) (P N : ℕ), packTerms T ts = some (P, N) →
      (P = packVal maskBase (maskEs.map fun e =>
          (ts.map fun t => t.coefficient.toNat * divInd t.divisor e).sum) ∧
       N = packVal maskBase (maskEs.map fun e =>
          (ts.map fun t => (-t.coefficient).toNat * divInd t.divisor e).sum)) ∧
      ∀ t ∈ ts, ∃ en ∈ T.entries, en.1 = t.divisor := by
  intro ts
  induction ts with
  | nil =>
    intro P N h
    simp only [packTerms, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    subst h2
    refine ⟨⟨?_, ?_⟩, by simp⟩ <;> simp [packVal_replicate_zero]
  | cons t ts ih =>
    intro P N h
    simp only [packTerms] at h
    cases hc : T.chi t.divisor with
    | none => simp [hc] at h
    | some c =>
      cases hr : packTerms T ts with
      | none => simp [hc, hr] at h
      | some pn =>
        obtain ⟨p, n⟩ := pn
        simp only [hc, hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hP, hN⟩ := h
        obtain ⟨⟨ihP, ihN⟩, ihE⟩ := ih p n hr
        obtain ⟨en, hen, hd, hcc⟩ := MaskTable.chi_spec hc
        have hchi : c = packVal maskBase (maskEs.map (divInd t.divisor)) := by
          rw [← hcc, ← hd]
          exact ((MaskTable.ok_sound hT).1 en hen).2
        subst hP
        subst hN
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp only [List.map_cons, List.sum_cons]
          rw [packVal_map_add, packVal_map_mul, ← ihP, ← hchi]
          ring
        · simp only [List.map_cons, List.sum_cons]
          rw [packVal_map_add, packVal_map_mul, ← ihN, ← hchi]
          ring
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact ⟨en, hen, hd⟩
          · exact ihE s hs

private theorem posSum_le (ts : List RawTerm) (e : ℕ) :
    (ts.map fun t => t.coefficient.toNat * divInd t.divisor e).sum ≤
      (ts.map fun t => t.coefficient.natAbs).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    have hi : divInd t.divisor e ≤ 1 := by
      unfold divInd
      split <;> omega
    have h1 : t.coefficient.toNat * divInd t.divisor e ≤ t.coefficient.natAbs :=
      (Nat.mul_le_mul_left _ hi).trans (by omega)
    omega

private theorem negSum_le (ts : List RawTerm) (e : ℕ) :
    (ts.map fun t => (-t.coefficient).toNat * divInd t.divisor e).sum ≤
      (ts.map fun t => t.coefficient.natAbs).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    have hi : divInd t.divisor e ≤ 1 := by
      unfold divInd
      split <;> omega
    have h1 : (-t.coefficient).toNat * divInd t.divisor e ≤ t.coefficient.natAbs :=
      (Nat.mul_le_mul_left _ hi).trans (by omega)
    omega

private theorem sumIdent (ts : List RawTerm) (e : ℕ) :
    (ts.map fun t => if t.divisor ∣ e then t.coefficient else 0).sum =
      ((ts.map fun t => t.coefficient.toNat * divInd t.divisor e).sum : ℕ) -
      ((ts.map fun t => (-t.coefficient).toNat * divInd t.divisor e).sum : ℕ) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    by_cases h : t.divisor ∣ e <;> simp [divInd, h]
    omega

private theorem majorant_core {ts : List RawTerm} {m e : ℕ} {z : ℝ}
    (hS : ((if e = 1 then 1 else 0 : ℕ) : ℤ) ≤
      (ts.map fun t => if t.divisor ∣ e then t.coefficient else 0).sum)
    (hdiv : ∀ t ∈ ts, (t.divisor ∣ e ↔ t.divisor ∣ m)) (hR : Rough m z → e = 1) :
    (if Rough m z then (1 : ℤ) else 0) ≤
      (ts.map fun t => if t.divisor ∣ m then t.coefficient else 0).sum := by
  have hcongr : (ts.map fun t => if t.divisor ∣ e then t.coefficient else 0) =
      ts.map fun t => if t.divisor ∣ m then t.coefficient else 0 :=
    List.map_congr_left fun t ht => by simp only [hdiv t ht]
  rw [hcongr] at hS
  by_cases hRough : Rough m z
  · rw [ite_eq_left hRough]
    have he1 := hR hRough
    rw [ite_eq_left he1] at hS
    simpa using hS
  · rw [ite_eq_right hRough]
    exact (Nat.cast_nonneg _).trans hS

theorem RawLPRun.term_spec {T : MaskTable} (hT : T.ok = true) {r : RawLPRun}
    (h : r.maskOK T = true) : ∀ t ∈ r.terms, 0 < t.divisor ∧ t.divisor.Coprime modulus19 ∧
      Squarefree t.divisor ∧ t.divisor.primeFactors ⊆ extraPrimes := by
  unfold RawLPRun.maskOK at h
  cases hp : packTerms T r.terms with
  | none => simp [hp] at h
  | some pn =>
    obtain ⟨p, n⟩ := pn
    intro t ht
    obtain ⟨en, hen, hd⟩ := (packTerms_spec hT r.terms p n hp).2 t ht
    rw [← hd]
    exact ((MaskTable.ok_sound hT).1 en hen).1

theorem RawLPRun.majorant {T : MaskTable} (hT : T.ok = true) {r : RawLPRun}
    (hmask : r.maskOK T = true) {z : ℝ} (hz : 62 ≤ z) {m : ℕ} (hm : 0 < m) :
    (if Rough m z then (1 : ℤ) else 0) ≤
      (r.terms.map fun t => if t.divisor ∣ m then t.coefficient else 0).sum := by
  have hspec := RawLPRun.term_spec hT hmask
  unfold RawLPRun.maskOK at hmask
  cases hp : packTerms T r.terms with
  | none => simp [hp] at hmask
  | some pn =>
    obtain ⟨p, n⟩ := pn
    rw [hp] at hmask
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmask
    obtain ⟨hsum, hle⟩ := hmask
    obtain ⟨⟨hP, hN⟩, _⟩ := packTerms_spec hT r.terms p n hp
    have hN' : n + T.tgt = packVal maskBase (maskEs.map fun e =>
        (r.terms.map fun t => (-t.coefficient).toNat * divInd t.divisor e).sum +
          (if e = 1 then 1 else 0)) := by
      rw [packVal_map_add, ← hN, ← (MaskTable.ok_sound hT).2]
    have hf : ∀ e ∈ maskEs, (r.terms.map fun t => t.coefficient.toNat * divInd t.divisor e).sum <
        maskBase := fun e _ => by
      have := posSum_le r.terms e
      omega
    have hg : ∀ e ∈ maskEs, (r.terms.map fun t => (-t.coefficient).toNat * divInd t.divisor e).sum +
        (if e = 1 then 1 else 0) < maskBase := fun e _ => by
      have := negSum_le r.terms e
      split <;> omega
    have hall := fieldsLe_sound maskEs hf hg p (n + T.tgt) hP hN'
      (by rw [maskEs_length]; exact hle)
    have hPrime : ∀ q ∈ extraPrimes, q.Prime := fun q hq => (extraPrimes_sound q hq).1
    have hmem : ∏ q ∈ extraPrimes.filter (· ∣ m), q ∈ maskEs :=
      prod_mem_subsetProducts extraList _ (Finset.filter_subset _ _)
    have key : (r.terms.map fun t => (-t.coefficient).toNat * divInd t.divisor
          (∏ q ∈ extraPrimes.filter (· ∣ m), q)).sum +
        (if (∏ q ∈ extraPrimes.filter (· ∣ m), q) = 1 then 1 else 0) ≤
        (r.terms.map fun t => t.coefficient.toNat * divInd t.divisor
          (∏ q ∈ extraPrimes.filter (· ∣ m), q)).sum := hall _ hmem
    refine majorant_core (e := ∏ q ∈ extraPrimes.filter (· ∣ m), q) ?_ ?_ ?_
    · rw [sumIdent]
      generalize (if (∏ q ∈ extraPrimes.filter (· ∣ m), q) = 1 then 1 else 0 : ℕ) = τ at key ⊢
      omega
    · intro t ht
      obtain ⟨_, _, hsq, hsub⟩ := hspec t ht
      exact dvd_filter_prod_iff hPrime hsq hsub
    · intro hR
      have hEmpty : extraPrimes.filter (· ∣ m) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨hqm, hqd⟩ := mem_filter.mp hq
        obtain ⟨hqp, hq61⟩ := extraPrimes_sound q hqm
        exact (rough_iff hm z).mp hR q
          (mem_primesIn.mpr ⟨hqp, Nat.cast_nonneg _,
            (Nat.cast_le.mpr hq61).trans_lt ((by norm_num : (61 : ℝ) < 62).trans_le hz)⟩) hqd
      rw [hEmpty, Finset.prod_empty]

theorem rough_coprime19 {z : ℝ} (hz : 62 ≤ z) {m : ℕ} (hm : 0 < m)
    (hR : Rough m z) : m.Coprime modulus19 := by
  rw [← wheel19_derivation,Nat.coprime_list_prod_right_iff]
  intro p hp
  rw [Nat.coprime_comm,(wheel19_primes p hp).coprime_iff_not_dvd]
  have h : ∀ p ∈ wheel19, p ≤ 19 := by decide +kernel
  have hpz : (p : ℝ) < z := by
    have h' : (p : ℝ) ≤ 19 := by exact_mod_cast h p hp
    exact h'.trans_lt ((by norm_num : (19 : ℝ) < 62).trans_le hz)
  exact (rough_iff hm z).mp hR p (mem_primesIn.mpr ⟨wheel19_primes p hp,Nat.cast_nonneg _,hpz⟩)

private theorem wheelCount_le_width (W u k : ℕ) : wheelCount W u k ≤ k := by
  unfold wheelCount
  exact (card_filter_le _ _).trans_eq (card_range _)

theorem rawAtom_bounds {B d v : ℕ} {lam : ℤ} (hd : 0 < d) (hc : d.Coprime modulus19)
    (h : (rawTermAtom B d lam v).Sound) (u : ℕ) :
    (if lam < 0 then v else 0) ≤ wheelMultipleCount modulus19 u B d ∧
    wheelMultipleCount modulus19 u B d ≤ (if lam < 0 then (B+d-1)/d else v) := by
  by_cases hs : lam < 0
  · simp only [rawTermAtom,ite_eq_left hs,CountAtom.Sound,CountAtom.modulus,ite_true] at h
    simpa only [ite_eq_left hs] using
      wheelMultipleCount_bounds hd hc h (fun u' => wheelCount_le_width modulus19 u' _)
  · simp only [rawTermAtom,ite_eq_right hs,CountAtom.Sound,CountAtom.modulus,ite_true] at h
    simpa only [ite_eq_right hs] using wheelMultipleCount_bounds hd hc (fun _ => Nat.zero_le _) h


theorem RawLPRun.entry_eq {r : RawLPRun} (hn : (r.terms.map RawTerm.divisor).Nodup)
    {t : RawTerm} (ht : t ∈ r.terms) : r.entry t.divisor = t := by
  have hx : ∀ (ts : List RawTerm), (ts.map RawTerm.divisor).Nodup → t ∈ ts →
      (ts.find? fun s => s.divisor == t.divisor).getD default = t := by
    intro ts
    induction ts with
    | nil => intro _ h; simp at h
    | cons s rest ih =>
      intro hn ht
      rw [List.map_cons, List.nodup_cons] at hn
      by_cases hs : s.divisor = t.divisor
      · have hst : s = t := by
          rcases List.mem_cons.mp ht with h | h
          · exact h.symm
          · exact absurd (List.mem_map.mpr ⟨t, h, hs.symm⟩) hn.1
        subst hst
        simp
      · have hb : (s.divisor == t.divisor) = false := beq_false_of_ne hs
        have ht' : t ∈ rest := by
          rcases List.mem_cons.mp ht with h | h
          · exact (hs (by rw [h])).elim
          · exact h
        simp only [List.find?_cons, hb]
        exact ih hn.2 ht'
  exact hx r.terms hn ht

private theorem RawLPRun.sum_support {r : RawLPRun} (hn : (r.terms.map RawTerm.divisor).Nodup)
    (F : ℕ → ℤ) : ∑ d ∈ r.support, F d = (r.terms.map fun t => F t.divisor).sum := by
  rw [RawLPRun.support, List.sum_toFinset _ hn, List.map_map]
  rfl

/-- A row checks the integer LP objective and the primal mask inequality.
Its directed counts are supplied by the shared all-translate atoms. -/
theorem RawLPRun.sound {T : MaskTable} (hT : T.ok = true) {r : RawLPRun}
    (h : r.check T = true)
    (hAtoms : ∀ t ∈ r.terms, (rawTermAtom r.width t.divisor t.coefficient t.bound).Sound)
    {z : ℝ} (hz : 62 ≤ z) (u : ℕ) :
    blockCount z u r.width ≤ r.cap := by
  simp only [RawLPRun.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hinc, hobj⟩, hmask⟩ := h
  obtain ⟨hn, _⟩ := increasingDiv_sound r.terms 0 hinc
  have hspec := RawLPRun.term_spec hT hmask
  let w (d : ℕ) := (r.entry d).coefficient
  let v (d : ℕ) := (r.entry d).bound
  let lo d := if w d < 0 then v d else 0
  let hi d := if w d < 0 then (r.width+d-1)/d else v d
  refine signedTariff_sound (W := modulus19) (D := 1) r.support w lo hi ?_ ?_ ?_ ?_
  · intro m hm hR
    exact rough_coprime19 hz ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1) hR
  · intro m hm _
    have hm0 : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1
    rw [RawLPRun.sum_support hn]
    have hc : (r.terms.map fun t => if t.divisor ∣ m then w t.divisor else 0) =
        r.terms.map fun t => if t.divisor ∣ m then t.coefficient else 0 :=
      List.map_congr_left fun t ht => by simp only [w, RawLPRun.entry_eq hn ht]
    rw [hc, Nat.cast_one]
    exact RawLPRun.majorant hT hmask hz hm0
  · intro d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have he := RawLPRun.entry_eq hn ht
    obtain ⟨h0, hcop, _, _⟩ := hspec t ht
    have hb := rawAtom_bounds h0 hcop (hAtoms t ht) u
    simpa only [lo, hi, w, v, he] using hb
  · have he (d : ℕ) : (if 0 ≤ w d then (hi d : ℤ) else lo d) = v d := by
      by_cases hd : 0 ≤ w d
      · simp only [hi,ite_eq_left hd,ite_eq_right (not_lt_of_ge hd)]
      · simp only [lo,ite_eq_right hd,ite_eq_left (lt_of_not_ge hd)]
    rw [RawLPRun.sum_support hn]
    have hc : (r.terms.map fun t =>
        w t.divisor * (if 0 ≤ w t.divisor then (hi t.divisor : ℤ) else lo t.divisor)) =
        r.terms.map fun t => t.coefficient * (t.bound : ℤ) := by
      refine List.map_congr_left fun t ht => ?_
      have e1 : r.entry t.divisor = t := RawLPRun.entry_eq hn ht
      rw [he t.divisor]
      simp only [w, v, e1]
    rw [hc]
    simpa only [Nat.cast_one, one_mul] using hobj

end Legendre.P2.Smooth.Wheel
