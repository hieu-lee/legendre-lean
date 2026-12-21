import Legendre.P2.Smooth.Discharge.Wheel.SignedTariff

namespace Legendre.P2.Smooth.Wheel

open Classical Finset Greaves

def extraList : List ℕ := [23,29,31,37,41,43,47,53,59,61]

def extraPrimes : Finset ℕ := extraList.toFinset

theorem extraPrimes_sound (p : ℕ) (hp : p ∈ extraPrimes) : p.Prime ∧ p ≤ 61 := by
  have h : ∀ q ∈ extraList, q.Prime ∧ q ≤ 61 := by decide +kernel
  exact h p (List.mem_toFinset.mp hp)

/-- Products of all sub-lists of a prime list, the empty product first. -/
def subsetProducts : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => subsetProducts ps ++ (subsetProducts ps).map (p * ·)

/-- Entry `i` of every packed mask vector belongs to the product `maskEs[i]`. -/
def maskEs : List ℕ := subsetProducts extraList

/-- Field width of the packed mask vectors. -/
abbrev maskBase : ℕ := 256

def divInd (d e : ℕ) : ℕ := if d ∣ e then 1 else 0

theorem prod_mem_subsetProducts (ps : List ℕ) :
    ∀ M : Finset ℕ, M ⊆ ps.toFinset → ∏ p ∈ M, p ∈ subsetProducts ps := by
  induction ps with
  | nil =>
    intro M hM
    have h0 : M = ∅ := by simpa using hM
    subst h0
    simp [subsetProducts]
  | cons p ps ih =>
    intro M hM
    by_cases hp : p ∈ M
    · have hsub : M.erase p ⊆ ps.toFinset := by
        intro x hx
        have hx' := Finset.mem_erase.mp hx
        have h := hM hx'.2
        rw [List.toFinset_cons, Finset.mem_insert] at h
        rcases h with h | h
        · exact absurd h hx'.1
        · exact h
      have hmem := ih _ hsub
      have e : ∏ x ∈ M, x = p * ∏ x ∈ M.erase p, x :=
        (Finset.mul_prod_erase M (fun x => x) hp).symm
      rw [e]
      simp only [subsetProducts, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, hmem, rfl⟩
    · have hsub : M ⊆ ps.toFinset := by
        intro x hx
        have h := hM hx
        rw [List.toFinset_cons, Finset.mem_insert] at h
        rcases h with h | h
        · exact absurd (h ▸ hx) hp
        · exact h
      simp only [subsetProducts, List.mem_append]
      exact Or.inl (ih M hsub)

private theorem prod_primes_dvd {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hd : ∀ p ∈ P, p ∣ m) :
    (∏ p ∈ P, p) ∣ m := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hnot ih =>
    have hpp := hP p (mem_insert_self _ _)
    have hpr (q : ℕ) (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ P, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hpp (hpr q hq)).mpr (fun heq => hnot (heq.symm ▸ hq))
    rw [prod_insert hnot]
    exact hcop.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih hpr (fun q hq => hd q (mem_insert_of_mem hq)))

theorem dvd_prod_iff {M : Finset ℕ} (hM : ∀ p ∈ M, p.Prime) {d : ℕ} (hd : Squarefree d) :
    d ∣ ∏ p ∈ M, p ↔ d.primeFactors ⊆ M := by
  constructor
  · intro h p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨q, hq, hpq⟩ := (_root_.Prime.dvd_finsetProd_iff hpp.prime (fun x => x)).mp (hpd.trans h)
    have hpe : p = q := (Nat.prime_dvd_prime_iff_eq hpp (hM q hq)).mp hpq
    rw [hpe]
    exact hq
  · intro h
    calc d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd).symm
      _ ∣ ∏ p ∈ M, p := Finset.prod_dvd_prod_of_subset _ _ _ h

/-- For a squarefree divisor supported on `P`, dividing the product of the
primes of `P` that divide `m` is the same as dividing `m`. -/
theorem dvd_filter_prod_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {m d : ℕ}
    (hd : Squarefree d) (hsub : d.primeFactors ⊆ P) :
    d ∣ ∏ p ∈ P.filter (· ∣ m), p ↔ d ∣ m := by
  rw [dvd_prod_iff (fun p hp => hP p (mem_filter.mp hp).1) hd]
  constructor
  · intro hs
    have hProd := prod_primes_dvd (m := m) (P := d.primeFactors)
      (fun p hp => (Nat.mem_primeFactors.mp hp).1)
      (fun p hp => (mem_filter.mp (hs hp)).2)
    simpa only [Nat.prod_primeFactors_of_squarefree hd] using hProd
  · intro hDiv p hp
    exact mem_filter.mpr ⟨hsub hp, (Nat.mem_primeFactors.mp hp).2.1.trans hDiv⟩

/-! ### Packed vectors

A vector of fields `f e` for `e ∈ es` is the number `packVal X (es.map f)`. Sums
of vectors are sums of numbers, so the mask inequality for all `2^10`
divisor products reduces to a handful of big-number additions and one
pass of `%`/`/` to compare fields. -/

def packVal (X : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + X * packVal X l

theorem packVal_replicate_zero (X n : ℕ) : packVal X (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, packVal, ih]

theorem packVal_map_add (X : ℕ) (es : List ℕ) (f g : ℕ → ℕ) :
    packVal X (es.map fun e => f e + g e) = packVal X (es.map f) + packVal X (es.map g) := by
  induction es with
  | nil => simp [packVal]
  | cons e es ih =>
    simp only [List.map_cons, packVal, ih]
    ring

theorem packVal_map_mul (X a : ℕ) (es : List ℕ) (f : ℕ → ℕ) :
    packVal X (es.map fun e => a * f e) = a * packVal X (es.map f) := by
  induction es with
  | nil => simp [packVal]
  | cons e es ih =>
    simp only [List.map_cons, packVal, ih]
    ring

theorem packVal_map_zero (X : ℕ) (es : List ℕ) : packVal X (es.map fun _ => 0) = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, packVal, ih, Nat.mul_zero, Nat.add_zero]

/-- Checks that `c` packs the fields `f e`, `e ∈ es`. -/
def fieldsEq (X : ℕ) (f : ℕ → ℕ) : List ℕ → ℕ → Bool
  | [], c => decide (c = 0)
  | e :: es, c => decide (c % X = f e) && fieldsEq X f es (c / X)

theorem fieldsEq_sound {X : ℕ} {f : ℕ → ℕ} :
    ∀ (es : List ℕ) (c : ℕ), fieldsEq X f es c = true → c = packVal X (es.map f) := by
  intro es
  induction es with
  | nil =>
    intro c h
    simpa only [fieldsEq, decide_eq_true_eq, List.map_nil, packVal] using h
  | cons e es ih =>
    intro c h
    simp only [fieldsEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.map_cons, packVal, ← h.1, ← ih _ h.2]
    exact (Nat.mod_add_div c X).symm

/-- Compares `n` fields of two packed vectors. -/
def fieldsLe (X : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, P, N => decide (N % X ≤ P % X) && fieldsLe X n (P / X) (N / X)

theorem fieldsLe_sound {X : ℕ} {f g : ℕ → ℕ} :
    ∀ (es : List ℕ), (∀ e ∈ es, f e < X) → (∀ e ∈ es, g e < X) →
    ∀ (P N : ℕ), P = packVal X (es.map f) → N = packVal X (es.map g) →
      fieldsLe X es.length P N = true → ∀ e ∈ es, g e ≤ f e := by
  intro es
  induction es with
  | nil => intro _ _ _ _ _ _ _ e he; simp at he
  | cons a es ih =>
    intro hf hg P N hP hN h e he
    have hfa := hf a (List.mem_cons_self ..)
    have hga := hg a (List.mem_cons_self ..)
    have hX : 0 < X := by omega
    simp only [List.map_cons, packVal] at hP hN
    have hP1 : P % X = f a := by
      rw [hP, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hfa
    have hN1 : N % X = g a := by
      rw [hN, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hga
    have hP2 : P / X = packVal X (es.map f) := by
      rw [hP, Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt hfa, Nat.zero_add]
    have hN2 : N / X = packVal X (es.map g) := by
      rw [hN, Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt hga, Nat.zero_add]
    simp only [List.length_cons, fieldsLe, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [hP1, hN1, hP2, hN2] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact ih (fun e he => hf e (List.mem_cons_of_mem _ he))
        (fun e he => hg e (List.mem_cons_of_mem _ he)) _ _ rfl rfl h.2 e he

end Legendre.P2.Smooth.Wheel
