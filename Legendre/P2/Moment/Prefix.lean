import Legendre.P2.Moment.Price
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Vector.Basic

/-! Integer recurrence for the rounded dyadic prefix caps. -/

namespace Legendre.P2.Moment

open Finset

/-- The 16 classes, in increasing order of their divisor of 210. -/
def classLabel : Fin 16 → ℕ := ![1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210]

/-- Index a label by its gcd with the wheel. -/
def classIndex (k : ℕ) : Fin 16 :=
  match k.gcd 210 with
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 5 => 3
  | 6 => 4
  | 7 => 5
  | 10 => 6
  | 14 => 7
  | 15 => 8
  | 21 => 9
  | 30 => 10
  | 35 => 11
  | 42 => 12
  | 70 => 13
  | 105 => 14
  | _ => 15

theorem classLabel_index (k : ℕ) : classLabel (classIndex k) = k.gcd 210 := by
  have h : ∀ g : Fin 211, g.val ∣ 210 → classLabel (classIndex g.val) = g.val := by
    decide +kernel
  have hg : k.gcd 210 ∣ 210 := Nat.gcd_dvd_right _ _
  have hgg : (k.gcd 210).gcd 210 = k.gcd 210 := Nat.gcd_eq_left hg
  have he : classIndex (k.gcd 210) = classIndex k := by simp only [classIndex, hgg]
  have := h ⟨k.gcd 210, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hg)⟩ hg
  simpa only [he] using this

/-- Rounded-up integer weight of a label, with zero on nonsquarefree labels. -/
def scaledWeight (k : ℕ) : ℕ :=
  if Squarefree k then
    ⌈(2^24 : ℚ) * (∏ p ∈ k.primeFactors, (1 + (p : ℚ)^2)) / k.totient⌉₊
  else 0

/-- Integer multiple of the rational kernel. The scale is its common denominator. -/
def scaledKernel (i j : Fin 16) : ℕ :=
  ((52812500 : ℚ) * signedKernel (classLabel i) (classLabel j)).num.toNat

/-- Direct definition of the integer mass of a prefix. -/
def prefixMass (n : ℕ) (i : Fin 16) : ℕ :=
  ∑ k ∈ range (n+1) with classIndex k = i, scaledWeight k

theorem prefixMass_succ (n : ℕ) (i : Fin 16) :
    prefixMass (n+1) i = prefixMass n i +
      (if i = classIndex (n+1) then scaledWeight (n+1) else 0) := by
  unfold prefixMass
  simp only [sum_filter, sum_range_succ, eq_comm]

/-- Values that must be carried between checked blocks. -/
structure PrefixState where
  value : ℕ
  response : List.Vector ℕ 16
  deriving DecidableEq

private def responseOf (K : Fin 16 → Fin 16 → ℕ) (f : Fin 16 → ℕ) (i : Fin 16) : ℕ :=
  ∑ j, K i j * f j

def prefixForm (K : Fin 16 → Fin 16 → ℕ) (f : Fin 16 → ℕ) : ℕ :=
  ∑ i, f i * responseOf K f i

/-- Update the kernel form and its 16 linear coefficients after adding a checked mass. -/
def PrefixState.addWeight (K : Fin 16 → Fin 16 → ℕ) (i : Fin 16) (w : ℕ)
    (st : PrefixState) : PrefixState :=
  ⟨st.value + w * (2 * st.response.get i + w * K i i),
    List.Vector.ofFn (fun j => st.response.get j + w * K j i)⟩

/-- Update the reference state using the exact weight of the next label. -/
def PrefixState.step (K : Fin 16 → Fin 16 → ℕ) (k : ℕ) (st : PrefixState) : PrefixState :=
  st.addWeight K (classIndex k) (scaledWeight k)

private theorem responseOf_add_single (K : Fin 16 → Fin 16 → ℕ) (f : Fin 16 → ℕ)
    (i j : Fin 16) (w : ℕ) :
    responseOf K (fun z => f z + if z = i then w else 0) j = responseOf K f j + w*K j i := by
  simp only [responseOf, mul_add, sum_add_distrib]
  congr 1
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, mul_comm]

private theorem form_add_single (K : Fin 16 → Fin 16 → ℕ) (symm : ∀ i j, K i j = K j i)
    (f : Fin 16 → ℕ) (i : Fin 16) (w : ℕ) :
    prefixForm K (fun z => f z + if z = i then w else 0) =
      prefixForm K f + w * (2 * responseOf K f i + w * K i i) := by
  unfold prefixForm
  simp only [responseOf_add_single, add_mul, mul_add, sum_add_distrib]
  have h₁ : (∑ j : Fin 16, f j * (w * K j i)) = w * responseOf K f i := by
    rw [responseOf, mul_sum]
    exact sum_congr rfl fun j _ => by rw [symm j i]; ring
  have h₂ : (∑ j : Fin 16, (if j = i then w else 0) * responseOf K f j) = w * responseOf K f i := by
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  have h₃ : (∑ j : Fin 16, (if j = i then w else 0) * (w * K j i)) = w * (w * K i i) := by
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rw [h₁, h₂, h₃]
  ring

/-- Recomputed reference state, used only to state correctness of the calculator. -/
def prefixReference (K : Fin 16 → Fin 16 → ℕ) (n : ℕ) : PrefixState :=
  ⟨prefixForm K (prefixMass n), List.Vector.ofFn (responseOf K (prefixMass n))⟩

theorem prefixReference_succ (K : Fin 16 → Fin 16 → ℕ) (symm : ∀ i j, K i j = K j i)
    (n : ℕ) : prefixReference K (n+1) = (prefixReference K n).step K (n+1) := by
  simp only [prefixReference, PrefixState.step, PrefixState.addWeight, List.Vector.get_ofFn]
  have he := funext (prefixMass_succ n)
  rw [he, form_add_single K symm]
  apply congrArg (PrefixState.mk _)
  apply List.Vector.ext
  intro j
  simp only [List.Vector.get_ofFn, responseOf_add_single]

private theorem classLabel_image :
    (univ : Finset (Fin 16)).image classLabel = (210 : ℕ).divisors := by decide +kernel

private theorem classLabel_injective : Function.Injective classLabel := by
  change ∀ i j : Fin 16, classLabel i = classLabel j → i = j
  decide +kernel

private theorem classIndex_label (i : Fin 16) : classIndex (classLabel i) = i := by
  have hd : classLabel i ∈ (210 : ℕ).divisors := by
    rw [← classLabel_image]
    exact mem_image_of_mem _ (mem_univ _)
  exact classLabel_injective ((classLabel_index (classLabel i)).trans
    (Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd)))

private theorem scaledKernel_rat (i j : Fin 16) :
    (scaledKernel i j : ℚ) = 52812500 * signedKernel (classLabel i) (classLabel j) := by
  have h : ∀ i j : Fin 16, (scaledKernel i j : ℚ) =
      52812500 * signedKernel (classLabel i) (classLabel j) := by decide +kernel
  exact h i j

private theorem le_scaledWeight {k : ℕ} (hk : Squarefree k) :
    (2^24 : ℝ) * Selberg.ampProd 1 k ≤ (scaledWeight k : ℝ) := by
  let q : ℚ := (2^24 : ℚ) * (∏ p ∈ k.primeFactors, (1+(p : ℚ)^2)) / k.totient
  have h := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil q)
  have hq : (q : ℝ) = (2^24 : ℝ) * Selberg.ampProd 1 k := by
    unfold q
    push_cast
    rw [mul_div_assoc, ← numerator, numerator_div_totient hk]
  rw [hq] at h
  rw [scaledWeight, ite_eq_left hk]
  simpa only [Rat.cast_natCast] using h

private theorem mass_le_prefix (D : Finset ℕ) {n : ℕ}
    (hD : ∀ k ∈ D, k ≤ n ∧ Squarefree k) (i : Fin 16) :
    (2^24 : ℝ) * supportClassMass D (classLabel i) ≤ prefixMass n i := by
  unfold supportClassMass prefixMass
  rw [mul_sum, Nat.cast_sum]
  refine (sum_le_sum fun k hk => le_scaledWeight (hD k (mem_filter.mp hk).1).2).trans ?_
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
  intro k hk
  obtain ⟨hkD, hkg⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hD k hkD).1),
    classLabel_injective ((classLabel_index k).trans hkg)⟩

private theorem reference_eq_form (n : ℕ) :
    ((prefixReference scaledKernel n).value : ℝ) = 52812500 *
      signedClassForm (fun s => (prefixMass n (classIndex s) : ℝ)) := by
  unfold prefixReference prefixForm responseOf signedClassForm signedClassPair
  simp only [Nat.cast_sum, Nat.cast_mul, mul_sum]
  rw [← classLabel_image, sum_image classLabel_injective.injOn]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_image classLabel_injective.injOn]
  refine sum_congr rfl fun j _ => ?_
  have h : (scaledKernel i j : ℝ) = 52812500 * (signedKernel (classLabel i) (classLabel j) : ℝ) := by
    exact_mod_cast scaledKernel_rat i j
  rw [classIndex_label, classIndex_label, h]
  ring

/-- The integer recurrence majorizes the true signed class form on every squarefree
subset of the prefix. The two factors of `2^24` account for rounding each label mass. -/
theorem signedClassForm_le_prefix (D : Finset ℕ) {n : ℕ}
    (hD : ∀ k ∈ D, k ≤ n ∧ Squarefree k) :
    signedClassForm (supportClassMass D) ≤
      (prefixReference scaledKernel n).value / (52812500 * (2^24)^2 : ℝ) := by
  have h₁ : ∀ s : ℕ, s ∣ 210 → (2^24 : ℝ)*supportClassMass D s ≤ prefixMass n (classIndex s) := by
    intro s hs
    have h := mass_le_prefix D hD (classIndex s)
    rwa [classLabel_index, Nat.gcd_eq_left hs] at h
  have h₀ : ∀ s : ℕ, s ∣ 210 → 0 ≤ (2^24 : ℝ)*supportClassMass D s := by
    intro s _
    exact mul_nonneg (by positivity) (sum_nonneg fun k _ => Selberg.ampProd_nonneg 1 k)
  have h := signedClassForm_mono h₀ h₁
  rw [signedClassForm_scale] at h
  rw [reference_eq_form, le_div_iff₀ (by positivity : (0 : ℝ) < 52812500 * (2^24)^2)]
  calc
    _ = 52812500 * ((2^24 : ℝ)^2 * signedClassForm (supportClassMass D)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

end Legendre.P2.Moment
