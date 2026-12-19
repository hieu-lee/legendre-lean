-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/H23/ListScan.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Capacity.SieveData

/-! S9 §4. An alternative evaluator for the same 85 sieve levels. Two scans
of the old list walk in order, with a shift determined by the prime. -/

namespace Legendre.P2.Capacity

def listSieveStep (v : List SieveEntry) (p : ℕ) : List SieveEntry :=
  let s := sieveShift p
  (v.take s).map (fun z => ⟨0,z.hi⟩) ++
    (v.drop s).zipWith (fun z w => ⟨z.lo-(w.hi/p+1), z.hi-w.lo/p⟩) v

private theorem list_step_length (v : List SieveEntry) (p : ℕ) :
    (listSieveStep v p).length = v.length := by
  simp only [listSieveStep, List.length_append, List.length_map, List.length_zipWith,
    List.length_take, List.length_drop]
  omega

theorem list_step_eq (v : Array SieveEntry) (p : ℕ) (hv : v.size = 85) :
    listSieveStep v.toList p = (sieveStep v p).toList := by
  apply List.ext_getElem
  · simp [list_step_length,sieveStep,hv]
  · intro i hi _
    have hlen : i < v.size := by simpa [list_step_length] using hi
    have hL : i < v.toList.length := hlen
    simp only [Array.getElem_toList,sieveStep,Array.getElem_ofFn]
    simp only [listSieveStep, sieveEntryStep] at hi ⊢
    by_cases h : sieveShift p ≤ i
    · have htake : ((v.toList.take (sieveShift p)).map (fun z => (⟨0,z.hi⟩:SieveEntry))).length
          = sieveShift p := by simp [Nat.min_eq_left (h.trans hlen.le)]
      rw [List.getElem_append_right (htake.le.trans h)]
      simp only [List.getElem_zipWith, List.getElem_drop, Array.getElem_toList,
        ite_eq_left h, getElem!_pos v i hlen, getElem!_pos v (i-sieveShift p) (by omega),
        List.length_map, List.length_take, Array.length_toList, Nat.min_eq_left (h.trans hlen.le)]
      simp only [show sieveShift p + (i-sieveShift p) = i by omega]
    · have hprefix : i < ((v.toList.take (sieveShift p)).map (fun z => (⟨0,z.hi⟩:SieveEntry))).length := by
        simp [hlen, show i < sieveShift p by omega]
      rw [List.getElem_append_left hprefix]
      simp [h, getElem!_pos v i hlen]

theorem fold_sieveStep_of_list (ps : List ℕ) (v w : Array SieveEntry) (hv : v.size = 85)
    (hw : ps.foldl listSieveStep v.toList = w.toList) : ps.foldl sieveStep v = w := by
  suffices h : (ps.foldl sieveStep v).toList = ps.foldl listSieveStep v.toList by
    simpa using congrArg List.toArray (h.trans hw)
  clear hw
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, list_step_eq v p hv]
    exact ih (sieveStep v p) (by simp [sieveStep])

end Legendre.P2.Capacity
