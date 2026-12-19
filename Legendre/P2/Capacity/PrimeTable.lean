-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/H23/PrimeTable.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Capacity.PrimeData

/-! S9 §4. Half-open prime lists with disjoint cached blocks. -/
namespace Legendre.P2.Capacity
open Legendre.P2.Primes
noncomputable section

private def chunkIds (a b : ℕ) : List ℕ :=
  List.range' (a/256) (min 256 ((b+255)/256) - a/256)

def primeList (a b : ℕ) : List ℕ :=
  ((chunkIds a b).flatMap primeChunk).filter fun p => decide (a ≤ p ∧ p < b)

private theorem id_lt {a b k : ℕ} (h : k ∈ chunkIds a b) : k < 256 := by
  simp only [chunkIds, List.mem_range'_1] at h
  omega

private theorem chunk_mem {k p : ℕ} (hk : k < 256) :
    p ∈ primeChunk k ↔ 256*k ≤ p ∧ p < 256*k+256 ∧ p.Prime := by
  rw [primeChunk_spec k hk, List.mem_filter, List.mem_range'_1]
  constructor
  · rintro ⟨⟨h₁,h₂⟩, h₃⟩
    exact ⟨h₁,h₂,(blockPrime_correct (by decide) (by omega : p ≤ 256^2)).mp h₃⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁,h₂⟩,(blockPrime_correct (by decide) (by omega : p ≤ 256^2)).mpr h₃⟩

theorem mem_primeList {a b p : ℕ} (hb : b ≤ 65536) :
    p ∈ primeList a b ↔ a ≤ p ∧ p < b ∧ p.Prime := by
  simp only [primeList, List.mem_filter, decide_eq_true_eq, List.mem_flatMap]
  constructor
  · rintro ⟨⟨k,hk,hp⟩,ha,hu⟩
    exact ⟨ha,hu,((chunk_mem (id_lt hk)).mp hp).2.2⟩
  · rintro ⟨ha,hu,hp⟩
    refine ⟨⟨p/256, ?_, (chunk_mem (by omega)).mpr ⟨by omega,by omega,hp⟩⟩,ha,hu⟩
    simp only [chunkIds, List.mem_range'_1]
    omega

theorem nodup_primeList (a b : ℕ) : (primeList a b).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_flatMap.mpr
  constructor
  · intro k hk
    rw [primeChunk_spec k (id_lt hk)]
    exact List.Nodup.filter _ List.nodup_range'
  · have hn : (chunkIds a b).Nodup := List.nodup_range'
    apply hn.imp_of_mem
    intro i j hi hj hne p hpi hpj
    obtain ⟨h₁,h₂,_⟩ := (chunk_mem (id_lt hi)).mp hpi
    obtain ⟨h₃,h₄,_⟩ := (chunk_mem (id_lt hj)).mp hpj
    change i ≠ j at hne
    omega

end
end Legendre.P2.Capacity
