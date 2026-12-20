import Uniform2754IncompleteWaveKey
import Uniform2754IncompleteWaveBlockNames
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
variable {ι κ : Type}

theorem byList [DecidableEq κ] (A : Finset ι) (keys : List κ) (key : ι → κ) (p : ι → ℚ≥0)
    (q : κ → ℚ≥0) (maps : ∀ i ∈ A, key i ∈ keys)
    (bound : ∀ j ∈ keys, ∀ C ⊆ A, (∀ i ∈ C, key i = j) → ∑ i ∈ C, p i ≤ q j) :
    ∑ i ∈ A, p i ≤ (keys.map q).sum := by
  have le (L : List κ) : ∑ j ∈ L.toFinset, q j ≤ (L.map q).sum := by
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.toFinset_cons,List.map_cons,List.sum_cons]
      by_cases h : a ∈ t.toFinset
      · rw [insert_eq_of_mem h]
        exact ih.trans (le_add_of_nonneg_left zero_le)
      rw [sum_insert h]
      exact add_le_add le_rfl ih
  exact (byKey A keys.toFinset key p q (fun i hi => List.mem_toFinset.mpr (maps i hi))
    (fun j hj => bound j (List.mem_toFinset.mp hj))).trans (le keys)

#print axioms byList
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
