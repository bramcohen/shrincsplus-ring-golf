import Uniform2754IncompleteWaveFixedSum
import Uniform2754IncompleteWaveSlipHandoff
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

theorem byKey [DecidableEq κ] (A : Finset ι) (keys : Finset κ) (key : ι → κ) (p : ι → ℚ≥0)
    (q : κ → ℚ≥0) (maps : ∀ i ∈ A, key i ∈ keys)
    (bound : ∀ j ∈ keys, ∀ C ⊆ A, (∀ i ∈ C, key i = j) → ∑ i ∈ C, p i ≤ q j) :
    ∑ i ∈ A, p i ≤ ∑ j ∈ keys, q j := by
  rw [←sum_fiberwise_of_maps_to maps]
  exact sum_le_sum fun j hj => bound j hj _ (filter_subset _ _) fun _ m => (mem_filter.mp m).2

#print axioms byKey
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
