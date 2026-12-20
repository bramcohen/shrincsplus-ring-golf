import Uniform2754IncompleteWaveSiteTest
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
open _root_.Uniform2754.IncompleteSlots (slotsOf)

theorem slotOrder {m i : ℕ} (small : m < 16) (pre rest : List ℕ)
    (eq : slotsOf m = pre ++ i::rest) :
    i ∈ slotsOf m ∧ i < 4 ∧ ∀ j ∈ rest, j < i := by
  have order : ∀ x : Fin 16, (slotsOf x.val).Pairwise (· > ·) := by decide +kernel
  have ordered : (slotsOf m).Pairwise (· > ·) := order ⟨m,small⟩
  rw [eq,List.pairwise_append] at ordered
  have mem : i ∈ slotsOf m := by rw [eq]; simp
  refine ⟨mem,?_,(List.pairwise_cons.mp ordered.2.1).1⟩
  simp [slotsOf] at mem
  exact mem.1

#print axioms slotOrder
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
