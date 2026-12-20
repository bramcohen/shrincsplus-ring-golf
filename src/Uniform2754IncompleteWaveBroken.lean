import Uniform2754IncompleteWaveWordDraw
import Uniform2754IncompleteTerminalActiveMask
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
open Terminal
open _root_.Uniform2754.IncompleteSlots (slotsOf)
variable {k : Fin 3} {B m : ℕ} {r : Ticket} {b : Bucket n}

theorem brokenOfMiss (regular : Event.regular k b r)
    (fail : failureAt B k r b univ B m) (i : ℕ) (mem : i ∈ slotsOf m) :
    brokenSlot (Event.tapes k b) (Event.path k r) (B+i) := by
  simp [slotsOf] at mem
  obtain ⟨_,hi,no⟩ := (fail i mem.1).mp mem.2
  constructor
  · rw [show 46-(B+i+1) = 45-(B+i) by omega]
    rcases regular.1 _ hi with u | ⟨a,s,h⟩
    · exact u
    exact (no ⟨a,mem_univ _,Or.inr ⟨(),s,h⟩⟩).elim
  rintro ⟨a,e⟩
  exact no ⟨a,mem_univ _,Or.inl ⟨(),e⟩⟩

#print axioms brokenOfMiss
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
