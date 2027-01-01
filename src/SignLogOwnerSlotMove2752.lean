import SignLogOwnerStored2752
import SignOwnerWinningFrame
import SignSaltMenus
import SignRingSeekFields

/-! Slot and cursor preservation through the ring copy, menu
comparisons and scans before the winning offer. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {s t : MachineState} {k : Fin 4} {r : ℕ}

theorem SavedSlots.seek (slots : SavedSlots k r s) {height : Stores.Owner.Height}
    (ready : Stores.Menu.AtSeek height s t)
    (storage : ∀ x, RingRows.InputStorage x → t.getMem x = s.getMem x) :
    SavedSlots k r t := by
  refine slots.move (fun x lo hi => storage x (.inl (.inr ⟨lo,hi⟩))) ?_
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact ready.saved _ (by decide) (by decide) (by decide)
  · exact ready.saved _ (by decide) (by decide) (by decide)
  · exact ready.fields _ (by decide) (by decide)

theorem SavedSlots.menu (slots : SavedSlots k r s) (keep : Attached.Route.OwnerInputs s t) :
    SavedSlots k r t := by
  refine slots.move (fun x lo hi => keep x (by omega)) ?_
  intro x hx
  apply keep
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> decide

theorem SavedSlots.scan (slots : SavedSlots k r s) (keep : Stores.OwnerOffer.Batch.Retains s t) :
    SavedSlots k r t :=
  slots.menu (fun x hx => keep x (by omega))

#print axioms SavedSlots.seek
#print axioms SavedSlots.menu
#print axioms SavedSlots.scan
end Alias29.U2752.Signer.Scan.PathWire
