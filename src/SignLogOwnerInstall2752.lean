import SignLogOwnerStored2752
import SignLogSegments2752

/-! The normalized owner installs the target and cursor without
touching the earlier path slots. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

theorem install_above (s : MachineState) (target cursor : ℕ) (pc : Word) :
    ∀ x : Word, 0x70678 ≤ x.toNat → (install s target cursor pc).getMem x = s.getMem x := by
  intro x hx
  simp only [install,MachineState.getMem_setPC,MachineState.writeWords]
  rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hx (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hx (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hx (by decide))]

theorem install_span (s : MachineState) (target cursor : ℕ) (pc : Word) :
    PathWire.Span s (install s target cursor pc) :=
  fun x lo _ => install_above s target cursor pc x (by omega)

theorem install_slots (s : MachineState) (target r : ℕ) (pc : Word) (k : Fin 4)
    (number : s.getMem 0x1900 = HT3.word k.val) (index : s.getMem 4368 = HT3.word r)
    (slots : PathWire.Stored k s) (z : PathWire.ZeroPads s) :
    PathWire.SavedSlots k r (install s target (PathWire.ownerStart k) pc) := by
  have span := install_span s target (PathWire.ownerStart k) pc
  exact ⟨number,rfl,index,slots.move span,span.pads.zero z⟩

theorem normalized_slots (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) (target : ℕ)
    (ready : let s := decode (pay v sa a p)
             let k := PathWire.profile p
             s.getMem 0x1900 = HT3.word k.val ∧
             s.getMem 4368 = HT3.word (PathWire.ownerRow a k) ∧
             PathWire.Stored k s ∧ PathWire.ZeroPads s) :
    PathWire.SavedSlots (PathWire.profile p) (PathWire.ownerRow a (PathWire.profile p))
      (ownerStart v sa a p target) := by
  obtain ⟨number,index,slots,z⟩ := ready
  rw [ownerStart,Attached.Route.owner_cursor]
  exact install_slots _ _ _ _ _ number index slots z

#print axioms install_above
#print axioms install_span
#print axioms install_slots
#print axioms normalized_slots
end Alias29.U2752.SignerLog.Scan.TargetStages
