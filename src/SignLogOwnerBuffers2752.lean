import SignLogOwnerInitial2752
import SignLogOwnerOmitMove2752

/-! One owner input invariant for all normalized visits. The top
caller's memory frame suffices for the skipped head fields. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Mark Place)
open OwnerFinish (Omitted)
open PathWire (SavedSlots profile ownerRow)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

structure Buffers (k : Fin 4) (r : ℕ) (s : MachineState) : Prop where
  path : SavedSlots k r s
  empty : Omitted s

variable {v : MachineState} {mark : Mark}
    {a : BitVec 256} {p : Place} {s t : MachineState} {k : Fin 4} {r : ℕ}

theorem startup_buffers (input : ShrincsGolf.Input images2752.sizes .sign)
    (keep : ∀ x : Word, 0x70678 ≤ x.toNat → x.toNat < 0x710e0 →
      v.getMem x = (initialState images2752 .sign input).getMem x)
    (sa : Salt) (target : ℕ) (pick : Uniform2752.Digest.pick mark a = some p) :
    Buffers (profile p) (ownerRow a (profile p)) (ownerStart v sa a p target) := by
  have span : PathWire.Span (initialState images2752 .sign input) v :=
    fun x lo hi => keep x (by omega) hi
  have zero : Omitted v :=
    (Omitted.initial input).transfer fun x lo hi => keep x lo (by omega)
  exact ⟨startup_slots input span sa target pick,zero.owner sa a p target⟩

theorem Buffers.seek (f : Buffers k r s) {height : Stores.Owner.Height}
    (ready : Stores.Menu.AtSeek height s t)
    (storage : ∀ x, RingRows.InputStorage x → t.getMem x = s.getMem x) :
    Buffers k r t := ⟨f.path.seek ready storage,f.empty.seek storage⟩

theorem Buffers.menu (f : Buffers k r s) (keep : Attached.Route.OwnerInputs s t) :
    Buffers k r t := ⟨f.path.menu keep,f.empty.menu keep⟩

theorem Buffers.scan (f : Buffers k r s) (keep : Stores.OwnerOffer.Batch.Retains s t) :
    Buffers k r t := ⟨f.path.scan keep,f.empty.scan keep⟩

#print axioms startup_buffers
#print axioms Buffers.seek
#print axioms Buffers.menu
#print axioms Buffers.scan
end Alias29.U2752.SignerLog.Scan.TargetStages
