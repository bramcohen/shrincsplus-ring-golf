import SignLogOwnerBuffer2752
import HT3WorkspaceFrame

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

variable {sk : SecretKey} {m : Message} {h : Hash} {mark : Mark} {n : ℕ}
    {a : BitVec 256} {p : Place} {s t : MachineState} {k : Fin 4} {r : ℕ}

theorem TopTravel.buffers (top : TopTravel sk m h mark n) (room : n ≤ CYCLE_LIMIT)
    (frame : HT3.Launch.CallerFrame (tailEntry sk m) (topRun sk m h).1)
    (sa : Salt) (target : ℕ) (pick : Uniform2752.Digest.pick mark a = some p) :
    Buffers (profile p) (ownerRow a (profile p))
      (ownerStart (evalWithAnswerFn h (startup sk m)) sa a p target) := by
  have same : tailEntry sk m = initialState images2752 .sign (sk,m) := initial_sign_eq _
  have initial : Omitted (tailEntry sk m) := by rw [same]; exact Omitted.initial (sk,m)
  have zero : Omitted (topRun sk m h).1 :=
    initial.transfer fun x lo hi => frame x (.inr (.inl ⟨by omega,by omega⟩))
  have span := (top.front room).2.1
  rw [same] at span
  exact ⟨startup_slots (sk,m) span sa target pick,(top.omitted room zero).owner sa a p target⟩

theorem Buffers.seek (f : Buffers k r s) {height : Stores.Owner.Height}
    (ready : Stores.Menu.AtSeek height s t)
    (storage : ∀ x, RingRows.InputStorage x → t.getMem x = s.getMem x) :
    Buffers k r t := ⟨f.path.seek ready storage,f.empty.seek storage⟩

theorem Buffers.menu (f : Buffers k r s) (keep : Attached.Route.OwnerInputs s t) :
    Buffers k r t := ⟨f.path.menu keep,f.empty.menu keep⟩

theorem Buffers.scan (f : Buffers k r s) (keep : Stores.OwnerOffer.Batch.Retains s t) :
    Buffers k r t := ⟨f.path.scan keep,f.empty.scan keep⟩

#print axioms TopTravel.buffers
#print axioms Buffers.seek
#print axioms Buffers.menu
#print axioms Buffers.scan
end Alias29.U2752.SignerLog.Scan.TargetStages
