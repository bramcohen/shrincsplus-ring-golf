import SignLogCapChildReturnCursor2752
import SignLogCapChildReturnFrames2752
import SignLogCapChildRebaseInputs2752

/-! See docs/reduction/SignLogCapChildSuccessorBanks2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat} {c : Nat → Nat} {v : Nat → Nat → RowLabel}
variable {y : RowLabel} {g : Hash} {l : OwnerOffer.Tree}
variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {u : MachineState}
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (afterReady rebase)

theorem RootHit.returnRunning (hit : RootHit l h g entry lists v j s c)
    (inputs : Inputs h g entry lists v)
    (side : j = if b then 2 else 3)
    (ret : BankReturn h g entry l p veto b n y s t)
    (filled : (childLayout h).Filled (bump c j) (remaining h) (parentMod h) v t) :
    Running h g (rebase entry t) lists v (fun _ => True) t (bump c j) ∧
    Inputs h g (rebase entry t) lists v ∧
    spent h t (bump c j) = spent h s c + 800 := by
  have lo : 2 ≤ j := by rw [side]; cases b <;> decide
  have hi : j < 2*h.count := by rw [side]; cases b <;> cases h <;> decide
  have room := hit.live.trans_le (inputs.listsOK.cap j lo hi)
  have frames := ret.framePair side hit.ptr hit.run.frames room filled
  have wait : Waiting h lists v (fun _ => True) t (bump c j) :=
    hit.waiting.same fun _ low high _ => ret.keptCursor low high
  have cost := ret.spent_next side c
  obtain ⟨z,u,link,_,cache,fr,_,call,cell,ins,out,fixed,ready,menu⟩ := ret
  obtain ⟨_,_,frozen,ok,choices,_⟩ :=
    afterReady call (childLayout h).pool cell ins out fixed menu cache fr inputs.choices
  exact ⟨⟨frames,wait,ready,frozen,ok,out.ref.symm.trans out.node,out.mode,out.twins⟩,
    inputs.rebased frames t choices,cost⟩

#print axioms RootHit.returnRunning
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
