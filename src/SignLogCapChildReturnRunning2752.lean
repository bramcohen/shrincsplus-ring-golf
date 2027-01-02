import SignLogCapChildReturnCursor2752
import SignLogCapChildReturnFrames2752
import SignLogCapChildRebaseInputs2752

/-! See docs/reduction/SignLogCapChildSuccessorBanks2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed endAt)
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen decoded)
open OwnerMatched (request)

open Lazy (ScanData ScanSuffix count AtRow siteHeight Batch sameTag SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)

variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_zero le_disc_emitHalfStep)
variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Alias29.U2752.LogHeads.Bucket.Site (Point AtChild Pick ordinal ordinalFrames rootWindow)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (RootPair cutControl)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket (Record)
open Alias29.U2752.LogHeads.Bucket.Site (Planted head Allocated preserveChain)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (SlotBank SlotBanks BankSlots alignedTail)
open Alias29.U2752.LogHeads.Append (pointer)
open OwnerPath (top)
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket (NewEntry group)
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (OwnerData ReadyArrival Insertion Inserted Boundary raised LinkCell)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (PairMemory MenuSame)
variable {X : OwnerData} {reserve : Nat}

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
  have near : j < 4 := by rw [side]; cases b <;> decide
  have cost := spent_root_move (h := h) (c := c) (s := s) (t := t) lo near
    (fun _ low high => ret.keptCursor low high)
  obtain ⟨z,u,link,_,cache,fr,_,call,cell,ins,out,fixed,ready,menu⟩ := ret
  obtain ⟨_,_,frozen,ok,choices,_⟩ :=
    afterReady call (childLayout h).pool cell ins out fixed menu cache fr inputs.choices
  exact ⟨⟨frames,wait,ready,frozen,ok,out.ref.symm.trans out.node,out.mode,out.twins⟩,
    inputs.rebased frames t choices,cost⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
