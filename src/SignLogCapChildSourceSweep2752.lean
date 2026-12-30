import SignLogCapChildFirstSweep2752
import SignLogCapChildInitialPoint2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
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
open Alias29.U2752.LogCap.OwnerStart (Source Start)
open Alias29.U2752.LogCap.OwnerPass (Context)
open Attached.Route (height)
open Uniform2752.Digest (Mark)
open Uniform2752.Loop (History)
open OwnerPath (top)
variable {z tr : MachineState} {mark : Mark} {fs : History Place}
open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel)
open Alias29.U2752.LogHeads.Bucket.Site (Insertion)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (PairMemory)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (TracePrefix)

open Alias29.U2752.LogHeads.Bucket.Site (OwnerData ReadyArrival)

theorem sourceFirstSweep {X : OwnerData} {Q V : Type} [DecidableEq Q] {tree : Nat → TreeModel Q RowLabel}
    {answers : Q → Alias29.Shortage.Ans}
    (src : Source z tr g mark fs i j p s) (start : Start z tr g mark fs i j p s t)
    (model : RowModel (height p) g t (t.getMem 4320) tree answers)
    (M : RootModel Q V 0) (good : (M.rootOf answers).Good 0)
    (left : (tree 2).evalPhys answers = (M.left.evalPhys answers).map (List.map M.toLabel))
    (right : (tree 3).evalPhys answers = (M.right.evalPhys answers).map (List.map M.toLabel))
    (choices : Signer.OwnerMenu.Choices t)
    (carry : (t.getMem 0x18f0).toNat = veto.val) (more : OwnerOffer.count t ≠ 0)
    (ctx : Context p a sa t) {first : V} {tail : List V}
    (live : M.left.evalPhys answers = some (first :: tail))
    (next : ∀ w d, RootHit (offerTree (height p)) (height p) g t (physicalLists tree answers)
      (labelsOf (physicalLists tree answers)) 2 w d →
      Progress (height p) 2 t w (fun _ => 0) d → d 2 = 0 →
      ∃ reserve, spent (height p) w d + 12427 + reserve ≤ m ∧
        FirstReturn (height p) g t (offerTree (height p)) p veto (M.toLabel first) X w reserve) :
    ReadyArrival g (offerTree (height p)) p veto a sa X 0 true (M.toLabel first) [] t m := by
  obtain ⟨ls,rs,lft,_,bl,_,ok⟩ := model.ofRoot M good left right
  have eq := Option.some.inj (lft.symm.trans live)
  subst ls
  obtain ⟨_,_,_,run,inputs⟩ := startRunning start (physicalLists tree answers)
    (labelsOf (physicalLists tree answers))
  have point := initialPoint src start carry more ctx
  obtain ⟨_,_,_,_,_,ready,_⟩ := start.installed
  rw [List.map_cons] at bl
  exact run.firstSweep (inputs ok choices) ready point (firstFresh bl) next

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
