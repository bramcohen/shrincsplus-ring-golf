import SignLogCapChildFirstArrival2752
import SignLogCapChildRouteHeight2752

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
open Alias29.U2752.LogHeads.Bucket (NewEntry group)
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (head Planted OwnerData ReadyArrival Insertion Inserted Boundary Fixed raised TwoBanks)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (PairMemory MenuSame)
open OwnerPath (top)
variable {X : OwnerData} {reserve : Nat}
open Attached.Route (height)

theorem firstFresh {ys : List RowLabel} (eq : lists 2 = y :: ys) :
    NewEntry (bankTag 0) (lists 2) 0 y := by
  rw [eq]
  exact ⟨rfl,rfl,by simp,by simp [group]⟩

theorem Running.firstSweep (run : Running (height p) g s lists v (fun _ => True) s (fun _ => 0))
    (inputs : Inputs (height p) g s lists v) (ready : Ready (height p) u s)
    (point : Point l p veto a sa (ordinal true 0) s)
    (fresh : NewEntry (bankTag 0) (lists 2) 0 y)
    (next : ∀ t d, RootHit l (height p) g s lists v 2 t d →
      Progress (height p) 2 s t (fun _ => 0) d → d 2 = 0 →
      ∃ reserve, spent (height p) t d + 12427 + reserve ≤ m ∧
        FirstReturn (height p) g s l p veto y X t reserve) :
    ReadyArrival g l p veto a sa X 0 true y [] s m := by
  obtain ⟨live,_⟩ := List.getElem?_eq_some_iff.mp fresh.item
  obtain ⟨z,_,path,pc,ptr,start,keep⟩ := run.rootDraw point (by decide)
  obtain ⟨t,d,r,walk,hit,moved,same,cost⟩ :=
    start.rootHit inputs (j := 2) (by decide) (by decide) pc ptr live
  obtain ⟨first,free⟩ := Progress.unchanged (j := 2) (h := height p)
    (c := fun _ => 0) keep (by decide)
  have prog := first.trans moved
  obtain ⟨reserve,budget,after⟩ := next t d hit prog same
  exact hit.firstArrival inputs ready point (firstHeight p) (path.trans walk)
    prog same fresh (by omega) after

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
