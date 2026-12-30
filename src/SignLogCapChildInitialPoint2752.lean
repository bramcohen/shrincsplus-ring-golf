import SignLogCapChildRouteHeight2752
import SignLogCapChildSource2752
import SignLogCapChildPendingRoot2752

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

def offerTree : Height → OwnerOffer.Tree
  | .four => .four
  | .five => .five
  | .six => .six

theorem offerSeek (h : Height) : h.seek = (Site.owner (offerTree h)).seek := by
  cases h <;> rfl

theorem offerLink (h : Height) : h.link = (offerTree h).link := by
  cases h <;> rfl

theorem sourceControlData (src : Source z tr g mark fs i j p s)
    (start : Start z tr g mark fs i j p s t) :
    Signer.OfferZero.Table t ∧ SignerLog.Scan.OfferWire.FieldsAt t p := by
  obtain ⟨_,_,_,_,_,_,_,ring,tab⟩ := src
  have table : Signer.HalfDecode.Table s := tab.1
  have f := SignerLog.Scan.OfferWire.fields ring.coords ring.fields
  have r := start.search.ready
  refine ⟨table.preserve ?_,?_,?_⟩
  · intro q cell
    have := cell.bounds
    exact start.search.storage q (.inl (.inl (.inl (by omega))))
  · rw [r.fields 4320 (by decide) (by decide),f.pos]
  · intro k
    exact (r.fields _ (by fin_cases k <;> decide) (by fin_cases k <;> decide)).trans (f.digitAt k)

theorem initialPoint (src : Source z tr g mark fs i j p s)
    (start : Start z tr g mark fs i j p s t)
    (carry : (t.getMem 0x18f0).toNat = veto.val) (more : OwnerOffer.count t ≠ 0)
    (ctx : Context p a sa t) :
    Point (offerTree (height p)) p veto a sa (ordinal true 0) t := by
  obtain ⟨tab,fields⟩ := sourceControlData src start
  obtain ⟨_,_,_,_,_,ready,_⟩ := start.installed
  obtain ⟨step,cur⟩ := ready.emptyCursor (i := 1) (by decide) (by cases height p <;> decide)
  have r := start.search.ready
  have ptr : t.getReg .x4 = framePtr 1 := ready.seek.node
  refine ⟨ready.seek.pc.trans (offerSeek _),ptr.trans ready.seek.root.symm,ready.seek.pass,?_,?_,
    ⟨ready.seek.node,ready.seek.ctrl,r.state,r.link.trans (offerLink _),tab,fields,carry,more,
      ready.seek.twin⟩,ctx⟩
  · rw [TopSeek.field,ptr,step]
    rfl
  · rw [TopSeek.field,ptr,cur]

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
