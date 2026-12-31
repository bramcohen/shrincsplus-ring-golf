import SignLogCapChildTreeSides2752
import SignLogCapChildRingTarget2752
/-! See docs/reduction/SignLogCapChildFixedTree2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogCap.OwnerStart (Installation)
open Alias29.U2752.LogCap.OwnerPass (Prepared)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial room)
open Alias29.U2752.SignerLog.Scan.OfferWire (answer FieldsAt)
open Alias29.U2752.SignerLog.Scan.TargetStages
  (SearchStart Primed ownerStart readTarget RingFields)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.Digest (Place Mark)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open Attached.Route (height)
open Alias29.Images.FieldTree renaming Node → TopNode
open Alias29.U2752.Top (root scanFull)
open Alias29.U2752.SignerLog.Scan.TargetStages (startup launch owner_startup)
open OracleComp
open Alias29.U2752.SignerLog.Scan.TargetStages (common)
open Uniform2752.Asked (calls)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {boot s t : MachineState} {mark : Mark} {g : Hash}
  {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {n : Nat}

variable {sk : SecretKey} {m : Message} {h : Hash} {pair : TopNode × TopNode}


open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.SignerLog.Scan.TargetStages (ownerState ownerHash S OwnerReturn)


open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Inputs Atom)
open FixedTree (fixed heap Merges Tips)
open Alias29.Shortage (Ans)

theorem OwnerEntry.ofFixed {origin : MachineState} {Q : Type} [DecidableEq Q]
    {load : Uniform2752.GiveUp.LogRows.Orders.OwnerModel.Inputs} {e : Atom ↪ Q} {z : Q → Ans}
    (entry : OwnerEntry g p sa a veto origin t)
    (ring : RingFields (PathWire.profile p) t)
    (joins : Merges (height p) e g (t.getMem 4320) z)
    (tips : Tips (height p) load e g t z)
    (good : ((fixed (height p) load e).rootOf z).Good 0)
    (ok : ¬ (fixed (height p) load e).ovfOf z) :
    Prepared g veto (answer g p 0) (((fixed (height p) load e).rootOf z).order 0) origin := by
  refine entry.prepare ring (FixedTree.rows joins tips) (fixed (height p) load e) good ?_ ?_ ok
  · rw [FixedTree.leftSide]
    cases (fixed (height p) load e).left.evalPhys z with
    | none => rfl
    | some xs =>
      change some xs = some (xs.map id)
      rw [List.map_id]
  · rw [FixedTree.rightSide]
    cases (fixed (height p) load e).right.evalPhys z with
    | none => rfl
    | some xs =>
      change some xs = some (xs.map id)
      rw [List.map_id]

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
