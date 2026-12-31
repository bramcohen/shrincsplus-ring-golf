import SignLogCapChildOwnerEntry2752
import SignLogCapChildTargetOwner2752

/-! See docs/reduction/SignLogCapChildBeforePaid2752.md. -/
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

theorem OwnerBoot.targetInstalled {tree : MachineState} {ref : Hash}
    (before : OwnerBoot sk m h pair tree)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (pick : Uniform2752.Digest.pick (Signer.TopTokens.mark pair) a = some p)
    (choices : Signer.OwnerMenu.Choices (evalWithAnswerFn h (LogCap.bothRun sk m)).1)
    (reach : Uniform2752.GiveUp.LogRows.Reached 0 p (S sk m sa a) ref)
    (back : OwnerReturn sk m sa a ref p) :
    ∃ t, OwnerEntry (ownerHash p h) p sa a (referenceCarry reach back)
      (ownerState sk m sa a ref p h) t :=
  before.installOwner top pick choices sa (referenceCarry reach back) (ownerHash p h)

theorem OwnerEntry.prepare {origin : MachineState} {Q V : Type} [DecidableEq Q]
    {rows : Nat → TreeModel Q RowLabel} {answers : Q → Alias29.Shortage.Ans}
    (entry : OwnerEntry g p sa a veto origin t)
    (ring : RingFields (PathWire.profile p) t)
    (model : RowModel (height p) g t (t.getMem 4320) rows answers)
    (M : RootModel Q V 0) (good : (M.rootOf answers).Good 0)
    (left : (rows 2).evalPhys answers = (M.left.evalPhys answers).map (List.map M.toLabel))
    (right : (rows 3).evalPhys answers = (M.right.evalPhys answers).map (List.map M.toLabel))
    (ok : ¬ M.ovfOf answers) :
    Prepared g veto (answer g p 0) ((M.rootOf answers).order 0) origin := by
  obtain ⟨n,pre,cost⟩ := entry.budget
  exact normPrepared entry.table entry.fields entry.search entry.installed model M good
    left right entry.choices entry.carry (primedContext entry.primed entry.search ring)
    (DebitReadback.credit entry.installed).ge ok pre cost

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
