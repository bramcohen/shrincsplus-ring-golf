import SignLogCapOwnerMachine2752
import SignLogCapChildLaunchInputs2752

/-! See docs/reduction/SignLogCapChildLaunch2752.md. -/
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
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {boot s t : MachineState} {mark : Mark} {g : Hash}
  {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {n : Nat}

variable {sk : SecretKey} {m : Message} {h : Hash} {pair : TopNode × TopNode}

open Alias29.U2752.SignerLog.Scan.TargetStages (ownerState ownerHash S)

theorem launchOwner {ref : Hash} (paths : LogCap.BootPaths sk m)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (pick : Uniform2752.Digest.pick (Signer.TopTokens.mark pair) a = some p)
    (target : ((S sk m sa a).r1 ref p).2.2 = veto.val) :
    let f := ownerHash p h
    let origin := ownerState sk m sa a ref p h
    ∃ t, SearchStart (height p) (origin.setPC 0x69cc) t ∧ Installation (height p) t ∧
      ∃ pos : Position t, ∀ (tips : TipUnique (height p) f t) (old : Nat → Nat),
        let model : Data (height p) f t := ⟨pos,tips,old⟩
        (model.root.rootOf f).Good 0 → ¬ model.root.ovfOf f →
        Signer.OwnerMenu.Choices t → RingFields (PathWire.profile p) t →
        Prepared f veto (answer f p 0) ((model.root.rootOf f).order 0) origin := by
  obtain ⟨tab,init⟩ := launchInputs paths top pick sa veto.val
  unfold ownerState
  rw [target]
  exact normalizedOwner (ownerHash p h) tab pick init

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
