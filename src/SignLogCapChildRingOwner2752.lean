import SignLogCapChildOwnerEntry2752
import SignLogCapChildRingLegal2752
import SignLogCapChildRingPrefix2752
import SignLogCapChildChoiceLaunch2752
import SignLogCapChildChoicePrefix2752
import SignLogCapChildNormPrepared2752

/-! See docs/reduction/SignLogCapChildRingBounds2752.md. -/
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


open Alias29.U2752.SignerLog.Scan (legacy_initial)
open Alias29.U2752.SignerLog.Scan.TargetStages (legalBounded)

theorem OwnerBoot.legal {tree : MachineState} (before : OwnerBoot sk m h pair tree)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (pick : Uniform2752.Digest.pick (Signer.TopTokens.mark pair) a = some p)
    (sa : Salt) (target : Nat) :
    RingRows.RecordBound.Legal (height p).value.toNat
      ((ownerStart (evalWithAnswerFn h (launch sk m)) sa a p target).setPC 0x69cc) := by
  obtain ⟨frame,budget,safe,span⟩ := before
  have start := (frame.front budget safe span top).2
  rw [start.launch_eq.1]
  have high := (owner_startup frame budget span).high
  have same : LogCap.tailEntry sk m = initialState legacy2752 .sign (sk,m) := legacy_initial _
  rw [same] at high
  exact legalBounded (sk,m) high pick sa target

theorem OwnerBoot.boundedOwner {tree : MachineState} (before : OwnerBoot sk m h pair tree)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (pick : Uniform2752.Digest.pick (Signer.TopTokens.mark pair) a = some p)
    (choices : Signer.OwnerMenu.Choices (evalWithAnswerFn h (LogCap.bothRun sk m)).1)
    (sa : Salt) (veto : Fin (newCT 0)) (g : Hash) :
    ∃ t, OwnerEntry g p sa a veto
      (ownerStart (evalWithAnswerFn h (launch sk m)) sa a p veto.val) t ∧
      RingFields (PathWire.profile p) t := by
  have boot := before.choices top choices
  obtain ⟨tab,init⟩ := before.inputs top pick sa veto.val
  obtain ⟨t,n,frame,seek,inst,ring,pre,cost⟩ :=
    boundedPrefix g rfl (before.legal top pick sa veto.val) init
  refine ⟨t,⟨normTable tab sa a p veto.val,normFields _ sa veto.val pick,init,seek,inst,
    (ownerChoices boot sa a p veto.val).above frame,?_,n,pre,cost⟩,ring⟩
  rw [seek.ready.saved 0x18f0 (by decide) (by decide) (by decide)]
  exact installedTarget _ sa a p veto.val (veto.isLt.trans (by decide))

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
