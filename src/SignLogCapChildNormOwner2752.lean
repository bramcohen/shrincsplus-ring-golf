import SignLogCapChildNormPrefix2752
import SignLogCapChildNormInputs2752

/-! See docs/reduction/SignLogCapChildNormalized2752.md. -/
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
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {boot s t : MachineState} {mark : Mark} {g : Hash}
  {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {n : Nat}

theorem normalizedPrepared
    (tab : Signer.HalfDecode.Table boot) (pick : Uniform2752.Digest.pick mark a = some p)
    (init : Primed p a sa ((ownerStart boot sa a p veto.val).setPC 0x69cc))
    (seek : SearchStart (height p) ((ownerStart boot sa a p veto.val).setPC 0x69cc) t)
    (inst : Installation (height p) t) (model : Data (height p) g t)
    (good : (model.root.rootOf g).Good 0) (ok : ¬ model.root.ovfOf g)
    (choices : Signer.OwnerMenu.Choices t) (ring : RingFields (PathWire.profile p) t)
    (pre : Prefix SignerLog.image g ownerStop (ownerStart boot sa a p veto.val) t n)
    (cost : n + (initial (height p).value.toNat).phi ≤ 700000000) :
    Prepared g veto (Alias29.U2752.SignerLog.Scan.OfferWire.answer g p 0) ((model.root.rootOf g).order 0)
      (ownerStart boot sa a p veto.val) := by
  have carry : (t.getMem 0x18f0).toNat = veto.val := by
    rw [seek.ready.saved 0x18f0 (by decide) (by decide) (by decide)]
    exact installedTarget boot sa a p veto.val (veto.isLt.trans (by decide))
  exact normPrepared (normTable tab sa a p veto.val) (normFields boot sa veto.val pick)
    seek inst model.rowModel model.root good model.left model.right choices carry
    (primedContext init seek ring) (DebitReadback.credit inst).ge ok pre cost

theorem normalizedOwner (g : Hash) (tab : Signer.HalfDecode.Table boot)
    (pick : Uniform2752.Digest.pick mark a = some p)
    (init : Primed p a sa ((ownerStart boot sa a p veto.val).setPC 0x69cc)) :
    ∃ t, SearchStart (height p) ((ownerStart boot sa a p veto.val).setPC 0x69cc) t ∧
      Installation (height p) t ∧
      ∃ pos : Position t, ∀ (tips : TipUnique (height p) g t) (old : Nat → Nat),
        let model : Data (height p) g t := ⟨pos,tips,old⟩
        (model.root.rootOf g).Good 0 → ¬ model.root.ovfOf g →
        Signer.OwnerMenu.Choices t → RingFields (PathWire.profile p) t →
        Prepared g veto (Alias29.U2752.SignerLog.Scan.OfferWire.answer g p 0) ((model.root.rootOf g).order 0)
          (ownerStart boot sa a p veto.val) := by
  obtain ⟨t,n,seek,inst,pre,cost⟩ := normPrefix g rfl init
  have f := (normControl (normTable tab sa a p veto.val) (normFields boot sa veto.val pick) seek).2
  refine ⟨t,seek,inst,normPosition f,?_⟩
  intro tips old model good ok choices ring
  exact normalizedPrepared tab pick init seek inst model good ok choices ring pre cost

#print axioms normalizedPrepared
#print axioms normalizedOwner
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
