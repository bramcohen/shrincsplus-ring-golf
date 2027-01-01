import SignLogCapChildCopiedFields2752

/-! See docs/reduction/SignLogCapChildEntry2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word unpackWord)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
  (joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel lowBits lowBits_val wire wire_injective width oldWidth)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

open Alias29.U2752.LogCap.OwnerStart (Source Start)
open Alias29.U2752.LogCap.OwnerPass (Context Prepared)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial)
open Alias29.U2752.SignerLog.Scan.OfferWire (answer)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.Digest (Place Mark)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Loop (History)
open Attached.Route (height)

variable {z tr s origin : MachineState} {mark : Mark} {fs : History Place}
  {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {n : Nat}

open Alias29.U2752.SignerLog.Scan.TargetStages
  (readTarget ownerStart Buffers SaltWords RingFields)
open PathWire (ownerRow)

theorem installedTarget (v : MachineState) (sa : Salt) (a : BitVec 256)
    (p : Place) (k : Nat) (small : k < 2^64) :
    readTarget ((ownerStart v sa a p k).setPC 0x69cc) = k := by
  change (BitVec.ofNat 64 k).toNat = k
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem entryPrepared (src : Source z tr g mark fs i j p s)
    (start : Start z tr g mark fs i j p s t)
    (tips : TipUnique (height p) g t) (old : Nat → Nat)
    (good : ((memoryData src start tips old).root.rootOf g).Good 0)
    (ok : ¬ (memoryData src start tips old).root.ovfOf g)
    (choices : Signer.OwnerMenu.Choices t)
    (target : readTarget s = veto.val)
    (buf : Buffers (PathWire.profile p) (ownerRow a (PathWire.profile p)) s)
    (salt : SaltWords sa s) (ring : RingFields (PathWire.profile p) t)
    (pre : Prefix SignerLog.image g ownerStop origin t n)
    (cost : n + (initial (height p).value.toNat).phi ≤ 700000000) :
    Prepared g veto (Alias29.U2752.SignerLog.Scan.OfferWire.answer g p 0) (((memoryData src start tips old).root.rootOf g).order 0) origin := by
  obtain ⟨slots,carry⟩ := debit start
  exact physicalPrepared src start tips old good ok choices (carry.trans target)
    (entryContext src start buf salt ring) slots.ge pre cost

end
#print axioms entryPrepared
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
