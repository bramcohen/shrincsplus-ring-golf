import SignLogCapChildSharedClear2752
import SignLogCapChildSharedSearch2752
import SignLogCapChildRingPrefix2752

/-! See docs/reduction/SignLogCapChildSharedRows2752.md. -/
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

open RingRows.LogCharge (price_bound)
open Alias29.U2752.SignerLog.Scan.TargetStages (sharedSearch owner_jump select_start)
attribute [local irreducible] RingRows.price

open ChoiceKeep (Above)

open RingRows.RecordBound.Shared (Same sharedClear)
open NamedCalls (AtLoad readBank across)

theorem sharedPrefix (h : Hash) {origin : MachineState} (pc : origin.pc = 0x20ac)
    (legal : RingRows.RecordBound.Legal (height p).value.toNat (origin.setPC 0x69cc))
    (init : Primed p a sa (origin.setPC 0x69cc)) :
    ∃ bank, ∀ g, Same h g →
    ∃ t n, Above (origin.setPC 0x69cc) t ∧ SearchStart (height p) (origin.setPC 0x69cc) t ∧ Installation (height p) t ∧
      RingFields (PathWire.profile p) t ∧ Prefix SignerLog.image g ownerStop origin t n ∧
      n + (initial (height p).value.toNat).phi ≤ 700000000 ∧ AtLoad (height p) t bank := by
  have lo : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have hi : (height p).value.toNat ≤ 6 := by cases height p <;> decide
  obtain ⟨w,all⟩ := sharedClear (PathWire.profile p) legal h init.pc init.stack (congrArg BitVec.toNat init.height)
    lo hi init.parameters.caps
  obtain ⟨y,_,_,_,_,copy⟩ := all h (fun _ _ => rfl)
  refine ⟨readBank y,?_⟩
  intro g agree
  obtain ⟨u,path,done,left,bounds,rightCopy⟩ := all g agree
  obtain ⟨v,clear,sel⟩ := select_start (d := height p) g done
  obtain ⟨t,last,seek,inst,right,ring,lanes⟩ := sharedSearch copy rightCopy g init.parameters done sel bounds
  obtain ⟨k,pre,bound⟩ := ((path.trans clear).trans last).prefixRun
  have price := price_bound lo hi
  have mid : Above u v := fun x hx => sel.frame x (by unfold OutsideMenu; omega)
  exact ⟨t,_,(left.trans mid).trans right,seek,inst,ring,(owner_jump origin g pc).trans pre,normReserve _ (by omega),across lanes⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
