import SignLogCapChildDebitReadback2752
import SignLogCapChildPhysicalPrepared2752
import SignRingSeekFields
import SignHeadSources

/-! See docs/reduction/SignLogCapChildEntry2752.md and SignLogAtRequest2752.md, sections 5.1 and 5.2,
and docs/reduction/SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogCap.OwnerStart (Source Start)
open Alias29.U2752.LogCap.OwnerPass (Context)
open Alias29.U2752.SignerLog.Scan.TargetStages
  (Primed SearchStart RingFields Buffers SaltWords readTarget)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Alias29.Contest.SaltWire (Salt)
open Attached.Route.HeadTrail (Earlier)
open PathWire (ownerRow)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {z tr s t : MachineState} {mark : Mark} {fs : History Place}
  {p : Place} {a : BitVec 256} {sa : Salt} {i j : Nat} {g : Hash} {h : Height}

theorem debit (start : Start z tr g mark fs i j p s t) :
    LogCap.OwnerPass.slots t = 1150000 ∧ readTarget t = readTarget s := by
  refine ⟨DebitReadback.credit start.installed,?_⟩
  unfold readTarget
  rw [start.search.ready.saved 0x18f0 (by decide) (by decide) (by decide)]

theorem primedContext (init : Primed p a sa s) (seek : SearchStart h s t)
    (ring : RingFields (PathWire.profile p) t) : Context p a sa t :=
  ⟨init.seek seek.ready seek.storage,ring⟩

theorem entryContext (src : Source z tr g mark fs i j p s)
    (start : Start z tr g mark fs i j p s t)
    (buf : Buffers (PathWire.profile p) (ownerRow a (PathWire.profile p)) s) (salt : SaltWords sa s)
    (ring : RingFields (PathWire.profile p) t) : Context p a sa t := by
  have r := start.search
  have table := (sourceFields src start).2.2
  exact ⟨⟨PathWire.Header.of_seek r.ready table,buf.seek r.ready r.storage,
    salt.seek r.storage⟩,ring⟩

theorem earlierFields {k : Fin 4} (old : Earlier k t) : RingFields k t := by
  intro i hi
  exact old i (hi.imp_right Or.inl)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
