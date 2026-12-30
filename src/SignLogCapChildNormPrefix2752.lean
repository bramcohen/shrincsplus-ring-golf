import SignLogCapChildNormSeek2752
import SignLogCapChildNormPrepared2752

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

open RingRows.LogCharge (price_bound to_clear)
open Alias29.U2752.SignerLog.Scan.TargetStages (installedSearch owner_jump select_start)
attribute [local irreducible] RingRows.price

theorem normReserve (d : Height) (bound : n ≤ 33688580) :
    n + (initial d.value.toNat).phi ≤ 700000000 := by
  cases d
  · change n + (initial 4).phi ≤ 700000000
    rw [← room.1]
    omega
  · change n + (initial 5).phi ≤ 700000000
    rw [← room.2.1]
    omega
  · change n + (initial 6).phi ≤ 700000000
    rw [← room.2.2]
    omega

theorem normPrefix (g : Hash) {origin : MachineState} (pc : origin.pc = 0x20ac)
    (init : Primed p a sa (origin.setPC 0x69cc)) :
    ∃ t n, SearchStart (height p) (origin.setPC 0x69cc) t ∧ Installation (height p) t ∧
      Prefix SignerLog.image g ownerStop origin t n ∧
      n + (initial (height p).value.toNat).phi ≤ 700000000 := by
  have lo : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have hi : (height p).value.toNat ≤ 6 := by cases height p <;> decide
  obtain ⟨u,path,done⟩ := to_clear g init.pc init.stack (congrArg BitVec.toNat init.height)
    lo hi init.parameters.caps
  obtain ⟨v,clear,sel⟩ := select_start (d := height p) g done
  obtain ⟨t,last,seek,inst⟩ := installedSearch (d := height p) g init.parameters ⟨u,done,sel⟩
  obtain ⟨k,pre,bound⟩ := ((path.trans clear).trans last).prefixRun
  have price := price_bound lo hi
  exact ⟨t,_,seek,inst,(owner_jump origin g pc).trans pre,normReserve _ (by omega)⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
