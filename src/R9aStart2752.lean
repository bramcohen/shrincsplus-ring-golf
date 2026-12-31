import R9aSeeks2752
import SignLogA5LiveTip2752
import SignLogA5LiveLane2752

/-! See R9aMenu2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Tickets
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark pick)
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Stores.Owner.LogRows (alike paired heads_zero)
open Retry.A5 (FreshCounters seekQuiet)
open Issue (Prefix ownerStop)
open RingRows.Twin.Cross (toClear)
attribute [local irreducible] RingRows.price
variable {s t u v : MachineState} {p : Place} {a b : BitVec 256}
    {sa sb : Salt} {sk : SecretKey} {m : Message} {h : Hash} {mark : Mark}

open Retry.A5
open Stores.Owner.Heap (beginAt)
variable {f : Hash} {w : MachineState} {y : ℕ}

theorem BothSeeks.menuData (run : BothSeeks f v p y sa sb a b u w) :
    MenuData (height p) u w := by
  refine ⟨run.pair.labels,?_,run.pair.second.ready.parameters.digits⟩
  intro q hq
  refine (run.pair.second.ready.retry q (.inr hq)).trans
    (Eq.trans ?_ (run.pair.first.ready.retry q (.inr hq)).symm)
  change (ownerStart v sb b p y).getMem q = (ownerStart v sa a p y).getMem q
  have hi : 0x70678 ≤ q.toNat := by omega
  rw [ownerStart,ownerStart,install_above _ _ _ _ q hi,install_above _ _ _ _ q hi,
    decode_above _ _ _ _ q hi,decode_above _ _ _ _ q hi]

theorem BothSeeks.book (run : BothSeeks f v p y sa sb a b u w) :
    Live.Book (beginAt u) (fun _ => 0) (∅ : Finset (Cache.Slot (height p))) u w :=
  Live.empty run.pair.inventory.frames
    (Cache.empty run.pair.first.ready.clear run.pair.second.ready.clear)

#print axioms BothSeeks.menuData
#print axioms BothSeeks.book
end Alias29.U2752.SignerLog.Scan.TargetStages.Tickets
end
