import R9aSearchBucketExit2752
import SignLogA5RootLane2752

/-! See R9aTraversal2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores (atByte)
open Stores.Owner.Lazy (source peer drawn)
open Stores.Owner.LogRows (Tagged)
open TopSeek (field draw other side first)
open Alias29.U2752.LogHeads.Append (pointer)
open Alias29.U2752.LogHeads.Scan (saved cur)
open Reload (RowData supply)
variable {x : Duo} {q : Word}

theorem headLaneAcross (a : Deep.AtHead h s u n) (row : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s 1 n 0)
    (eq : h = height x.p) (ctrl : ControlAcross x s) (stack : s.getReg .x2 = 0x18d0)
    (sup : Supply h u (peer 1 n) q) (entry : Stores.OwnerOffer.Entry q) : Reload.Lane h u := by
  refine ⟨⟨sup.ready (by unfold peer; omega) entry,sup.parent,
    (a.regs _ (by decide)).trans ctrl.ctrl,?_,(a.regs _ (by decide)).trans stack⟩,
    headData a row,?_,?_⟩
  · rw [eq,x.rootTree_eq]
    exact (congrFun a.mem _).trans ctrl.link
  · rw [headField a,row.index,a.step]
  · rw [headField a,row.index,row.bit,a.bit]

#print axioms headLaneAcross
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
