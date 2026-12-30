import SignLogA5BucketExit2752

/-! See SignLogA5RootStart2752.md. -/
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
variable {x : Paid} {q : Word}

theorem headField (a : Deep.AtHead h s u n) (off : ℕ) :
    field u off = word s (framePtr 1) off := by
  rw [field,a.ptr,word,word,MachineState.getMem,a.mem]
  rfl

theorem headSupply (a : Deep.AtHead h s u n) (row : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s 1 n 0)
    (addr : drawn s 1 n = q) (tag : Tagged s q) (zero : word s (framePtr 1) 28 = 0) :
    Supply h u (peer 1 n) q := by
  refine ⟨a.pc,a.ptr,(a.regs _ (by decide)).trans row.root,a.peerPtr,a.addr.trans addr,?_,?_⟩
  · rw [Tagged,pointer,getWord32_eq,MachineState.getMem,MachineState.getMem,a.mem]
    exact tag
  · have eq : saved u = field u 28 := by
      change (u.getWord32 (u.getReg .x4+28)).zeroExtend 64 = _
      rw [field,TopSeek.word_eq_getWord32 (by rw [a.ptr]; decide)]
      rfl
    exact eq.trans ((headField a 28).trans zero)

theorem headData (a : Deep.AtHead h s u n) (row : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s 1 n 0) : RowData u := by
  have dr : draw u = framePtr (source 1 n) := by
    rw [draw,headField a,headField a,row.left,row.index]
    exact row.select.1
  have op : other u = framePtr (peer 1 n) := by
    rw [other,headField a,headField a,row.left,row.index]
    exact row.select.2
  refine ⟨(a.regs _ (by decide)).trans row.pass,dr.symm ▸ row.children.1,
    op.symm ▸ row.children.2,?_,?_⟩
  · rw [dr,Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat (by unfold source; omega)]
    unfold source
    omega
  · rw [a.addr,supply,dr,headField a,row.index,a.shift,TopSeek.first,MachineState.getMem,a.mem]
    rfl

theorem headLane (a : Deep.AtHead h s u n) (row : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s 1 n 0)
    (eq : h = height x.p) (ctrl : Control x s) (stack : s.getReg .x2 = 0x18d0)
    (sup : Supply h u (peer 1 n) q) (entry : Stores.OwnerOffer.Entry q) : Reload.Lane h u := by
  refine ⟨⟨sup.ready (by unfold peer; omega) entry,sup.parent,
    (a.regs _ (by decide)).trans ctrl.ctrl,?_,(a.regs _ (by decide)).trans stack⟩,
    headData a row,?_,?_⟩
  · rw [eq,x.rootTree_eq]
    exact (congrFun a.mem _).trans ctrl.link
  · rw [headField a,row.index,a.step]
  · rw [headField a,row.index,row.bit,a.bit]

#print axioms headField
#print axioms headSupply
#print axioms headData
#print axioms headLane
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
