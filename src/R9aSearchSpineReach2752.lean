import R9aSearchIndexed2752
import SignLogA5SpineReach2752

/-! See R9aTraversal2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reload
open Alias29.U2752.LogHeads.Scan (scratch)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Duo}
  {xs ys : List Word} {q : Word}

open Stores.Owner.Heap.Seek (HeapKept)

theorem Resting.reachAcross (a : Resting h A c l r 1) (path : ReachAcross x h c q l r ys s t xs) :
    Resting h A c s t 1 := by
  induction path with
  | start => exact a
  | next before st scan left right gl gr ih =>
    obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
    exact (ih.off f g).cursor (heapFrame (callbackHeap left)) (heapFrame (callbackHeap right))

theorem Resting.emptyAcross {i j : MachineState} (a : Resting h A c s t 1)
    (st : BucketState h c s t [] q) (scan : RootScan x.h x.p h c s t u v [] q)
    (moved : Moved h c u v i j) : Resting h A c i j 1 := by
  obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
  have node : u.getReg .x4 = 0x101040 :=
    (scan.out.left.regs .x4 (by unfold scratch; decide)).trans st.left.caller.scan.root
  have node' : v.getReg .x4 = 0x101040 :=
    (scan.out.right.regs .x4 (by unfold scratch; decide)).trans st.right.caller.scan.root
  exact (a.off f g).off (advanced node moved.left).1 (advanced node' moved.right).1

theorem rootPathAcross (path : ReachAcross x h c q l r ys s t xs) : Update l s 1 0 := by
  induction path with
  | start => exact offUpdate (fun _ _ => rfl)
  | next before st scan left right gl gr ih =>
    have off := (scan.out.off st.left.caller.scan.root).1
    exact rootTrans (rootTrans ih (offUpdate off)) (heapFrame (callbackHeap left))

theorem rootEndAcross {i j : MachineState} (path : ReachAcross x h c q l r ys s t [])
    (st : BucketState h c s t [] q) (scan : RootScan x.h x.p h c s t u v [] q)
    (moved : Moved h c u v i j) : Update l i 1 0 := by
  have off := (scan.out.off st.left.caller.scan.root).1
  have node : u.getReg .x4 = 0x101040 :=
    (scan.out.left.regs .x4 (by unfold scratch; decide)).trans st.left.caller.scan.root
  exact rootTrans (rootTrans (rootPathAcross path) (offUpdate off))
    (offUpdate (advanced node moved.left).1)

#print axioms Resting.reachAcross
#print axioms Resting.emptyAcross
#print axioms rootPathAcross
#print axioms rootEndAcross
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
