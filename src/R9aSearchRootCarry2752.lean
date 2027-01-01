import R9aSearchSpineReach2752
import SignLogA5RootCarry2752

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

open Stores.OwnerOffer (Snapshot)
open Stores.OwnerOffer.Callback (Resume)
open Stores.Owner.LogRows (scanning)
open TopSeek (field)

theorem reloadPortsAcross (ports : TopHash.Ports s)
    (run : LogHeads.Scan.Result (scanning h s) u) (done : answeredAcross x h u v)
    (go : Resume (rootTree h) (atOffer h u) v) : TopHash.Ports (reload h v) := by
  unfold answeredAcross at done
  exact ⟨go.hash,go.src,go.len,go.dst,(congrArg Snapshot.radix done.snapshot).trans
    ((run.regs .x27 (by unfold scratch; decide)).trans ports.radix)⟩

theorem RootCarry.reachAcross (a : RootCarry h l r n) (path : ReachAcross x h c q l r ys s t xs) :
    RootCarry h s t n := by
  induction path with
  | start => exact a
  | next before st scan left right gl gr ih =>
    obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
    have eq := (st.nextWithStep scan left right gl gr).1
    have first := offUpdate f
    have other := offUpdate g
    have lc := heapFrame (callbackHeap left)
    have rc := heapFrame (callbackHeap right)
    exact ⟨(congrArg BitVec.toNat eq).trans ih.step,
      reloadPortsAcross ih.left scan.out.left left gl,reloadPortsAcross ih.right scan.out.right right gr,
      (ih.space.update first).update lc,(ih.other.update other).update rc,
      headUpdate (headUpdate ih.heads first) lc⟩

#print axioms reloadPortsAcross
#print axioms RootCarry.reachAcross
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
