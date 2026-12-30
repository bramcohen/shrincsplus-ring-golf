import SignLogA5ReachDiagonal2752

/-! Charged physical descent at a waiting internal node. See A5Reach2752.md. -/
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

open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}

open Stores.Owner.Heap (Waiting)
open Stores.Owner.Lazy (source openAt)

open Alias29.U2752.LogCap (OwnerFrame)
open Alias29.U2752.LogCap.OwnerPass (pad)
open RowWindow (Charge)
open Reserve (heapBlocks heapSame rankDescend)
open Uniform2752.Digest (Mark)
open Uniform2752.Loop (History)
variable {entry tree : MachineState} {tag : Mark} {fs : History Place} {ix paid : ℕ}

theorem Seeking.physicalDown (atNode : Seeking x A c L s s j) (hi : j < h.count)
    (room : j = 1 ∨ endAt s j < limitAt s j)
    (l : Waiting s c j n) (r : Waiting s c j n)
    (frame : OwnerFrame entry tree x.h tag fs ix paid x.p s) :
    ∃ u, Charge x.h s u 0 (Lazy.tests j+12) ∧ u.mem = s.mem ∧
      OwnerFrame entry tree x.h tag fs ix paid x.p u ∧ slots u = slots s ∧ pad u = pad s ∧
      Seeking x A c L u u (source j n) ∧ heapBlocks h u c = heapBlocks h s c ∧
      rank A c L u (source j n) + (Lazy.tests j+12) ≤ rank A c L s j := by
  have lo := atNode.lo
  have w := atNode.both
  obtain ⟨one,_⟩ := w.openAt lo atNode.hi room
  obtain ⟨u,go,pc,ptr,f⟩ := First.descendRun (w.left.node lo hi l.step) atNode.pc atNode.ptr one l.cursor
  have spine := atNode.spine.push (n := n) ⟨lo,hi,room,l,r⟩
  have next : Seeking x A c L u u (source j n) :=
    ⟨w.same f f,by unfold source; omega,by unfold source; omega,pc,pc,ptr,ptr,
      spine.move (fun i _ _ _ => sameFrames f f c i),
      atNode.rest.move (fun i _ _ _ => sameFrames f f c i)⟩
  have path := Issue.OwnerExit.stopped x.h go (by rw [pc]; cases h <;> decide)
  have carry := frame.move (w := u) (fun q _ => congrFun f.mem q)
    ((f.regs _ (by decide)).trans frame.1)
  refine ⟨u,⟨fun _ ok => .steps go (.next ok),_,path,by omega⟩,f.mem,carry,?_,?_,next,
    heapSame (sameUpdate f) h c,rankDescend (sameUpdate f) lo hi A c L n⟩
  · unfold slots Stores.OwnerOffer.count MachineState.getWord32 MachineState.getMem
    rw [f.mem]
  · unfold pad MachineState.getMem
    rw [f.mem]

#print axioms Seeking.physicalDown
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
