import ReaderInstalledReceiptBound2752

/-! Specialize R9aPayment to the logged first seek. See ReaderInstalledProducer2752 §§41, 51. -/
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
open TopSeek (Kept loc field seekCost root full)
open Stores.Owner.Lazy (frame_span frame_ne)

theorem Seeking.linkedFullReceipt (a : Seeking x A c L s t j) (eq : h = height x.p)
    (lo : 1 < j) (done : limitAt s j ≤ endAt s j) : LinkedReceipts x s t (rank A c L s j) := by
  have b := a.both
  have other : limitAt t j ≤ endAt t j := by
    rw [b.ctx.desc.limits j a.lo a.hi,b.ok.book.frames.finish a.lo a.hi]
    exact done
  obtain ⟨u,l,f,one⟩ := fullMiss eq b.left b.ctrl a.pc a.ptr lo a.hi done
  obtain ⟨v,r,g,two⟩ := fullMiss eq b.right b.ctrl' a.pc' a.ptr' lo a.hi other
  have walk := staticWalk x l r f g
    (by rw [one.pc]; generalize x.caller = tree; cases tree <;> decide) (two.pc.trans one.pc.symm)
  have := Reserve.floor A c L s j
  refine LinkedReceipts.prepend (M := 7) ?_ walk (by omega)
  exact heapOrderZero x.h x.p one two (by omega) (by omega)

#print axioms Seeking.linkedFullReceipt

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live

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

theorem Seeking.linkedDescendReceipt (atNode : Seeking x A c L s t j) (hi : j < h.count)
    (room : j = 1 ∨ endAt s j < limitAt s j)
    (l : Waiting s c j n) (r : Waiting t c j n)
    (ih : LinkedSmallerReceipts x h a b (rank A c L s j)) (held : Held a b s t) :
    LinkedReceipts x s t (rank A c L s j) := by
  have lo := atNode.lo
  have w := atNode.both
  obtain ⟨one,two⟩ := w.openAt lo atNode.hi room
  obtain ⟨u,go,pc,ptr,f⟩ := First.descendRun (w.left.node lo hi l.step) atNode.pc atNode.ptr one l.cursor
  obtain ⟨v,go',pc',ptr',g⟩ := First.descendRun (w.right.node lo hi r.step) atNode.pc' atNode.ptr' two r.cursor
  have walk := staticWalk x go go' (f) (g) (by rw [pc]; cases h <;> decide) (pc'.trans pc.symm)
  have spine := atNode.spine.push (n := n) ⟨lo,hi,room,l,r⟩
  have next : Seeking x A c L u v (source j n) :=
    ⟨w.same f g,by unfold source; omega,by unfold source; omega,pc,pc',ptr,ptr',
      spine.move (fun i _ _ _ => sameFrames f g c i),
      atNode.rest.move (fun i _ _ _ => sameFrames f g c i)⟩
  exact ih.walk held walk (.seek next) (Reserve.rankDescend (sameUpdate f) lo hi A c L n) (by omega)

#print axioms Seeking.linkedDescendReceipt

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live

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
variable {result : Option ℕ} {r : ℕ} {l o : MachineState}

def LinkedKeepMatch (x : Paid) (h : Height) (a b : MachineState) (B : ℕ) :=
  ∀ {A c : ℕ → ℕ} {L : Finset (Slot h)} {u v j n k r},
    Held a b u v → MatchCut x A c L u v j n k r →
    rank A c L u j - 40 < B → LinkedReceipts x u v (rank A c L u j - 40)

theorem Scanning.linkedRunReceipt (cut : Scanning x A c L s t j n k B)
    (held : Held a b s t) (ih : LinkedSmallerReceipts x h a b B) (matchStep : LinkedKeepMatch x h a b B)
    (walk : OwnerWalk x.h x.p s t u v (M+Deep.price n k result)) (cost : M ≤ 28)
    (l : Deep.Outcome h s u j n k result) (r : Deep.Outcome h t v j n k result) :
    LinkedReceipts x s t B := by
  have lo := cut.deep
  have hi := cut.hi
  have := width h
  have bound : j < 128 := by omega
  have left := scanUpdate bound l.change
  have right := scanUpdate bound r.change
  have next := cut.both.scan lo hi l r
  have path := cut.spine.cursor left right
  cases result with
  | none =>
    change Lazy.Advanced h (Deep.linked h s) u j n k at l
    change Lazy.Advanced h (Deep.linked h t) v j n k at r
    have ready : Seeking x A c L u v j :=
      ⟨next,lo.le,by omega,l.pc,r.pc,l.ptr,r.ptr,path,
        cut.rest.exhausted cut.draw cut.left cut.right l r⟩
    have charge := cut.balance.empty lo hi left l.cursor
    exact ih.walk held walk (.seek ready) (by omega) (by rw [Deep.price]; omega)
  | some i =>
    change Lazy.Hit h (Deep.linked h s) u j n k i at l
    change Lazy.Hit h (Deep.linked h t) v j n k i at r
    have saved := l.saved (Deep.rowLink h cut.left)
    have charge := cut.balance.hit lo hi left next.ok.book.left cut.draw saved.1 saved.2
    have hit : MatchCut x A c L u v j n k i :=
      ⟨next,lo,hi,scanRoom left cut.room,cut.draw,path,cut.rest.cursor left right,s,t,
        ⟨cut.both.left,cut.left,l,next.space,next.ok.book.left⟩,
        ⟨cut.both.right,cut.right,r,next.other,next.ok.book.right⟩⟩
    have less : rank A c L u j - 40 < B := by omega
    exact (matchStep (walk.held held) hit less).prepend walk (by omega)

#print axioms Scanning.linkedRunReceipt


theorem NewRow.linkedRunReceipt (a' : NewRow x A c L s t j n) (held : Held a b s t)
    (ih : LinkedSmallerReceipts x h a b (rank A c L s j + suffix n 0))
    (hit : LinkedKeepMatch x h a b (rank A c L s j + suffix n 0)) :
    LinkedReceipts x s t (rank A c L s j + suffix n 0) := by
  obtain ⟨u,v,res,go,_,_,l,r⟩ := a'.both.ok.book.fresh x.h x.p a'.deep a'.hi a'.draw a'.left a'.right
  have cut : Scanning x A c L s t j n 0 (rank A c L s j + suffix n 0) :=
    ⟨a'.both,a'.deep,a'.hi,a'.room,a'.draw,a'.spine,a'.rest,a'.left.row,a'.right.row,
      Reserve.freshBalance A c L n a'.zero⟩
  exact cut.linkedRunReceipt held ih hit go (by decide) l r

#print axioms NewRow.linkedRunReceipt


theorem Seeking.linkedPausedReceipt (a' : Seeking x A c L s t j) (hi : j < h.count)
    (room : j = 1 ∨ endAt s j < limitAt s j) (deep : 1 < j) (draw : Drawn c j n)
    (seen : k ≤ Lazy.count n) (l : Paused A s j n k) (r : Paused A t j n k)
    (held : Held a b s t) (ih : LinkedSmallerReceipts x h a b (rank A c L s j))
    (hit : LinkedKeepMatch x h a b (rank A c L s j)) : LinkedReceipts x s t (rank A c L s j) := by
  have f := a'.both
  obtain ⟨one,two⟩ := f.openAt a'.lo a'.hi room
  obtain ⟨row,ptr⟩ := l.restore f.ok.book.left f.left a'.lo hi draw seen
  obtain ⟨row',ptr'⟩ := r.restore f.ok.book.right f.right a'.lo hi draw seen
  obtain ⟨u,v,res,go,_,_,first,last⟩ := f.ok.book.suspended x.h x.p deep hi draw
    ⟨row,a'.pc,a'.ptr,one,ptr⟩ ⟨row',a'.pc',a'.ptr',two,ptr'⟩
  have cut : Scanning x A c L s t j n k (rank A c L s j) :=
    ⟨f,deep,hi,room.resolve_left (by omega),draw,a'.spine,a'.rest.skip j,row,row',
      Reserve.pausedBalance f.ok.book.left deep hi draw seen l L⟩
  exact cut.linkedRunReceipt held ih hit go (by unfold Lazy.tests; split <;> omega) first last

#print axioms Seeking.linkedPausedReceipt

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
