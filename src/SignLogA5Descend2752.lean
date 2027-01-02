import SignLogA5Capacity2752

/-! See SignLogA5Induction2752.md. -/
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

open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}

open Stores.Owner.Heap (Waiting)
open Stores.Owner.Lazy (source openAt)

theorem sameFrames (f : TopSeek.Kept s u) (g : TopSeek.Kept t v) (c : ℕ → ℕ) (i : ℕ) :
    Across c c s t u v i := by
  refine ⟨congrFun f.mem _,congrFun g.mem _,?_,?_,rfl,rfl⟩ <;>
    simp only [endAt,limitAt,word,MachineState.getMem,f.mem]

theorem sameUpdate (f : TopSeek.Kept s u) : Update s u 1 0 :=
  offUpdate (fun z _ => congrFun f.mem z)

theorem Both.same (w : Both x A c L s t) (f : TopSeek.Kept s u) (g : TopSeek.Kept t v) :
    Both x A c L u v := by
  have l : OffCursor s u := fun z _ => congrFun f.mem z
  have r : OffCursor t v := fun z _ => congrFun g.mem z
  refine ⟨w.origins.same w.ok.book.left (unchangedOff l) (copyOff l),w.ok.off l r (w.ok.book.same f.mem g.mem).frames,w.ctx.off l r,
    w.dir.off w.ok.book.left l r,w.heads.scan l,w.left.kept f,w.right.kept g,
    w.space.update (sameUpdate f),w.other.update (sameUpdate g),
    keptControl w.ctrl f,keptControl w.ctrl' g,?_,?_⟩
  · exact (g.regs _ (by decide)).trans (w.twins.trans (f.regs _ (by decide)).symm)
  · rw [(cursorStable l).quiet.number]; exact w.more

theorem Both.room (w : Both x A c L s t) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) : endAt t j < limitAt t j := by
  rw [w.ctx.desc.limits j lo hi,w.ok.book.frames.finish lo hi]
  exact room

theorem Both.openAt (w : Both x A c L s t) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : j = 1 ∨ endAt s j < limitAt s j) : openAt s j ∧ openAt t j := by
  rcases room with top|free
  · exact ⟨.inl top,.inl top⟩
  exact ⟨.inr (by rw [BitVec.ult,decide_eq_true_eq]; exact free),
    .inr (by rw [BitVec.ult,decide_eq_true_eq]; exact w.room lo hi free)⟩

theorem Seeking.descend (atNode : Seeking x A c L s t j) (hi : j < h.count)
    (room : j = 1 ∨ endAt s j < limitAt s j)
    (l : Waiting s c j n) (r : Waiting t c j n)
    (ih : Smaller x h a b (rank A c L s j)) (held : Held a b s t) :
    Within x a b s t (rank A c L s j) := by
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

theorem Seeking.descendBlocks (atNode : Seeking x A c L s t j) (hi : j < h.count)
    (room : j = 1 ∨ endAt s j < limitAt s j)
    (l : Waiting s c j n) (r : Waiting t c j n)
    (ih : BlockSmaller x h a b (rank A c L s j)) (held : Held a b s t) :
    OwnerBlockRun (SuccessAt x a b) x.h x.p s (blockAllowance c L s) := by
  have lo := atNode.lo
  have w := atNode.both
  obtain ⟨one,two⟩ := w.openAt lo atNode.hi room
  obtain ⟨u,go,pc,ptr,f⟩ := First.descendRun (w.left.node lo hi l.step) atNode.pc atNode.ptr one l.cursor
  obtain ⟨v,go',pc',ptr',g⟩ := First.descendRun (w.right.node lo hi r.step) atNode.pc' atNode.ptr' two r.cursor
  have out : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by rw [pc]; cases h <;> decide
  have walk := staticWalk x go go' f g out (pc'.trans pc.symm)
  have dry := drySteps (Issue.OwnerExit.stopped x.h go out) go
  have spine := atNode.spine.push (n := n) ⟨lo,hi,room,l,r⟩
  have next : Seeking x A c L u v (source j n) :=
    ⟨w.same f g,by unfold source; omega,by unfold source; omega,pc,pc',ptr,ptr',
      spine.move (fun i _ _ _ => sameFrames f g c i),
      atNode.rest.move (fun i _ _ _ => sameFrames f g c i)⟩
  have charge := Reserve.rankDescend (sameUpdate f) lo hi A c L n
  have less : rank A c L u (source j n) < rank A c L s j := by omega
  have tail := ih less (walk.held held) (.seek next)
  rw [blockAllowance_keep (sameUpdate f) (congrArg BitVec.toNat walk.left.quiet.number)] at tail
  exact tail.prependDry walk dry

#print axioms sameFrames
#print axioms sameUpdate
#print axioms Both.same
#print axioms Both.room
#print axioms Both.openAt
#print axioms Seeking.descend
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
