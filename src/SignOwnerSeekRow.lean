import SignOwnerSeekResult
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}
variable {d e : Nat → Nat} {q : Hash} {v w : MachineState} {a b : Nat}
open Lazy (source peer count)
open Attached.Route (WalkFrame OwnerInputs)

theorem Request.leaf (r : Request h s c j) (q : Hash) (leaf : h.count ≤ j)
    (room : endAt s j < limitAt s j) : Solved h q s c j := by
  obtain ⟨x,front,pc,ptr,f,_,space⟩ := r.ready.active.tip leaf r.hi r.pc r.ptr room
  have p := r.ready.kept f
  obtain ⟨u,t,menu⟩ := p.active.menu leaf r.hi pc ptr space p.params q
  have used := charge_tip p.active leaf r.hi menu space
  refine (Prefix.steps front f).finish ⟨t,bump c j 1,
    .menu p.active leaf r.hi menu space,.append menu.update,
    .inr ⟨⟨p.menu leaf menu,menu.pc,menu.ptr⟩,?_,by omega⟩⟩
  rw [bump,if_pos rfl]

theorem Request.child (r : Request h s c j) (hi : j < h.count)
    (a : Waiting s c j n) (room : endAt s j < limitAt s j) :
    ∃ x, Steps image s (Lazy.tests j+12) (Lazy.tests j+12) x ∧ Kept s x ∧
      Request h x c (source j n) := by
  have openNode : Lazy.openAt s j := .inr (by rw [BitVec.ult,decide_eq_true_eq]; exact room)
  obtain ⟨x,run,here,ptr,f,_,_⟩ :=
    r.ready.active.descend (Nat.le_of_lt r.lo) hi r.pc r.ptr openNode a.step a.cursor
  have := r.lo
  exact ⟨_,run,f,r.ready.kept f,by unfold source; omega,by unfold source; omega,here,ptr⟩

theorem Prepared.hit (p : Prepared h s c j) (lo : 1 < j) (hi : j < h.count)
    (out : Appended h q s t c j n k r) (draw : Drawn (bump c j 1) j n) : Solved h q s c j := by
  have used := charge_hit lo.le hi out
  exact ⟨_,_,.insert lo.le hi out,.append out.update,
    .inr ⟨⟨p.insert out draw,out.pc,out.ptr⟩,by rw [bump,if_pos rfl],by omega⟩⟩

/-- On a miss the next request is for the same parent with one more
child draw completed. The source and partner can be different. -/
structure Again (h : Height) (q : Hash) (s t : MachineState) (c d : Nat → Nat)
    (j : Nat) : Prop where
  lead : Prefix h q s t c d j
  seek : Request h t d j
  fresh : ∃ n, Waiting t d j n

theorem scan (q : Hash) (v : Prepared h s c j) (lo : 1 < j) (hi : j < h.count)
    (room : endAt s j < limitAt s j) (draw : Drawn c j n)
    (steps : Steps image s a a t) (x : Scanned h s t c j n k r) :
    Solved h q s c j ∨ Again h q s t c c j := by
  have after := v.scan x
  have lead := Prefix.scan (q := q) steps x
  rcases x.finish v.active lo hi room draw q with ⟨miss,next,_⟩|⟨i,u,cost,_,_,out,d⟩
  · exact .inr ⟨lead,⟨after.restore (.fresh next),lo,by omega,miss.pc,miss.ptr⟩,_,next⟩
  · exact .inl (lead.finish (after.hit lo hi out d))
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}
variable {d e : Nat → Nat} {q : Hash} {v w : MachineState} {a b : Nat}
open Lazy (source peer count)
open Attached.Route (WalkFrame OwnerInputs)

theorem Request.resume (r : Request h s c j) (hi : j < h.count)
    (a : Waiting s c j n) (room : endAt s j < limitAt s j)
    (child : Solved h q s c (source j n)) :
    Solved h q s c j ∨ ∃ t d, Again h q s t c d j ∧ remaining h t < remaining h s := by
  obtain ⟨u,d,out⟩ := child
  rcases out.exit with ⟨i,below,full⟩|⟨back,added,less⟩
  · exact .inl ⟨_,_,out.path,out.earlier.lower,.inl ⟨_,.child below,full⟩⟩
  have narrow : j < 64 := lt_of_lt_of_le hi (width h).2
  have parent := out.earlier.parent r.lo.le narrow
  have draw := out.earlier.draw r.lo.le narrow a added
  have lead : Prefix h q s u c d j := ⟨out.path,out.earlier.lower,parent.count⟩
  have ready := back.ready
  rw [show source j n / 2 = j by unfold source; omega] at ready
  obtain ⟨t,cost,steps,action⟩ := ready.active.resume r.lo.le hi back.pc back.ptr
    (parent.step a.step) draw.available
  rcases scan q ready r.lo hi (parent.room room) draw steps action with done|next
  · exact .inl (lead.finish done)
  · exact .inr ⟨t,d,⟨lead.trans next.lead,next.seek,next.fresh⟩,
      lt_of_le_of_lt next.lead.path.debit less⟩

theorem Request.restart (r : Request h s c j) (q : Hash) (hi : j < h.count)
    (room : endAt s j < limitAt s j) (a : Pending s c j n k) :
    Solved h q s c j ∨ ∃ t, Again h q s t c c j := by
  have openNode : Lazy.openAt s j := .inr (by rw [BitVec.ult,decide_eq_true_eq]; exact room)
  obtain ⟨t,cost,steps,action⟩ := r.ready.active.restart r.lo.le hi r.pc r.ptr
    openNode a.step a.drawn.available a.seen a.cursor
  rcases scan q (r.ready.except j) r.lo hi room a.drawn steps action with done|next
  · exact .inl done
  · exact .inr ⟨_,next⟩

/-- Bound the next request by the unused slots, current node and whether
one saved-cursor restart is still possible before the next descent. -/
def rank (h : Height) (s : MachineState) (j : Nat) (pending : Bool) :=
  256*remaining h s + 2*(128-j) + (if pending then 1 else 0)

theorem rank_child {pending : Bool} (lo : 1 < j) (hi : j < h.count) (n : Nat) (f : Kept s t) :
    rank h t (source j n) true < rank h s j pending := by
  have := width h
  unfold rank source
  rw [kept h f]
  split <;> omega

theorem rank_next {pending : Bool} (less : remaining h t < remaining h s) :
    rank h t j false < rank h s j pending := by
  unfold rank
  split <;> omega

theorem rank_fresh (a : Again h q s t c c j) : rank h t j false < rank h s j true := by
  have := a.lead.path.debit
  simp only [rank,Bool.false_eq_true,if_false,if_true]
  omega
end
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
