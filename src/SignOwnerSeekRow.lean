import SignOwnerSeekLeaf

/-! Resume a parent row after a request at either child, or restart
from a cursor left by an earlier matched insertion. The child may have
served arbitrarily deep requests before returning to this parent. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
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

#print axioms Request.resume
#print axioms Request.restart
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
