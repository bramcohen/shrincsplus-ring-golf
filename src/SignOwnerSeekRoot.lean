import SignOwnerSeekService
import SignOwnerSeekBudget

/-! The root alternates requests to frames two and three until a
descendant is full or the first root match enters the callback site.
No assumptions on child executions or record labels are required. -/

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

structure AtRoot (h : Height) (s : MachineState) (c : Nat → Nat) (n : Nat) : Prop where
  ready : Prepared h s c 0
  pc : s.pc = h.seek
  ptr : s.getReg .x4 = framePtr 1
  waiting : Waiting s c 1 n

structure Matched (h : Height) (t : MachineState) (d : Nat → Nat) : Prop where
  ready : Prepared h t d 0
  pc : t.pc = loc h.seek 90
  ptr : t.getReg .x4 = framePtr 1
  pair : ∃ s n i, Lazy.Row s 1 n 0 ∧ Lazy.Hit h s t 1 n 0 i ∧ Drawn d 1 n

def Exit (h : Height) (t : MachineState) (d : Nat → Nat) :=
  (∃ i, Saturated h t d i) ∨ Matched h t d

theorem AtRoot.child (r : AtRoot h s c n) (q : Hash) : Solved h q s c (source 1 n) := by
  have hi : 1 < h.count := by cases h <;> decide
  obtain ⟨x,down,here,ptr,f,_,_⟩ := r.ready.active.descend le_rfl hi r.pc r.ptr (.inl rfl)
    r.waiting.step r.waiting.cursor
  have req : Request h x c (source 1 n) :=
    ⟨r.ready.kept f,by unfold source; omega,by unfold source; omega,here,ptr⟩
  exact (Prefix.steps down f).finish (req.service q)

theorem AtRoot.turn (r : AtRoot h s c n) (q : Hash) :
    ∃ t d, Path h q s t ∧ (Exit h t d ∨ (AtRoot h t d (n+1) ∧ remaining h t < remaining h s)) := by
  obtain ⟨u,d,x⟩ := r.child q
  rcases x.exit with ⟨i,_,full⟩|⟨back,added,less⟩
  · exact ⟨u,d,x.path,.inl (.inl ⟨i,full⟩)⟩
  have ready := back.ready
  rw [show source 1 n / 2 = 1 by unfold source; omega] at ready
  have draw := x.earlier.draw le_rfl (by decide) r.waiting added
  have step := (x.earlier.parent le_rfl (by decide)).step r.waiting.step
  have hi : 1 < h.count := by cases h <;> decide
  obtain ⟨t,cost,steps,action⟩ :=
    ready.active.resume le_rfl hi back.pc back.ptr step draw.available
  have scan := Path.scan (q := q) steps action
  have endState := ready.scan action
  refine ⟨t,d,x.path.trans scan,?_⟩
  rcases action.result with ⟨_,miss⟩|⟨i,_,hit⟩
  · have next := draw.advance miss action.row
    exact .inr ⟨⟨endState.restore (.fresh next),miss.pc,miss.ptr,next⟩,lt_of_le_of_lt scan.debit less⟩
  · have saved := hit.saved action.row
    exact .inl (.inr ⟨endState.restore (.saved ⟨draw,saved.1.step,saved.2,saved.1.seen⟩),
      hit.pc,hit.ptr,_,_,_,action.row,hit,draw⟩)

theorem AtRoot.run {s : MachineState} {c : Nat → Nat} {n : Nat} (r : AtRoot h s c n)
    (q : Hash) : ∃ t d, Path h q s t ∧ Exit h t d := by
  obtain ⟨u,d,x,stop|⟨next,less⟩⟩ := r.turn q
  · exact ⟨u,d,x,stop⟩
  obtain ⟨t,e,y,out⟩ := next.run q
  exact ⟨t,e,x.trans y,out⟩
termination_by remaining h s
decreasing_by exact less

/-- Start with the installed owner heap. A single bound covers all
nonroot services, including returns to suspended rows. -/
theorem run (e : Installed h t) (a : Menu.AtSeek h s t) (q : Hash) :
    ∃ u d b, MenuMiss.Path q t u b ∧ b + remaining h u ≤ allowance h ∧
      Path h q t u ∧ Exit h u d := by
  have hi : 1 < h.count := by cases h <;> decide
  have r : AtRoot h t (fun _ => 0) 0 :=
    ⟨initial e a,a.seek.pc,a.seek.node,(start e a).2 1 le_rfl hi⟩
  obtain ⟨u,d,path,out⟩ := r.run q
  obtain ⟨b,paid,bound⟩ := path.paid
  rw [installed e] at bound
  exact ⟨u,d,b,paid,by omega,path,out⟩

#print axioms AtRoot.turn
#print axioms AtRoot.run
#print axioms run
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
