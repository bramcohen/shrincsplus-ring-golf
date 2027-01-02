import SignOwnerSeekRow
import SignOwnerSeekBudget

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}
variable {d e : Nat → Nat} {q : Hash} {v w : MachineState} {a b : Nat}
open Lazy (source peer count)
open Attached.Route (WalkFrame OwnerInputs)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

theorem Request.phase (r : Request h s c j) (hi : j < h.count) {pending : Bool}
    (entry : pending = true ∨ ∃ n, Waiting s c j n) :
    (∃ n, Waiting s c j n) ∨ (pending = true ∧ ∃ n k, Pending s c j n k) := by
  rcases entry with allowed | fresh
  · cases r.ready.phase j r.lo.le hi (by have := r.lo; omega) with
    | fresh a => exact .inl ⟨_,a⟩
    | saved a => exact .inr ⟨allowed,_,_,a⟩
  · exact .inl fresh

private theorem execute (q : Hash) (fuel : Nat) (pending : Bool) (r : Request h s c j)
    (entry : pending = true ∨ ∃ n, Waiting s c j n) (bound : rank h s j pending ≤ fuel) :
    Solved h q s c j := by
  induction fuel using Nat.strong_induction_on generalizing s c j pending with
  | h fuel ih =>
    by_cases room : endAt s j < limitAt s j
    · by_cases inner : j < h.count
      · rcases r.phase inner entry with ⟨n,a⟩|⟨allowed,n,k,a⟩
        · obtain ⟨x,down,keep,req⟩ := r.child inner a room
          have lt := lt_of_lt_of_le (rank_child (pending := pending) r.lo inner n keep) bound
          have child := ih _ lt true req (.inl rfl) le_rfl
          rcases r.resume inner a room ((Prefix.steps down keep).finish child) with
            done|⟨t,d,next,less⟩
          · exact done
          have lt' := lt_of_lt_of_le (rank_next (j := j) (pending := pending) less) bound
          exact next.lead.finish (ih _ lt' false next.seek (.inr next.fresh) le_rfl)
        · subst pending
          rcases r.restart q inner room a with done | ⟨t,next⟩
          · exact done
          have lt := lt_of_lt_of_le (rank_fresh next) bound
          exact next.lead.finish (ih _ lt false next.seek (.inr next.fresh) le_rfl)
      · exact r.leaf q (Nat.le_of_not_lt inner) room
    · exact r.full q (Nat.le_of_not_lt room)

/-- Service any nonroot subtree, including suspended internal nodes,
until one new entry is returned or a full-list handler is reached. -/
theorem Request.service (r : Request h s c j) (q : Hash) : Solved h q s c j :=
  execute q _ true r (.inl rfl) le_rfl

/-- At installation the first request descends through the root into
the left subtree. No intervening run or phase assumptions are needed. -/
theorem first (e : Installed h t) (a : Menu.AtSeek h s t) (q : Hash) :
    Solved h q t (fun _ => 0) 2 := by
  have init := initial e a
  have low : 1 < h.count := by cases h <;> decide
  have wait := (start e a).2 1 le_rfl low
  obtain ⟨x,down,here,ptr,keep,_,_⟩ :=
    init.active.descend le_rfl low a.seek.pc a.seek.node (.inl rfl) wait.step wait.cursor
  have req : Request h x (fun _ => 0) 2 := ⟨init.kept keep,by decide,by omega,here,ptr⟩
  exact (Prefix.steps down keep).finish (req.service q)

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

end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
