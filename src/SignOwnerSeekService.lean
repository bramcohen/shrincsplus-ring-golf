import SignOwnerSeekRow

/-! Execute one complete nonroot service from a seek. Recursion alternates
child descent with parent scans. A returned record consumes a slot, and
a saved row can restart at most once before the next child descent. -/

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

#print axioms Request.service
#print axioms first
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
