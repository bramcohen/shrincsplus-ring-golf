import SignVisitPrefix

/-! Charge two ordinary cycles on every skip and five on a retry.
The extra cycles for the jump and rejecting HALT come out of one
four-cycle reserve, shared by all scans and paid attempts. -/

namespace Alias29.U2752.SignLoop.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Issued
open Alias29.SignRetry Alias29.SignRetry.Machine
set_option autoImplicit false

variable {im : Image} {h : Hash} {s u : MachineState} {n k slots fuel : Nat} {retry : Bool}

/-- A live counter tail returns with the exact remaining counts.
An empty tail consumes at most four additional cycles and never returns. -/
theorem Tail.finish {ready : MachineState → Prop} {fail : Bool} {B O : Nat}
    (tail : Tail im slots n k retry ready s u) (fits : slots < 2^64)
    (count : regs.left slots (n+1) (k+1) s) (reserve : 4 ≤ O)
    (last : empty retry n k → fail = true)
    (cont : ¬empty retry n k → ∀ v, ready v →
      regs.left slots n (if retry then k else k+1) v → Ends im h fail v B O) :
    Ends im h fail u B ((if retry then 5 else 2) + O) := by
  obtain ⟨same, back, dest, tmp, code, next⟩ := tail
  obtain ⟨v, run, done⟩ := code.run (s := u) rfl fits (same.left count)
  by_cases stop : empty retry n k
  · rw [if_pos stop] at done
    rw [last stop]
    refine (Ends.steps run (Ends.reject done)).weaken (Nat.zero_le _) ?_
    cases retry <;> simp only [steps, Bool.false_eq_true, if_false, if_true] <;>
      split_ifs <;> omega
  · rw [if_neg stop] at done
    refine (Ends.steps run (cont stop v (next v stop done) done.left)).weaken le_rfl ?_
    cases retry <;> simp [steps, empty] at stop ⊢ <;> split_ifs <;> omega

variable {S : Type} {step : Visit S Unit} {ready : S → MachineState → Prop} {p : Plan}

/-- A visit runs up to its counter instructions or successful HALT.
The issue case does not permit an earlier issue in place of a skip or retry. -/
def boundary (im : Image) (slots n k : Nat) (ready : S → MachineState → Prop)
    (s : MachineState) : Decision S → MachineState → Prop
  | .issue => Halt im
  | .skip y => Tail im slots n k false (ready y) s
  | .retry y => Tail im slots n k true (ready y) s

/-- Prices include the returning tails. An issue needs only its HALT. -/
def fitsPrefix (p : Plan) (b o : Nat) : Decision S → Prop
  | .skip _ => b ≤ p.blocks.scan ∧ o + 2 ≤ p.ordinary.scan
  | .retry _ => b ≤ p.blocks.scan + p.blocks.attempt ∧
                o + 5 ≤ p.ordinary.scan + p.ordinary.attempt
  | .issue => b ≤ p.blocks.scan + p.blocks.attempt ∧
               o + 1 ≤ p.ordinary.scan + p.ordinary.attempt

/-- Only the body of a live visit is supplied by the caller. A single
fixed hash determines the decision and every query in that visit. -/
def Bodies (im : Image) (h : Hash) (p : Plan) (fuel slots : Nat)
    (step : Visit S Unit) (ready : S → MachineState → Prop) : Prop :=
  ∀ n < fuel, ∀ k < slots, ∀ x s, ready x s → regs.left slots (n+1) (k+1) s →
    let d := step n k x ()
    ∃ b o, fitsPrefix p b o d ∧ Prefix im h (boundary im slots n k ready s d) s b o

theorem Bodies.visits (body : Bodies im h p fuel slots step ready) (fits : slots < 2^64) :
    Visits im h regs fuel slots step ready := by
  refine visits_of_tails fits ?_
  intro n hn k hk x s ok count _
  obtain ⟨_, _, _, run⟩ := body n hn k hk x s ok count
  refine run.path.bind ?_
  intro u hu
  apply Path.next
  unfold Handoff
  cases d : step n k x () <;> rw [d] at hu
  · exact .inl hu
  · exact .inr hu
  · exact .inr hu

/-- Both counters are positive on entry. A visit spending the last
scan or slot executes its own rejecting exit, so there is no separate
machine path assumption for a state with a zero counter. -/
theorem Bodies.close (body : Bodies im h p fuel slots step ready) (fits : slots < 2^64)
    (reserve : 4 ≤ p.ordinary.finish) (n k : Nat) (hn : n ≤ fuel) (hk : k ≤ slots)
    (more : 0 < n) (room : 0 < k) (x : S) (s : MachineState) (ok : ready x s)
    (count : regs.left slots n k s) :
    Ends im h (exhausted step n k x (fun _ => ())) s (p.blocks.rest n k) (p.ordinary.rest n k) := by
  induction n generalizing k x s with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨b, o, pay, run⟩ := body n hn k hk x s ok count
      rw [exhausted, Prices.visit, Prices.visit]
      cases d : step n k x () with
      | issue =>
        rw [d] at pay run
        obtain ⟨hb, ho⟩ := pay
        exact (run.finish fun _ halt => Ends.issue halt).weaken (by omega) (by omega)
      | skip y =>
        rw [d] at pay run
        obtain ⟨hb, ho⟩ := pay
        have tail : ∀ u, Tail im slots n k false (ready y) s u →
            Ends im h (exhausted step n (k+1) y (fun _ => ())) u
              (p.blocks.rest n (k+1)) (2 + p.ordinary.rest n (k+1)) := by
          intro u atTail
          apply atTail.finish fits count (by unfold Prices.rest; omega)
          · intro last
            have z : n = 0 := by simpa [empty] using last
            subst n
            rfl
          · intro live v hv left
            exact ih _ (by omega) hk (by simp [empty] at live; omega) room y v hv left
        have blocks := p.blocks.skip n k
        have cost := p.ordinary.skip n k
        exact (run.finish tail).weaken (by omega) (by omega)
      | retry y =>
        rw [d] at pay run
        obtain ⟨hb, ho⟩ := pay
        have tail : ∀ u, Tail im slots n k true (ready y) s u →
            Ends im h (exhausted step n k y (fun _ => ())) u
              (p.blocks.rest n k) (5 + p.ordinary.rest n k) := by
          intro u atTail
          apply atTail.finish fits count (by unfold Prices.rest; omega)
          · rintro (z | ⟨_, z⟩)
            · subst n; rfl
            · subst k; cases n <;> rfl
          · intro live v hv left
            simp [empty] at live
            exact ih _ (by omega) (by omega) (by omega) (by omega) y v hv left
        exact (run.finish tail).weaken (by omega) (by omega)

#print axioms Tail.finish
#print axioms Bodies.visits
#print axioms Bodies.close
end Alias29.U2752.SignLoop.Counter
