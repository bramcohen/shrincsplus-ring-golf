import Alias29RingCursor
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open FieldTree.Sr (Amt)
namespace Plan
def elapsed (h j : Nat) := 28+(width h j * (37*cap j+70) + 8)
def countAt (h j : Nat) := width h j * (cap j+1)
def duration (h : Nat) : Nat → Nat
  | 0 => elapsed h 0
  | j+1 => elapsed h (j+1)+duration h j
def blocks (h : Nat) : Nat → Nat
  | 0 => countAt h 0
  | j+1 => countAt h (j+1)+blocks h j

abbrev Output := Nat → Batch.Values
def replace (j : Nat) (z : Batch.Values) (r : Output) : Output := fun i => if i = j then z else r i
def rounds (p : Plan) : Nat → (Nat → Node) → OracleComp HashSpec Output
  | 0,d => (fun z _ => z) <$> (p.stage 0 d).work
  | j+1,d => (p.stage (j+1) d).work >>= fun z => replace (j+1) z <$> rounds p j z.data

inductive Trace (p : Plan) : Nat → (Nat → Node) → MachineState → MachineState → Output → Prop
  | last {d s t z k n} (e : Batch.Complete (p.stage 0 d) s t z k n) :
      Trace p 0 d s t (fun _ => z)
  | cons {d j s t u z k n r} (l : j+1 < 46) (e : Batch.Complete (p.stage (j+1) d) s t z k n)
      (f : Trace p j z.data t u r) : Trace p (j+1) d s u (replace (j+1) z r)

variable {p : Plan} {j k n : Nat} {d : Nat → Node} {s t : MachineState} {z : Batch.Values}
theorem costEq (h : j < 46) : (p.stage j d).total = elapsed p.h j := by
  change elapsed p.h (layer j) = _
  rw [normLayer h]
theorem paid (h : j < 46) (e : Batch.Complete (p.stage j d) s t z k n) : n = countAt p.h j := by
  rw [e.calls]
  change countAt p.h (layer j) = _
  rw [normLayer h]
theorem roundsRun (h : p.Cursor j d s) :
    Amt Sign.image s (p.rounds j d) (duration p.h j)
      (fun t z _ b => Trace p j d s t z ∧ b = blocks p.h j) := by
  induction j generalizing d s with
  | zero =>
    have e := Batch.complete (before h) rfl
    rw [rounds]
    refine mapped e _ (le_of_eq (costEq h.layer)) ?_
    intro t v k n f
    exact ⟨.last f,paid h.layer f⟩
  | succ j ih =>
    have e := Batch.complete (before h) rfl
    rw [rounds,duration]
    rw [costEq h.layer] at e
    refine Amt.bind e (Nat.le_add_right _ _) ?_
    intro t v k n l f
    refine mapped (ih (lower h f)) _ (by omega) ?_
    rintro u r a b ⟨g,bq⟩
    exact ⟨.cons h.layer f g,by rw [paid h.layer f,bq,blocks]⟩

theorem costTables :
    blocks 4 45 = 780911 ∧ blocks 5 45 = 795510 ∧ blocks 6 45 = 810365 ∧
    duration 4 45 = 31666538 ∧ duration 5 45 = 32273262 ∧ duration 6 45 = 32888402 := by decide +kernel
theorem limits (h : Height j) : blocks j 45 ≤ 810365 ∧ duration j 45 ≤ 32888402 := by
  obtain ⟨a,b,c,d,e,f⟩ := costTables
  rcases (show j = 4 ∨ j = 5 ∨ j = 6 by unfold Height at h;omega) with rfl|rfl|rfl
  · rw [a,d];decide
  · rw [b,e];decide
  · rw [c,f];decide
#print axioms roundsRun
#print axioms limits
end Plan
end Alias29.Images.Ring
