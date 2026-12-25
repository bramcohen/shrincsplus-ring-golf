import SignCounterPaths
import VerificationFixedHash

/-! A nonfaulting signing prefix under one hash. Each HASH uses the
actual query and answer. The same prefix supplies a fixed-hash cost
bound and a path to its checkpoint. The terminal ECALL is charged once. -/

namespace Alias29.U2752.SignLoop.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Issued
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

inductive Prefix (im : Image) (h : Hash) (post : MachineState → Prop) :
    MachineState → Nat → Nat → Prop where
  | next {s} (ok : post s) : Prefix im h post s 0 0
  | steps {s t k c b o} (run : Steps im s k c t) (tail : Prefix im h post t b o) :
      Prefix im h post s b (c + o)
  | hash {s q b o} (op : QueryAt im q s) (tail : Prefix im h post (writeHash s (h q)) b o) :
      Prefix im h post s (q.blocks + b) o
  | weaken {s b o B O} (run : Prefix im h post s b o) (blocks : b ≤ B) (cost : o ≤ O) :
      Prefix im h post s B O

variable {im : Image} {h : Hash} {post : MachineState → Prop} {s t : MachineState}
  {b o B O : Nat} {fail : Bool}

theorem Prefix.path (run : Prefix im h post s b o) : Path h im False post s := by
  induction run with
  | next ok => exact .next ok
  | steps run _ ih => exact .steps run ih
  | hash op _ ih => exact .hash op ih
  | weaken _ _ _ ih => exact ih

/-- The checkpoint is the actual HALT instruction, with code zero
on issue and one on exhaustion. Budgets include this last instruction. -/
structure Ends (im : Image) (h : Hash) (fail : Bool) (s : MachineState) (b o : Nat) : Prop where
  path : Path h im False (if fail then HaltOne im else Halt im) s
  cost : FixedSegment im h (fun _ => False) s b o

theorem Ends.weaken (endAt : Ends im h fail s b o) (blocks : b ≤ B) (cost : o ≤ O) :
    Ends im h fail s B O :=
  ⟨endAt.path, endAt.cost.weaken blocks cost⟩

theorem Ends.steps {k c : Nat} (run : Steps im s k c t) (endAt : Ends im h fail t b o) :
    Ends im h fail s b (c + o) :=
  ⟨.steps run endAt.path, .steps run endAt.cost⟩

theorem Ends.issue (ok : Halt im s) : Ends im h false s 0 1 :=
  ⟨.next ok, .closed (.stop ok.op (by rw [ok.mode]; simp))⟩

theorem Ends.reject (bad : HaltOne im s) : Ends im h true s 0 1 :=
  ⟨.next bad, .closed (.stop bad.call (by rw [bad.mode]; simp))⟩

theorem Prefix.finish (run : Prefix im h post s b o)
    (tail : ∀ t, post t → Ends im h fail t B O) : Ends im h fail s (b + B) (o + O) := by
  induction run with
  | next ok => simpa using tail _ ok
  | steps run _ ih => rw [Nat.add_assoc]; exact Ends.steps run ih
  | hash op _ ih =>
    refine ⟨.hash op ih.path, ?_⟩
    rw [Nat.add_assoc, ← op.input]
    exact .hash op.op op.mode op.valid (by rw [op.input]; exact ih.cost)
  | weaken _ hb ho ih => exact ih.weaken (Nat.add_le_add_right hb _) (Nat.add_le_add_right ho _)

#print axioms Prefix.path
#print axioms Ends.weaken
#print axioms Ends.steps
#print axioms Ends.issue
#print axioms Ends.reject
#print axioms Prefix.finish
end Alias29.U2752.SignLoop.Counter
