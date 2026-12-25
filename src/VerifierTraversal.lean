import IssuedSignatures
import VerificationAcross

/-! §3.4. One traversal supplies the two verifier obligations. Each
ordinary step and each HASH spends the corresponding part of the
remaining budget. A distinguished HASH also discharges the pending
message query. Only inputs outside the required acceptance set may
switch to cost evidence alone. -/

namespace Alias29.U2752.Verifier
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open VerifyStages Issued
set_option autoImplicit false

/-- Other calls, even to the same query, may occur on either side
of the marked call. They use the same hash and pay in full. -/
inductive Mark : Option Query → Query → Option Query → Prop where
  | other {p q} : Mark p q p
  | message {q} : Mark (some q) q none

/-- At a cut, pass on the pending query and both unspent allowances. -/
abbrev Cut := Option Query → MachineState → Nat → Nat → Prop

inductive Traversal (im : Image) (h : Hash) (required : Prop) (post : Cut) :
    Option Query → MachineState → Nat → Nat → Prop where
  | next {p s b o} (reached : post p s b o) : Traversal im h required post p s b o
  | outside {p s b o} (bad : ¬required) (cost : Across im h s b o) :
      Traversal im h required post p s b o
  | accept {s b o} (ok : Halt im s) (paid : 1 ≤ o) :
      Traversal im h required post none s b o
  | steps {p s t b o k c} (run : Steps im s k c t) (paid : c ≤ o)
      (tail : Traversal im h required post p t b (o-c)) : Traversal im h required post p s b o
  | hash {p q r s b o} (call : QueryAt im q s) (mark : Mark p q r) (paid : q.blocks ≤ b)
      (tail : Traversal im h required post r (writeHash s (h q)) (b-q.blocks) o) :
      Traversal im h required post p s b o
  | weaken {p s b o B O} (run : Traversal im h required post p s b o)
      (hb : b ≤ B) (ho : o ≤ O) : Traversal im h required post p s B O

abbrev Run (im : Image) (h : Hash) (required : Prop) :=
  Traversal im h required (fun _ _ _ _ => False)

variable {im : Image} {h : Hash} {required : Prop} {post final : Cut}
    {p : Option Query} {s : MachineState} {b o : Nat}

/-- Compose local proofs without having to reconstruct an instruction,
a budget split or the checkpoint state at a caller. -/
theorem Traversal.bind (run : Traversal im h required post p s b o)
    (tail : ∀ r t B O, post r t B O → Traversal im h required final r t B O) :
    Traversal im h required final p s b o := by
  induction run with
  | next reached => exact tail _ _ _ _ reached
  | outside bad cost => exact .outside bad cost
  | accept ok paid => exact .accept ok paid
  | steps run paid _ ih => exact .steps run paid ih
  | hash call mark paid _ ih => exact .hash call mark paid ih
  | weaken _ hb ho ih => exact .weaken ih hb ho

/-- Until the marked HASH the target is a query checkpoint together
with its accepting continuation. Afterwards only the halt remains. -/
def target (im : Image) (h : Hash) : Option Query → MachineState → Prop
  | none => Halt im
  | some q => fun x => QueryAt im q x ∧ Path h im False (Halt im) (writeHash x (h q))

theorem Run.project (run : Run im h required p s b o) :
    Across im h s b o ∧ (required → Path h im False (target im h p) s) := by
  induction run with
  | next reached => exact reached.elim
  | outside bad cost => exact ⟨cost, fun good => (bad good).elim⟩
  | @accept s b o ok paid =>
    have noHash : (s.getReg .x5 = 0 && hashArgumentsValid s) = false := by
      rw [ok.mode]
      simp
    exact ⟨.done (.closed (.stop ok.op noHash)) (Nat.zero_le _) paid, fun _ => .next ok⟩
  | steps run paid _ ih =>
    exact ⟨.steps run paid ih.1, fun good => .steps run (ih.2 good)⟩
  | hash call mark paid _ ih =>
    refine ⟨.hash call.op call.mode call.valid ?_ ?_, ?_⟩
    · rw [call.input]
      exact paid
    · rw [call.input]
      exact ih.1
    · intro good
      cases mark with
      | other => exact .hash call (ih.2 good)
      | message => exact .next ⟨call, ih.2 good⟩
  | weaken _ hb ho ih => exact ⟨ih.1.weaken hb ho, ih.2⟩

#print axioms Traversal.bind
#print axioms Run.project
end Alias29.U2752.Verifier
