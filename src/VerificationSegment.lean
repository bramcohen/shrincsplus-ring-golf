import SimRunReject
import VerificationResidual

/-! Composing verification code across HASH and ordinary instructions.
A segment can reach its continuation, halt or fault. The latter two cases
keep the prefix cost and skip every remaining segment. -/

namespace ShrincsGolf.Riscv
open OracleComp OracleSpec RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (execute_pure_ordinary_none)

/-- Local evidence for a block budget and an ordinary-cycle budget.
The postcondition describes the *continuing* states only. `hash` charges
all blocks and needs a continuation for every possible answer. -/
inductive Segment (image : Image) (post : MachineState → Prop) :
    MachineState → Nat → Nat → Prop where
  | next {s} (hp : post s) : Segment image post s 0 0
  | miss {s} (hf : fetch image s = none) : Segment image post s 0 0
  | fault {s i} (hf : fetch image s = some i) (hne : i ≠ .base .ECALL)
      (hs : ordinaryStep s i = none) : Segment image post s 0 1
  | stop {s} (hf : fetch image s = some (.base .ECALL))
      (hs : (s.getReg .x5 = 0 && hashArgumentsValid s) = false) : Segment image post s 0 1
  | steps {s t k c b o} (run : Steps image s k c t) (tail : Segment image post t b o) :
      Segment image post s b (c + o)
  | hash {s b o} (hf : fetch image s = some (.base .ECALL))
      (h0 : s.getReg .x5 = 0) (hv : hashArgumentsValid s = true)
      (tail : ∀ a, Segment image post (writeHash s a) b o) :
      Segment image post s ((hashInput s).blocks + b) o
  | weaken {s b o B O} (run : Segment image post s b o) (hb : b ≤ B) (ho : o ≤ O) :
      Segment image post s B O

namespace Segment
variable {image : Image} {post final : MachineState → Prop} {s : MachineState} {b o : Nat}

/-- A stopped branch needs no proof about the next routine. -/
theorem bind {b' o' : Nat} (run : Segment image post s b o)
    (next : ∀ t, post t → Segment image final t b' o') :
    Segment image final s (b + b') (o + o') := by
  induction run with
  | next hp => simpa using next _ hp
  | miss hf => exact (miss hf).weaken (by omega) (by omega)
  | fault hf hne hs => exact (fault hf hne hs).weaken (by omega) (by omega)
  | stop hf hs => exact (stop hf hs).weaken (by omega) (by omega)
  | steps run _ ih => rw [Nat.add_assoc]; exact steps run ih
  | hash hf h0 hv _ ih => rw [Nat.add_assoc]; exact hash hf h0 hv ih
  | weaken _ hb ho ih => exact ih.weaken (Nat.add_le_add_right hb _) (Nat.add_le_add_right ho _)

/-- An instruction limit can cut a segment short. Even that prefix stays
within both bounds. -/
def Within (image : Image) (s : MachineState) (b o : Nat) : Prop :=
  ∀ (h : Hash) (fuel : Nat),
    let r := evalWithAnswerFn h (execute image fuel s)
    r.compressions ≤ b ∧ r.residual ≤ o

private theorem ordinary {t : MachineState} {k c : Nat}
    (run : Steps image s k c t) (tail : Within image t b o) : Within image s b (c + o) := by
  induction run with
  | refl => simpa using tail
  | @step s t u i k c hf hs _ ih =>
    intro h fuel
    cases fuel with
    | zero => simp [execute, Execution.residual]
    | succ n =>
      have bound := ih tail h n
      rw [execute_ordinary n hf hs, evalWithAnswerFn_map]
      simp only [Execution.charge, Execution.residual, Nat.zero_add] at bound ⊢
      omega

/-- Soundness for the pinned RISC-V interpreter, without a success,
well-formedness or fuel premise. -/
theorem sound (run : Segment image (fun _ => False) s b o) : Within image s b o := by
  induction run with
  | next hp => exact hp.elim
  | miss hf =>
    intro h fuel
    cases fuel <;> simp [execute, hf, Execution.residual]
  | fault hf hne hs =>
    intro h fuel
    cases fuel with
    | zero => simp [execute, Execution.residual]
    | succ n => simp [execute_pure_ordinary_none n hf hne hs, Execution.residual]
  | @stop s hf hs =>
    intro h fuel
    cases fuel with
    | zero => simp [execute, Execution.residual]
    | succ n =>
      simp only [execute, hf, hs, Bool.false_eq_true, if_false]
      split <;> simp [Execution.residual]
  | steps run _ ih => exact ordinary run ih
  | @hash s b o hf h0 hv _ ih =>
    intro h fuel
    cases fuel with
    | zero => simp [execute, Execution.residual]
    | succ n =>
      have bound := ih (h (hashInput s)) h n
      rw [execute_hash n hf h0 hv, evalWithAnswerFn_bind, evalWithAnswerFn_map]
      simp only [Execution.charge, Execution.residual, Nat.mul_add, Nat.add_sub_add_left]
      exact ⟨Nat.add_le_add_left bound.1 _, bound.2⟩
  | weaken _ hb ho ih =>
    intro h fuel
    exact ⟨(ih h fuel).1.trans hb, (ih h fuel).2.trans ho⟩

#print axioms bind
#print axioms sound
end Segment
end ShrincsGolf.Riscv

-- rss41001
