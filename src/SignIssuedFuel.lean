import SignWinningVerify2752
import SignRunResult
import EvaluatedExecuteMono
import EvaluatedExecuteStable
import ExecuteUnfinished
import LeafMarkPlain

/-! Connect an issued signature to the actual limited-fuel signer.
No ordinary-cost premise is needed for the compression bound. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest Uniform2752
open Uniform2752.Digest (Place Mark)
open Verifier.Reference (candidate)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {s u t v old d entry : MachineState} {p : Place} {a : BitVec 256}
  {h : Hash} {k b n j c : Nat} {m : Message} {mark : Mark} {sk : SecretKey}
  {f : Attached.Route.Records p a old d u}

theorem Issued.prefix (issued : Issued f h m mark s b)
    (pre : LeafMark.Runs .sign h entry s k c j) :
    Issued f h m mark entry (j+b) := by
  obtain ⟨sig,last,fee,emit,lim,⟨i,cost,run⟩,data⟩ := issued
  refine ⟨sig,last,fee,emit,lim,⟨i+k,c+cost,?_⟩,data⟩
  intro fuel
  change ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+k) entry) =
    (evalWithAnswerFn h (Riscv.execute image fuel s)).charge c j at pre
  rw [← Nat.add_assoc,pre,run]
  simp only [Execution.charge,Nat.add_assoc]

/-- A fuel cutoff can reduce the charge. Every completed execution
of this signer path is the same successful run. -/
theorem issued_fuel (run : ∀ fuel, evalWithAnswerFn h
    (Riscv.execute image (fuel+97339+n) s) = ⟨.success,v,c,b⟩) (fuel : Nat) :
    let e := evalWithAnswerFn h (Riscv.execute image fuel s)
    e.cycles ≤ c ∧ e.compressions ≤ b ∧
      (e = ⟨.success,v,c,b⟩ ∨
        (e.exit = .unfinished ∧ fuel ≤ e.cycles ∧ fuel < 97339+n)) := by
  intro e
  have total := run fuel
  rw [Nat.add_assoc] at total
  have bounds := evaluated_execute_mono image h fuel s (97339+n)
  rw [total] at bounds
  refine ⟨bounds.1,bounds.2,?_⟩
  by_cases wait : e.exit = .unfinished
  · refine .inr ⟨wait,execute_unfinished_steps_le image h fuel s wait,?_⟩
    by_contra! enough
    have r := run (fuel-(97339+n))
    rw [Nat.add_assoc,Nat.sub_add_cancel enough] at r
    unfold e at wait
    rw [r] at wait
    cases wait
  · exact .inl ((evaluated_execute_stable image h fuel s (97339+n) wait).symm.trans total)

#print axioms Issued.prefix
#print axioms issued_fuel
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
