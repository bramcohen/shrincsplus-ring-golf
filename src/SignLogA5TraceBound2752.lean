import HT3LaunchOrderedPrefix2752
import LeafRetained
import HonestCompressionBlocks
import SignLogFloorSpan2752

/-! Ordered inclusion becomes equality at the compression bound.
See SignLogA5ChainTrace2752.md. -/
namespace Alias29.U2752.Signer.HT3Marks.Ordered
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Asked (calls)
open HT3.Launch.Group (CallTrace)
open LeafMark (Runs Mode)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
noncomputable section

def asked (h : Hash) (s : MachineState) (n : Nat) :=
  calls h (Riscv.execute Mode.sign.image n s)

variable {h : Hash} {s t : MachineState} {n c b : Nat} {qs : List Query}

theorem readout (a : CallTrace .sign h s t n qs) : asked h s n = qs := by
  have eq := a.path 0
  rw [Nat.zero_add] at eq
  change asked h s n = qs ++ [] at eq
  rwa [List.append_nil] at eq

theorem splitAt (a : Retained.Trace h s t n) (m : Nat) :
    asked h s (n+m) = asked h s n ++ asked h t m := by
  obtain ⟨_,_,path⟩ := a
  rw [Nat.add_comm n m]
  exact (CallTrace.of_run path).path m

theorem bound (a : Runs .sign h s t n c b) : (asked h s n).length ≤ b := by
  have eq := a 0
  rw [Nat.zero_add,evaluated_execute_zero] at eq
  have budget : (evalWithAnswerFn h (Riscv.execute Mode.sign.image n s)).compressions = b :=
    congrArg Execution.compressions eq
  rw [Riscv.execute_compressions,Alias29.Contest.compBlocks_eq_calls_add] at budget
  rw [asked,SignFloor.length_calls]
  exact le_trans (Nat.le_add_right _ _) budget.le

theorem saturated (a : Runs .sign h s t n c b)
    (inc : qs.Sublist (asked h s n)) (len : qs.length = b) : CallTrace .sign h s t n qs := by
  have eq := inc.eq_of_length (Nat.le_antisymm inc.length_le ((bound a).trans len.ge))
  rw [eq]
  exact CallTrace.of_run a

#print axioms readout
#print axioms splitAt
#print axioms bound
#print axioms saturated
end
end Alias29.U2752.Signer.HT3Marks.Ordered
