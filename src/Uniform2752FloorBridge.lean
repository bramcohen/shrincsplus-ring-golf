import Alias29ColumnContest
import Keygen2752
import Admission2752
import VerificationFixedHash
import SignLoopTermination
import HonestCostTransfer
import SignAverageMoment
import IssuedSignatures
set_option autoImplicit false
namespace Uniform2752.FloorBridge
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open Alias29.Contest
open ShrincsGolfCandidate.S2795.Machine.Base (hashCalls ExecSim)
theorem calls_eq_hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
 Alias29.Contest.calls h p = hashCalls h p := rfl
theorem run_calls (sub : Submission) (program : Program) (input : Input sub.sizes program) (h : Hash) :
  Alias29.Contest.calls h (sub.run program input) =
   Alias29.Contest.calls h
    (Riscv.execute (sub.image program) CYCLE_LIMIT (initialState sub program input)) := by
 unfold ShrincsGolf.Submission.run
 rw [calls_bind]
 simp [calls_pure]
theorem machine_calls (sub : Submission) (h : Hash) (sk : SecretKey) :
  Alias29.Contest.calls h (machinePrograms sub .keygen sk) =
   Alias29.Contest.calls h (sub.run .keygen sk) := by
 show Alias29.Contest.calls h ((·.output) <$> sub.run .keygen sk) = _
 exact calls_map h _ _
#print axioms calls_eq_hashCalls
#print axioms run_calls
#print axioms machine_calls
end Uniform2752.FloorBridge
