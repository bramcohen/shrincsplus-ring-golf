import Uniform2752AskedReads
import Alias29Rv

/-! The raw endpoint and its exact hash-call prefix at one fuel.
See docs/reduction/SharedPaidTimedPrefix2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

/-- The endpoint and the call decomposition are witnessed at one time. -/
def TimedCalls (h : Hash) (im : Image) (s t : MachineState) (qs : List Query) : Prop :=
  ∃ n, ((evalWithAnswerFn h (execute im n s)).exit = .unfinished ∧
    (evalWithAnswerFn h (execute im n s)).state = t) ∧
    ∀ fuel, Uniform2752.Asked.calls h (execute im (fuel + n) s) = qs ++ Uniform2752.Asked.calls h (execute im fuel t)

end Alias29.U2752.LogCap.Price
