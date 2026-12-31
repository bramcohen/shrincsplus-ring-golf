import HonestRetryBound
import HonestSignCutoff
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Embedding.Basic
import HonestSaltWire
namespace Alias29.Contest.SaltWire
open OracleComp ShrincsGolf RiscvZkvm.Rv64
open scoped Classical
noncomputable section
variable {α S : Type} {p : OracleComp HashSpec (RunResult α)}
 (model : CostBound p BUDGET_SIGN) (lost : OracleComp HashSpec Bool) (s : MachineState)
def pool (s : MachineState) : Finset Query :=
 insert (seed s) (Finset.univ.image (message s))
variable {fuel slots : Nat}
open Alias29.SignRetry
end
end Alias29.Contest.SaltWire
