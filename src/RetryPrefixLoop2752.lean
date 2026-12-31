import RetryPrefix2752
import Uniform2752Loop
import HonestSaltHistory
import HonestSaltQueries
namespace Uniform2752.RetryPrefix
open ShrincsGolf RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2752.Loop (Job History)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint stream seed message index
abbrev Env (D : Finset Query) (fuel : ℕ) :=
 (D → BitVec 256) × (Fin fuel → BitVec 256)
variable {D : Finset Query} {fuel slots : ℕ}
def restore (s : MachineState) (h : Hash) {fuel : ℕ} (tape : Fin fuel → BitVec 256) : Hash :=
 Function.extend (fun i : Fin fuel => index s h i.val) tape h
def table (s : MachineState) {D : Finset Query} {fuel : ℕ} (x : Env D fuel) : Hash :=
 restore s (hide s (extend D ∅ x.1)) x.2
variable {Pl Out : Type} (J : Job Pl Out) (m : Message) (s : MachineState)
def driver (fuel : ℕ) (h : Hash) : Visit (History Pl) Unit :=
 Loop.visitAt J m (start (h (seed s))) fuel h
def attempt (D : Finset Query) (fuel : ℕ) : Step (History Pl) (Env D fuel) :=
 fun n k fs x => driver J m s fuel (table s x) n k fs ()
end
end Uniform2752.RetryPrefix
