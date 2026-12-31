import Uniform2752GiveUpRun
import PaidSignPrefix
namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream msg
structure Tariff where
 fee : Digest.Place → BitVec 256 → Nat
 skip : Nat
 setup : Nat
abbrev St := History Digest.Place × (Fin (2^25) → BitVec 256)
variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query} {mark : Digest.Mark}
 {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
namespace PaidFacts2
variable {cj : RunJob s m D mark visit} {T : Tariff} {V : ℕ → ℕ → St → ℝ}
end PaidFacts2
end
end Uniform2752.GiveUp
