import FoldRoundStep
import VerificationChainSteps
import Uniform2752ScreenCensus
namespace Alias29.U2752.FoldRound
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open VerifyChains VerifyStages
open Uniform2752.CountScreen (layer unrank newNX)
set_option autoImplicit false
structure Plan where
 address : Address
 index : Nat → Nat
 pairs : Nat → Pair
variable {im : Image} {g : Plan} {s u v : MachineState} {st stop : Nat} {y : Node}
 {row : Option Word}
variable {start len before fee after : Nat} {A B : Boundary}
end Alias29.U2752.FoldRound
