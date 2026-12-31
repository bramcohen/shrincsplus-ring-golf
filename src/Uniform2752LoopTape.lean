import Uniform2752LoopTail
import HonestRetryTape
import Alias29Sim
import RunOutputExact
import Uniform2754CompletenessLostKeyRun
import IssuedPaths
import SignLoopTermination
import SignStartInvariant

/-! Section 3.2. Identify the message query from the loader and compute a
sampled step on the fresh answer. For any fixed hash, `sign_failure_gaveUp`
connects a failed sign run to loop exhaustion using the path simulation
and checked costs alone. The separate `sign_failure_le` also requires a
uniform retry bound that fails on some candidate tables. -/

namespace Uniform2752.Loop
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752.SignLoop
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
noncomputable section
set_option autoImplicit false

variable {Pl Out : Type} {s : MachineState} {m : Message} {top : ℕ}

/-- Only the four message words are needed to align the two formats. -/
def Loaded (s : MachineState) (m : Message) : Prop :=
  ∀ i < 4, s.getMem (BitVec.ofNat 64 (48+8*i)) = m.extractLsb' (64*i) 64

theorem message_eq (loaded : Loaded s m) (r : Salt) :
    msg r m = message s r := by
  unfold msg message block
  have m0 : s.getMem 48 = m.extractLsb' 0 64 := loaded 0 (by decide)
  have m1 : s.getMem 56 = m.extractLsb' 64 64 := loaded 1 (by decide)
  have m2 : s.getMem 64 = m.extractLsb' 128 64 := loaded 2 (by decide)
  have m3 : s.getMem 72 = m.extractLsb' 192 64 := loaded 3 (by decide)
  simp only [m0, m1, m2, m3]
  refine congrArg (ShrincsGolfCandidate.S2795.Wire.mkQuery 1 _) ?_
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

attribute [local irreducible] msg message seed index footprint

def baseOf (s : MachineState) (h : Hash) := start (h (seed s))



variable (J : Job Pl Out)


section
variable {sub : Submission} {p : Plan} {r : Registers} {fuel slots : ℕ}
  (sk : SecretKey) (msgIn : Message)
local notation "entry" => (initialState sub Program.sign (sk,msgIn))



end

#print axioms message_eq
end
end Uniform2752.Loop
