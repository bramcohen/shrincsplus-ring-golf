import VerifierTopSteps
namespace Alias29.U2752.Verifier.Last
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup Alias29.Images.Pk
open Uniform2752.Digest (Token)
set_option autoImplicit false
variable {s t : MachineState} {q : Field139} {m : Token} {x : Node} {pk : PublicKey}
def stage (pk : PublicKey) :
    VerifyStages.Stage image (fun s => ∃ q m x, Entry s q m x pk)
     (fun t => ∃ p, Compare.Entry t p pk) 0 := by
 refine ⟨0, 95, le_rfl, ?_⟩
 rintro s ⟨q, m, x, e⟩
 by_cases ok : candidate q m x pk < 131 * 2^120
 · obtain ⟨_, steps, ready, _⟩ := e.advance ok
   exact .weaken (.steps steps (.next ⟨_, ready⟩)) le_rfl (by unfold count; split <;> decide)
 · obtain ⟨_, r⟩ := e.reject (not_lt.mp ok)
   exact .weaken (.steps r.steps (.stop r.halt (by rw [r.mode]; rfl))) le_rfl (by decide)
#print axioms stage
end Alias29.U2752.Verifier.Last
