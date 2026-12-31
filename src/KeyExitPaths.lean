import KeyExitSteps
import EvaluatedPrefixHalt
import IssuedSignatures
import VerificationStages
namespace Alias29.U2752.KeyExit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
structure Ready (im : Image) (computed supplied : PublicKey) (s : MachineState) : Prop where
 here : CodeAt im s.pc code
 key : Stored s supplied
 buf : Packed s computed
variable {im kg sg vf : Image} {s t : MachineState} {computed supplied : PublicKey} {k : ℕ}
theorem Done.segment (d : Done im s t k computed supplied) :
  Segment im (fun _ => False) s 0 (k + 1) :=
 .steps d.steps (.stop d.halt (by rw [d.mode]; rfl))
def finish {A : VerifyStages.Boundary}
    (caller : VerifyStages.Stage im A (fun s => ∃ pk, Ready im pk supplied s) 3) :
    VerifyStages.Stage im A (fun _ => False) 3 where
 blocks := caller.blocks
 ordinary := caller.ordinary + 10
 fits := caller.fits
 run s hs := by
  refine (caller.run s hs).bind (b' := 0) (o' := 10) ?_
  rintro u ⟨_, ready⟩
  obtain ⟨_, d⟩ := KeyExit.run ready.here ready.key ready.buf
  exact d.segment
#print axioms Done.segment
#print axioms finish
end Alias29.U2752.KeyExit
