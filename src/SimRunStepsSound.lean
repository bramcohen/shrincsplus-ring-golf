import Alias29Sim
import StepsVerificationPaths

/-! UNTESTED. `SimRun.of_steps` strengthened with `steps ≤ cycles`, from `Steps.le_cycles`. The
actual final state and the exact charge `⟨k, cyc, 0, 0⟩` are retained. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

theorem SimRun.of_steps_sound {image : Image} {s t : MachineState} {k cyc : Nat}
    (h : ShrincsGolfCandidate.M167_2832.Machine.Rv.Steps image s k cyc t) :
    SimRun image s (pure ()) k
      (fun t' _ c => t' = t ∧ c = ⟨k, cyc, 0, 0⟩ ∧ c.steps ≤ c.cycles) :=
  (SimRun.of_steps h).conseq le_rfl fun _ _ _ hp _ =>
    ⟨hp.1, hp.2, by rw [hp.2]; exact ShrincsGolfCandidate.M167_2832.Machine.Rv.Steps.le_cycles h⟩

#print axioms SimRun.of_steps_sound
end ShrincsGolfCandidate.S2795.Machine.Base
