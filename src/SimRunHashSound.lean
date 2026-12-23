import ExecCostSound

/-! UNTESTED. `SimRun.of_hash` with the cost invariant retained: the same final state and exact
charge, plus `c.Sound`, from `ExecCost.sound_hash`. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

theorem SimRun.of_hash_sound {image : Image} {s : MachineState} {q : Query}
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (hq : hashInput s = q) :
    SimRun image s (hQuery q) 1
      (fun t a c => t = writeHash s a ∧
        c = ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩ ∧ c.Sound) :=
  (SimRun.of_hash hf ht0 hv hq).conseq le_rfl fun _ _ _ hp _ =>
    ⟨hp.1, hp.2, by rw [hp.2]; exact ExecCost.sound_hash q⟩

#print axioms SimRun.of_hash_sound
end ShrincsGolfCandidate.S2795.Machine.Base
