import SignLogRetryTrace2752
import StepsVerificationPaths

namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {h : Hash} {l : Layer} {k o : ℕ} {tr : List Query}

theorem Leaf.Trace.instructions (run : Leaf.Trace h s t tr k o) : k ≤ o + tr.length := by
  induction run with
  | steps st => exact st.le_cycles
  | hash => exact le_rfl
  | trans _ _ x y => rw [List.length_append]; omega

theorem Leaf.Trace.exitLink (run : Leaf.Trace h s t tr k o) : Scan.ExitLink image h s t k :=
  ⟨k,le_rfl,fun fuel => by rw [run.runs]; rfl⟩

def leafSteps (l : Layer) := LowerLeaf.All.cycleBound l - 129 * LowerLeaf.All.blocks l

theorem Scan.leaf_trace (h : Hash) (pc : s.pc = LowerLeaf.base l)
    (sp : s.getReg .x2 = 0x18d0) :
    ∃ t, Scan.LowerTrace h s t (leafSteps l) ∧ Leaf.Built l h s t := by
  obtain ⟨t,tr,k,o,run,len,cap,out⟩ := Leaf.build h pc sp
  have bound := run.instructions
  refine ⟨t,⟨run.exitLink.weaken ?_,Scan.LowerFrame.leaf out⟩,out⟩
  unfold leafSteps
  omega

end Alias29.U2752.SignerLog
