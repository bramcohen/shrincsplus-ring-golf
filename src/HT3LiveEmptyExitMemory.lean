import HT3LiveEmptyScanMemory
import TopTwins

/-! Statement and proofs; built by the lead before landing.

After the exit of a twin scan over zero records, memory is as it was at every address but the frame. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Exit.zero_exit_mem {s t : MachineState} {base : Word} (out : Exit s t 0 base) (q : Word)
    (ne : q ≠ s.getReg .x4) : t.getMem q = s.getMem q := by
  obtain ⟨u,scan,_,rest⟩ := out.scan
  exact (rest q ne).trans (scan.zero_mem q)

#print axioms Exit.zero_exit_mem
end Alias29.U2752.TopTwins
