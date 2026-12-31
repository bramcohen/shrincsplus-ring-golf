import Alias29FieldRun
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}
def tracked (s : MachineState) := (s.getReg .x1,s.getReg .x2,s.getReg .x3,s.getReg .x4,s.getReg .x8,s.getReg .x9,s.getReg .x10,s.getReg .x11,s.getReg .x12,s.getReg .x13,s.getReg .x18,s.getReg .x19,s.getReg .x20,s.getReg .x21,s.getReg .x22,s.getReg .x23,s.getReg .x24,s.getReg .x25,s.getReg .x26,s.getReg .x27,s.getReg .x30)
end Alias29.Images.Fields
