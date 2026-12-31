import Alias29TreeDiv
import Alias29PkCalls
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (memEval_eq_of_ne writeHash_getMem_words writeHash_getMem_ne)
@[simp] theorem writeHash_pc (s : MachineState) (ans : BitVec 256) :
  (writeHash s ans).pc = s.pc + 4#64 := rfl
@[simp] theorem writeHash_getReg (s : MachineState) (ans : BitVec 256) (r : Reg) :
  (writeHash s ans).getReg r = s.getReg r := by cases r <;> rfl
private def cfP1 : List (BitVec 32) := (coefsC.drop 39).take 1
private def cfP2 : List (BitVec 32) := (coefsC.drop 41).take 5
shrincs_block cfSymP1 := symRun {} cfP1 0x1000#64 30
shrincs_block cfSymP2 := symRun {} cfP2 0x1000#64 30
end Alias29.Images.FieldTree
