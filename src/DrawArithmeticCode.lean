import Alias29StartBase
import DrawResidualExample
import VerificationDrawExample
namespace Alias29.U2752.DrawArithmetic
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open DrawResidual.Example (r)
open DrawSteps.Example (e c)
set_option autoImplicit false
set_option maxRecDepth 6000
def code : List (BitVec 32) := [
 0x00063283, 0x00863303, 0x01063383,
 0x03039e13, 0x01035e93, 0x01ceeeb3,
 0x03eebeb3, 0x01fede93,
 0x02ee87b3, 0x02eeb833, 0x02de88b3, 0x01180833,
 0x00f2b8b3, 0x40f282b3, 0x41030333, 0x41130333,
 0x000e8793,
 0x00d36863, 0x0066e463, 0x00e2e463, 0x001e8e93,
 0x01d78a63,
 0x00e2b8b3, 0x40e282b3, 0x40d30333, 0x41130333]
variable {im : Image} {s : MachineState} {pc : Word}
private theorem instruction {op : Instruction} (hc : CodeAt im pc code) (i : Fin 26)
  (decode : decodeInstruction (code[i.val]'i.isLt) = some op)
  (here : s.pc = pc + BitVec.ofNat 64 (4*i.val)) : fetch im s = some op :=
 (CodeAt.fetch_at hc i.val _ (List.getElem?_eq_getElem i.isLt) s here).trans decode
theorem estimateCode (hc : CodeAt im s.pc code) :
  e.src.Code im s ∧ e.Code im (e.src.finish s) := by
 refine ⟨⟨instruction hc 0 rfl ?_, instruction hc 1 rfl ?_, instruction hc 2 rfl ?_⟩,
  ⟨instruction hc 3 rfl ?_, instruction hc 4 rfl ?_, instruction hc 5 rfl ?_,
    instruction hc 6 rfl ?_, instruction hc 7 rfl ?_⟩⟩
 · exact (BitVec.add_zero _).symm
 · rfl
 · change s.pc + 4 + 4 = _; rw [BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 + 4 = _; simp only [BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 + 4 + 4 = _; simp only [BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 + 4 + 4 + 4 = _; simp only [BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 + 4 + 4 + 4 + 4 = _; simp only [BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _; simp only [BitVec.add_assoc]; rfl
theorem prepareCode (hc : CodeAt im pc code) (here : s.pc = pc + 32#64) : r.Code im s := by
 refine ⟨⟨instruction hc 8 rfl here, instruction hc 9 rfl ?_, instruction hc 10 rfl ?_,
  instruction hc 11 rfl ?_⟩, ⟨instruction hc 12 rfl ?_, instruction hc 13 rfl ?_,
  instruction hc 14 rfl ?_, instruction hc 15 rfl ?_⟩, instruction hc 16 rfl ?_⟩
 · change s.pc + 4 = _; rw [here, BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 = _; simp only [here, BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 + 4 = _; simp only [here, BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 + 4 + 4 = _; simp only [here, BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 + 4 + 4 + 4 = _; simp only [here, BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 + 4 + 4 + 4 + 4 = _; simp only [here, BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _; simp only [here, BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _; simp only [here, BitVec.add_assoc]; rfl
theorem correctCode (hc : CodeAt im pc code) (here : s.pc = pc + 68#64) : c.Code im s := by
 refine ⟨instruction hc 17 rfl here, instruction hc 18 rfl ?_,
  instruction hc 19 rfl ?_, instruction hc 20 rfl ?_⟩
 · change s.pc + 4 = _; rw [here, BitVec.add_assoc]; rfl
 · change s.pc + 8 = _; rw [here, BitVec.add_assoc]; rfl
 · change s.pc + 12 = _; rw [here, BitVec.add_assoc]; rfl
theorem reduceCode (hc : CodeAt im pc code) (here : s.pc = pc + 84#64) :
  r.ReduceCode im s := by
 refine ⟨instruction hc 21 rfl here, ⟨instruction hc 22 rfl ?_, instruction hc 23 rfl ?_,
  instruction hc 24 rfl ?_, instruction hc 25 rfl ?_⟩⟩
 · change s.pc + 4 = _; rw [here, BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 = _; simp only [here, BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 + 4 = _; simp only [here, BitVec.add_assoc]; rfl
 · change s.pc + 4 + 4 + 4 + 4 = _; simp only [here, BitVec.add_assoc]; rfl
#print axioms estimateCode
#print axioms prepareCode
#print axioms correctCode
#print axioms reduceCode
end Alias29.U2752.DrawArithmetic
