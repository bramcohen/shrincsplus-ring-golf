import ShrincsGolf.Riscv
namespace ShrincsGolf.Riscv
theorem instructionCycles_pos (instruction : Instruction) : 0 < instructionCycles instruction := by
 unfold instructionCycles
 split <;> omega
#print axioms instructionCycles_pos
end ShrincsGolf.Riscv
