import ShrincsGolf.Riscv
namespace ShrincsGolf.Riscv
theorem dataBase_aligned (image : Image) : dataBase image % 16 = 0 := by
 unfold dataBase
 omega
theorem dataBase_le_memory (image : Image) : dataBase image ≤ MEMORY_BYTES := by
 unfold dataBase MEMORY_BYTES
 omega
end ShrincsGolf.Riscv
