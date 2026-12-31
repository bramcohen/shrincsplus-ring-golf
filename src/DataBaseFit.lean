import DataBaseMono
namespace ShrincsGolf.Riscv
theorem dataBase_add_length_le (image : Image) (h : image.byteSize < MAX_PROGRAM_BYTES) :
  dataBase image + image.data.length ≤ MEMORY_BYTES := by
 unfold dataBase MEMORY_BYTES
 unfold Image.byteSize MAX_PROGRAM_BYTES at h
 omega
#print axioms dataBase_add_length_le
end ShrincsGolf.Riscv
