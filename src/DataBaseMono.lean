import ShrincsGolf.Riscv

/-! UNTESTED. `dataBase` depends only on the length of the embedded data, never grows when the data
grows, and is always 16-byte aligned and within memory. -/

namespace ShrincsGolf.Riscv

theorem dataBase_anti {image₁ image₂ : Image}
    (h : image₁.data.length ≤ image₂.data.length) : dataBase image₂ ≤ dataBase image₁ := by
  unfold dataBase MEMORY_BYTES
  omega

theorem dataBase_eq_of_length_eq {image₁ image₂ : Image}
    (h : image₁.data.length = image₂.data.length) : dataBase image₁ = dataBase image₂ := by
  unfold dataBase
  rw [h]

theorem dataBase_aligned (image : Image) : dataBase image % 16 = 0 := by
  unfold dataBase
  omega

theorem dataBase_le_memory (image : Image) : dataBase image ≤ MEMORY_BYTES := by
  unfold dataBase MEMORY_BYTES
  omega

theorem dataBase_take_le (image : Image) (n : Nat) :
    dataBase image ≤ dataBase { image with data := image.data.take n } := by
  apply dataBase_anti
  simp

#print axioms dataBase_anti
end ShrincsGolf.Riscv
