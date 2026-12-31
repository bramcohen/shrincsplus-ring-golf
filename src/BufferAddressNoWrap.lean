import BufferRoundEnd
import DataBaseMono
namespace ShrincsGolf.Riscv
theorem layout_buffer_rounded_end_le {layout : Layout} {sizes : Sizes} {image : Image}
  (h : LayoutValid layout sizes image) {buffer : Nat × Nat}
  (hb : buffer ∈ layoutBuffers layout sizes) :
  buffer.1 + 8 * ((buffer.2 + 7) / 8) ≤ dataBase image := by
 obtain ⟨ha, hs⟩ := h.1 buffer hb
 have hd : dataBase image % 8 = 0 := by
  have := dataBase_aligned image
  omega
 exact ShrincsGolf.round8_end_le ha hd hs
end ShrincsGolf.Riscv
