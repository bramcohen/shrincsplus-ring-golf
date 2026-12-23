import BufferRoundEnd
import DataBaseMono

/-! UNTESTED. In a valid layout every buffer, with its length rounded up to whole 8-byte words,
ends at or below `dataBase`, so every word address inside it is below `2^64` and cannot wrap. -/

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

theorem layout_buffer_word_address_lt {layout : Layout} {sizes : Sizes} {image : Image}
    (h : LayoutValid layout sizes image) {buffer : Nat × Nat}
    (hb : buffer ∈ layoutBuffers layout sizes) {k : Nat} (hk : 8 * k < buffer.2) :
    buffer.1 + 8 * k < 2 ^ 64 := by
  have h1 := layout_buffer_rounded_end_le h hb
  have h2 := dataBase_le_memory image
  unfold MEMORY_BYTES at h2
  have h3 : 2 ^ 24 < 2 ^ 64 := by decide
  omega

#print axioms layout_buffer_word_address_lt
end ShrincsGolf.Riscv
