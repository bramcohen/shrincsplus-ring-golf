import Verification2752
namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv
def layout : Layout where
 message := 48
 secretKey := 0
 publicKey := 32
 signature := 80
def submission (keygen sign verify : Image) : Submission where
 sizes := size
 layout := layout
 image
  | .keygen => keygen
  | .sign => sign
  | .verify => verify
theorem layoutValid_iff (image : Image) :
  LayoutValid layout size image ↔ layout.signature + size.signature + image.data.length ≤
   MEMORY_BYTES := by
 have hl : layoutBuffers layout size = [(48, 32), (0, 32), (32, 16), (80, 2752)] := rfl
 have room : 2832 ≤ dataBase image ↔ layout.signature + size.signature + image.data.length ≤
   MEMORY_BYTES := by
  change 2832 ≤ 16 * ((MEMORY_BYTES - image.data.length) / 16) ↔
   2832 + image.data.length ≤ MEMORY_BYTES
  omega
 rw [← room, LayoutValid, hl]
 constructor
 · intro h
   exact (h.1 (80, 2752) (by simp)).2
 · intro h
   refine ⟨?_, by decide⟩
   intro b hb
   simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
   rcases hb with rfl | rfl | rfl | rfl <;> exact ⟨by decide, le_trans (by decide) h⟩
theorem layout_valid (image : Image) (h : image.byteSize < MAX_PROGRAM_BYTES) :
  LayoutValid layout size image := by
 rw [layoutValid_iff]
 unfold Image.byteSize MAX_PROGRAM_BYTES at h
 change 2832 + image.data.length ≤ 2^24
 omega
#print axioms layoutValid_iff
#print axioms layout_valid
end Alias29.U2752
