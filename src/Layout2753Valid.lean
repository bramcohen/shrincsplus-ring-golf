import DataBaseMono

/-! UNTESTED. The concrete layout secret key at 0, public key at 32, message at 48, signature at 80
is valid for signature size 2753 and any image under the program size limit. Only
`byteSize < MAX_PROGRAM_BYTES` is used, through the `dataBase` bound; nothing about the chosen
image is assumed. -/

namespace ShrincsGolf.Riscv

theorem layoutValid_2753 (layout : Layout) (sizes : Sizes) (image : Image)
    (hm : layout.message = 48) (hk : layout.secretKey = 0) (hp : layout.publicKey = 32)
    (hg : layout.signature = 80) (hs : sizes.signature = 2753)
    (hb : image.byteSize < MAX_PROGRAM_BYTES) : LayoutValid layout sizes image := by
  have hd : 2833 ≤ dataBase image := by
    unfold dataBase MEMORY_BYTES
    unfold Image.byteSize MAX_PROGRAM_BYTES at hb
    omega
  have hl : layoutBuffers layout sizes = [(48, 32), (0, 32), (32, 16), (80, 2753)] := by
    unfold layoutBuffers
    rw [hm, hk, hp, hg, hs]
  constructor
  · intro buffer hbuf
    rw [hl] at hbuf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbuf
    rcases hbuf with rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> simp only <;> omega
  · rw [hl]
    decide

#print axioms layoutValid_2753
end ShrincsGolf.Riscv
