import Verification2752

/-! Section 3.0.5 and 3.1. Keep the buffer offsets of Layout2753Valid.
At 2,752 bytes the signature ends at 2,832, exactly on a 16-byte boundary.
The three images are parameters so the layout proof does not inspect their
instructions or embedded data. -/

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

/-- The sole constraint the fixed buffers impose on an arbitrary image. -/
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

/-- Once the size and offsets are fixed, the exact admission test consists
of three independent, strict byte limits. -/
theorem admission_iff (keygen sign verify : Image) :
    (submission keygen sign verify).Admission ↔
      keygen.byteSize < MAX_PROGRAM_BYTES ∧ sign.byteSize < MAX_PROGRAM_BYTES ∧
      verify.byteSize < MAX_PROGRAM_BYTES := by
  constructor
  · intro h
    exact ⟨(h.2 .keygen).1, (h.2 .sign).1, (h.2 .verify).1⟩
  · rintro ⟨kg, sg, vf⟩
    refine ⟨legal, ?_⟩
    intro p
    cases p
    · exact ⟨kg, layout_valid keygen kg⟩
    · exact ⟨sg, layout_valid sign sg⟩
    · exact ⟨vf, layout_valid verify vf⟩

/-- A generator may certify list lengths separately. Only the final
arithmetic check needs to reduce the six numeric bounds. -/
theorem admission_of_lengths (keygen sign verify : Image) (words data : Program → ℕ)
    (code_le : ∀ p, ((submission keygen sign verify).image p).code.length ≤ words p)
    (data_le : ∀ p, ((submission keygen sign verify).image p).data.length ≤ data p)
    (fits : ∀ p, 4 * words p + data p < MAX_PROGRAM_BYTES) :
    (submission keygen sign verify).Admission := by
  have small (p : Program) : ((submission keygen sign verify).image p).byteSize <
      MAX_PROGRAM_BYTES :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left 4 (code_le p)) (data_le p)) (fits p)
  exact (admission_iff keygen sign verify).mpr ⟨small .keygen, small .sign, small .verify⟩

#print axioms layoutValid_iff
#print axioms layout_valid
#print axioms admission_iff
#print axioms admission_of_lengths
end Alias29.U2752
