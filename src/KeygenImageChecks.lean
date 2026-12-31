import KeygenImage2752
import KeygenEntry2752
import KeygenRootPackets
import RootPackKeygen
namespace Alias29.U2752.Keygen.Image2752
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Pk
set_option maxRecDepth 6000
theorem lengths : image.code.length = 714 ∧ image.byteSize = 2856 ∧
 dataBase image = 16777216 := by decide +kernel
theorem valid : image.Valid size layout := by
 have h : image.byteSize < MAX_PROGRAM_BYTES := by rw [lengths.2.1]; decide
 exact ⟨h, layout_valid image h⟩
theorem entry : Entry image 300 := by
 refine ⟨[.layer, .index, .heap, .left, .right, .metaPtr, .profile],
  List.Perm.refl _, entryWords, ?_, rfl⟩
 exact CodeAt.of_append (pre := []) (post := rootWords ++ treeWords) rfl 4096 rfl (by decide)
theorem tree_at : CodeAt image 4424 treeWords :=
 CodeAt.of_append (pre := entryWords ++ rootWords) (post := [])
  (by rw [List.append_nil]; rfl) 4424 rfl (by decide +kernel)
theorem start (sg vf : Image) (sk : SecretKey) :
  ∃ t, Steps image (initialState (submission image sg vf) .keygen sk) 8 8 t ∧
    Invocation image 300 sk (initialState (submission image sg vf) .keygen sk) t ∧
    t.pc = 4424 := by
 obtain ⟨t, st, inv⟩ := entry.run (sg := sg) (vf := vf) valid.1 sk
 exact ⟨t, st, inv, inv.pc⟩
#print axioms lengths
#print axioms valid
#print axioms entry
#print axioms tree_at
#print axioms start
end Alias29.U2752.Keygen.Image2752
