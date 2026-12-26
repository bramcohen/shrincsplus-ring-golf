import KeygenImage2752
import KeygenEntry2752
import KeygenRootPackets
import RootPackKeygen

/-! Admission, decoding, loader entry and the three-call return path of
the concrete 2,752-profile keygen. The tree has an executable body.
The simulation from its entry to its return remains open. -/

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

set_option maxHeartbeats 4000000 in
/-- Every word in the generated image decodes in the contest model. -/
theorem decodes : image.code.all (fun w => (decodeInstruction w).isSome) = true := by
  decide +kernel

theorem entry : Entry image 300 := by
  refine ⟨[.layer, .index, .heap, .left, .right, .metaPtr, .profile],
    List.Perm.refl _, entryWords, ?_, rfl⟩
  exact CodeAt.of_append (pre := []) (post := rootWords ++ treeWords) rfl 4096 rfl (by decide)

theorem tree_at : CodeAt image 4424 treeWords :=
  CodeAt.of_append (pre := entryWords ++ rootWords) (post := [])
    (by rw [List.append_nil]; rfl) 4424 rfl (by decide +kernel)

/-- Entry from the actual loader stops at the first word of the tree. -/
theorem start (sg vf : Image) (sk : SecretKey) :
    ∃ t, Steps image (initialState (submission image sg vf) .keygen sk) 8 8 t ∧
      Invocation image 300 sk (initialState (submission image sg vf) .keygen sk) t ∧
      t.pc = 4424 := by
  obtain ⟨t, st, inv⟩ := entry.run (sg := sg) (vf := vf) valid.1 sk
  exact ⟨t, st, inv, inv.pc⟩

theorem root_words : rootWords = RootPackets.code ++ RootPack.code ++ RootPack.haltCode := rfl

/-- A return from the tree presents a pair in x12, x13, x15, x16.
This includes the zero pair on a miss. From there the program issues
three one-block queries, packs the key, writes both words at 32 and
40, and reaches the final HALT within 94 ordinary cycles. -/
theorem finish (sg vf : Image) (s : MachineState) (p : RootPackets.Pair)
    (here : s.pc = 4128) (nodes : RootPackets.Nodes s p) :
    FinalPath (submission image sg vf) s (root p) 3 94 := by
  have all : CodeAt image 4128 rootWords :=
    CodeAt.of_append (pre := entryWords) (post := treeWords) rfl 4128 rfl (by decide)
  have first : CodeAt image 4128 RootPackets.code :=
    CodeAt.sub all 0 35 (by decide)
  have second : CodeAt image (4128 + 140) RootPack.code :=
    CodeAt.sub all 35 34 (by decide)
  have last : CodeAt image (4128 + 140 + 136) RootPack.haltCode :=
    CodeAt.sub all 69 5 (by decide)
  refine RootPackets.finalPath first here nodes (by decide) ?_
  intro t z pc data _
  exact RootPack.finalPath second last rfl (by decide) t p z pc data.dst data.sum data.five data.answer

#print axioms lengths
#print axioms valid
#print axioms decodes
#print axioms entry
#print axioms tree_at
#print axioms start
#print axioms root_words
#print axioms finish
end Alias29.U2752.Keygen.Image2752
