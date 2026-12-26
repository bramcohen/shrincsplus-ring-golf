import PathUnpackRows
import VerifierImageData

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the instance of the machine path splice's `Layout`
(`PathUnpack.Layout`, an arbitrary placement `Fin 36 → Field`, PathUnpackTable 17-24) that the
2,752 verifier image's own path descriptors give, and the proof that its fields agree with
`pathRow k` (VerifierImageData 79-81: entry `i` is `[pathRadix m, 16648 + 104 i, 104, m]`).
* `pathLayout : Layout := strip 16648 (replicate 36 104) ..` (`strip`, PathUnpackRows 47-54):
  bit position `16648 + 104 i`, width `104`, inside the 22,016 bits of the input,
  widths in `65 .. 127` (`pathLayout_p`, `pathLayout_n`, `pathLayout_inside`).
* `pathRow_layout`: for every profile `k` and every `i < 36`, `(pathLayout i).p` is the start
  bit and `(pathLayout i).n` the width recorded by entry `i` of `pathRow k`.
* `sibling_low`: for any `Layout` the low `(l i).n` bits of the sibling that the splice saves
  are the input bits `z[(l i).p .. (l i).p + (l i).n)`; with `pathLayout` and `pathRow_layout`
  these are exactly the low path digit that `Wire2752Read.image_read_path` reads.
So `PathUnpackRows.run` and `PathUnpackRows.wire`, instantiated at `pathLayout`, are about the
real 2,752 path entries. Not proved here: that the image's code is `program pathLayout`
(the code listing is not tied to `PathUnpack.program`).
The hypotheses are jointly satisfiable: the statements have none beyond `k` and `i`. -/

namespace Alias29.U2752.PathUnpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
open Alias29.U2752.Verifier (pathRow)
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 800000

def pathWs : List Nat := List.replicate 36 104

theorem pathWs_len : pathWs.length = 36 := by decide +kernel

theorem pathWs_sum : pathWs.sum = 36 * 104 := by decide +kernel

theorem pathWs_inside : 16648 + pathWs.sum ≤ 22016 := by
  have := pathWs_sum
  omega

theorem pathWs_get : ∀ i : Fin 36, pathWs.getD i.val 0 = 104 := by decide +kernel

theorem pathWs_widths : ∀ i : Fin 36, 64 < pathWs.getD i.val 0 ∧ pathWs.getD i.val 0 < 128 := by
  intro i
  rw [pathWs_get]
  omega

theorem pathWs_offset : ∀ i : Fin 36, PathSlots.offset pathWs i.val = 104 * i.val := by
  decide +kernel

/-- The `Layout` of the 36 path fields of the 2,752 wire: field `i` at bit `16648 + 104 i`. -/
def pathLayout : Layout := strip 16648 pathWs pathWs_len pathWs_inside pathWs_widths

theorem pathLayout_p (i : Fin 36) : (pathLayout i).p = 16648 + 104 * i.val := by
  show 16648 + PathSlots.offset pathWs i.val = _
  rw [pathWs_offset]

theorem pathLayout_n (i : Fin 36) : (pathLayout i).n = 104 := by
  show pathWs.getD i.val 0 = 104
  exact pathWs_get i

theorem pathLayout_inside (i : Fin 36) : (pathLayout i).p + (pathLayout i).n ≤ 22016 :=
  (pathLayout i).inside

set_option exponentiation.threshold 25000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem pathRow_start : ∀ k : Fin 4, ∀ i : Fin 36,
    (pathRow k.val).getD (4*i.val+1) 0 = 16648 + 104 * i.val ∧
    (pathRow k.val).getD (4*i.val+2) 0 = 104 := by
  decide +kernel

theorem pathRow_layout (k : Fin 4) (i : Fin 36) :
    (pathLayout i).p = (pathRow k.val).getD (4*i.val+1) 0 ∧
    (pathLayout i).n = (pathRow k.val).getD (4*i.val+2) 0 := by
  rw [pathLayout_p, pathLayout_n, (pathRow_start k i).1, (pathRow_start k i).2]
  exact ⟨rfl, rfl⟩

theorem sibling_low (l : Layout) (z : Bytes 2752) (s : MachineState) (a : Nat) (i : Fin 36) :
    (sibling l z s a i).extractLsb' 0 (l i).n = z.extractLsb' (l i).p (l i).n := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [sibling, BitVec.getLsbD_extractLsb', Nat.zero_add,
    bit _ _ _ _ (by have := (l i).narrow; omega), BitVec.getLsbD_extractLsb']
  rw [if_pos hj]

theorem pathLayout_sibling_low (z : Bytes 2752) (s : MachineState) (a : Nat) (k : Fin 4)
    (i : Fin 36) :
    (sibling pathLayout z s a i).extractLsb' 0 ((pathRow k.val).getD (4*i.val+2) 0) =
      z.extractLsb' ((pathRow k.val).getD (4*i.val+1) 0)
        ((pathRow k.val).getD (4*i.val+2) 0) := by
  rw [← (pathRow_layout k i).1, ← (pathRow_layout k i).2]
  exact sibling_low pathLayout z s a i

#print axioms pathWs_offset
#print axioms pathLayout_p
#print axioms pathLayout_n
#print axioms pathRow_start
#print axioms pathRow_layout
#print axioms sibling_low
#print axioms pathLayout_sibling_low
end Alias29.U2752.PathUnpack
