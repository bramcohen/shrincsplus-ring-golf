import Uniform2752JoinDescent
import Uniform2752JoinRootEnd

/-! Recover the caller's environment and remaining offer counter after
the entire descending walk. The root frame starts at combine. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (w small read)
open JoinSweep (Cursor Suffix Plan)
open RingRows (Run)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {s t : MachineState} {l : Layer} {n : Nat} {q : Hash}

theorem retained_transfer (run : Run q s t n) (kept : JoinSweep.Retained s t)
    (stack : t.getReg .x2 = s.getReg .x2) :
    Transfer s t ∧ t.getMem 0xb2008 = s.getMem 0xb2008 := by
  have keep (x : Word) (ok : x.toNat < 0x2000 ∨
      (0x2060 ≤ x.toNat ∧ x.toNat < 0x80000) ∨ (0xb2000 ≤ x.toNat ∧ x.toNat < 0xb2020) ∨
      0xff6000 ≤ x.toNat) : t.getMem x = s.getMem x := by
    apply mem_of_reads run
    rintro ⟨al,bound⟩
    have same (z : Nat) (az : z%4 = 0) (lo : x.toNat ≤ z) (hi : z ≤ x.toNat+4) :
        read t z = read s z := kept z ⟨az,by omega⟩ (by omega)
    exact ⟨same _ (by omega) le_rfl (by omega),same _ (by omega) (by omega) le_rfl⟩
  exact ⟨⟨stack,keep _ (by decide),keep _ (by decide),fun x safe =>
    keep x (by unfold Safe at safe;omega)⟩,keep _ (by decide)⟩

theorem returned_transfer (run : Run q s t n) (cur : Cursor l s 1 t) : Transfer s t :=
  (retained_transfer run cur.kept cur.stack).1

theorem returned_start (cur : Cursor l s 1 t) (ctrl : s.getReg .x3 = 0xb2000) :
    Started l t t := by
  refine ⟨⟨cur.control.trans ctrl,cur.frame,cur.root,fun _ _ => rfl⟩,?_⟩
  rw [cur.pc,JoinSweep.entry,if_pos rfl]
  exact (OwnerMatched.shift 79).symm

theorem returned_kids (cur : Cursor l s 1 t) (kids : read s (0x92040+16) = 0x92080) :
    TopCombine.read t (0x92040+16) = 0x92080 := by
  change TopCombine.read t (w (0x92040+16)) = _
  rw [TopBatch.word_read,cur.frames _ (by decide) (by decide) ⟨by decide,by decide⟩,kids]
  rfl

#print axioms retained_transfer
#print axioms returned_transfer
#print axioms returned_start
#print axioms returned_kids
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
