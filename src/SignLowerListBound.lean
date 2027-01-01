import SignLowerFreshTip

/-! The completed list arenas stop before the first lower mark
buffer. All pairs of tip frames have adjacent 64-byte addresses. -/
namespace Alias29.U2752.LowerFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1600000

variable {l : Layer} {j k : Nat}

theorem arena_end (l : Layer) :
    (lists l (count l)).toNat = choose l 0x74d0f0 0x7b8880 0x7b0840 := by
  cases l <;> decide +kernel

private theorem list_mono (lo : j ≤ k) (hi : k ≤ count l) :
    (lists l j).toNat ≤ (lists l k).toNat := by
  induction k, lo using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ k _ ih =>
    rw [list_step hi]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- Every frame with a list has room for a first record, below
both the next frame's list and the mark buffers. -/
theorem first_record (lo : 2 ≤ j) (hi : j < count l) :
    (lists l j).toNat + 32 ≤ (lists l (j+1)).toNat ∧
      (lists l (j+1)).toNat ≤ 0x800000 := by
  constructor
  · have := cap_pos lo hi
    rw [list_step hi]
    omega
  · refine (list_mono (j := j+1) hi le_rfl).trans ?_
    rw [arena_end]
    cases l <;> decide

theorem adjacent (hi : 2*j+1 < count l) :
    addr (2*j) ^^^ 64 = addr (2*j+1) ∧ addr (2*j+1) ^^^ 64 = addr (2*j) := by
  have all : ∀ i : Fin 992, let n := i.val
      addr (2*n) ^^^ 64 = addr (2*n+1) ∧ addr (2*n+1) ^^^ 64 = addr (2*n) := by
    decide +kernel
  have := count_le l
  exact all ⟨j,by omega⟩

#print axioms arena_end
#print axioms first_record
#print axioms adjacent
end Alias29.U2752.LowerFrames
