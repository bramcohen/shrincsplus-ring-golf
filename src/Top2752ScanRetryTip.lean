import Top2752ScanRetry
import Top2752ScanTipBatch

/-! The first recovery step needs only the tip node from the chosen
heap. Any tip also keeps the saved return, x28 and the output fields
of all earlier frames. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr capacity)
set_option autoImplicit false

variable {s t : MachineState} {i j : Nat} {T : Leaves} {x : Half}
  {H H' : Heap} {b ra : Word}

/-- The current frame may update USED. The unprocessed prefix keeps
OUT, USED and STOP, and the control word is outside the tip's writes. -/
theorem TipDone.preserved (done : TipDone s T b j H t H') (lo : 412 ≤ j) (hi : j < 824)
    (saved : TopCall.Saved s ra) (pending : PendingOutputs s j) :
    TopCall.Saved t ra ∧ t.getReg .x28 = s.getReg .x28 ∧ PendingOutputs t (j - 1) := by
  obtain ⟨_, -, -, -, -, -, -, -, -, -, regs, mem⟩ := done
  have low := lists_lo' hi
  have bound : 0xc0000 ≤ outAt j := by
    have := (out_facts j hi).2.2.1
    omega
  have ctrl : (0xb2000 : Word).toNat = 0xb2000 := rfl
  have link : t.getMem 0xb2000 = s.getMem 0xb2000 := by
    refine mem _ ?_ (.inr (by omega)) (.inl (by omega))
    rintro (⟨-, h⟩ | e | ⟨h, -⟩)
    · omega
    · have := congrArg BitVec.toNat e
      rw [addr_nat' hi] at this
      omega
    · omega
  refine ⟨⟨(regs .x3 (by decide)).trans saved.ctrl, link.trans saved.link⟩,
    regs .x28 (by decide), ?_⟩
  intro i first earlier
  have keep (off : Nat) (ho : off = 48 ∨ off = 56) :
      t.getMem (frameAt i off) = s.getMem (frameAt i off) := by
    have pos := frame_nat (i := i) (off := off) (by omega) (by omega)
    refine mem _ ?_ (.inl (by omega)) (.inl (by omega))
    rintro (⟨-, h⟩ | e | ⟨h, -⟩)
    · omega
    · have := congrArg BitVec.toNat e
      rw [pos, addr_nat' hi] at this
      omega
    · omega
  exact (pending i first (by omega)).copy (keep 48 (.inl rfl)) (keep 56 (.inr rfl))

/-- Specialize the first tip of `batchDown T 822` to the retry state.
The caller supplies the node for frame 823 in its chosen heap. -/
theorem RetryAt.tip (h : RetryAt T x s) (H : Heap) (node : Node s 823 (H 823).es tipLR 5) :
    SimRun Keygen.Image2752.image s (batchNode T 823 H) 645 (fun t H' cost =>
      TipDone s T 0x1148 823 H t H' ∧ Fair cost ∧ TopCall.Saved t 0x1020 ∧
      t.getReg .x28 = addr 823 ∧ PendingOutputs t 822) := by
  refine (tip_batch HT3.Matched.keygen T (j := 823) (by decide) (by decide) H
    h.pc h.frame h.mode h.env node).conseq le_rfl ?_
  rintro t H' cost ⟨done, fair⟩ -
  obtain ⟨saved, last, pending⟩ := done.preserved (by decide) (by decide) h.saved h.pending
  exact ⟨done, fair, saved, last.trans h.last, pending⟩

#print axioms TipDone.preserved
#print axioms RetryAt.tip
end Alias29.U2752.Top.Mem
