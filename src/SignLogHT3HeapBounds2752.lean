import Top2752ScanRoot
import Top2752ScanFinishedGap
import Top2752ScanUseTurn
import HT3WorkspaceFrame
import Top2752ScanBlocks

/-! See SignLogHT3HeapReturn2752 and SignLogHT3HeapCost2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open HT3.Frames (addr lists capacity)
open HT3.Launch (CallerAddr CallerFrame)
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {j : Nat} {p : Word} {s t E : MachineState}

private theorem allocation (lo : 2 ≤ j) (hi : j ≤ 824) :
    (lists j).toNat ≤ 0xc0000 + 72 * ∑ i ∈ Finset.Ico 2 j, bnd i := by
  induction j,lo using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self,Finset.sum_empty]
    decide
  | succ i low ih =>
    have le : capacity i ≤ bnd i := by
      rw [bnd]
      split
      next h => rw [cap_tip h]
      next =>
        rw [capacity,if_neg (by omega)]
        unfold capAt
        omega
    have up : i < 824 := by omega
    have prev := ih (by omega)
    rw [next_list_eq up,out_eq i up,Finset.sum_Ico_succ_top low]
    omega

theorem allocation_end (lo : 2 ≤ j) (hi : j < 824) :
    outAt j + 8 * capacity j ≤ 9216192 := by
  have total := bnd_total
  rw [sum_cut 2 (j+1) 824 (by omega) hi] at total
  have last := allocation (j := j+1) (by omega) hi
  rw [next_list_eq hi] at last
  omega

def Protected (p : Word) := CallerAddr p ∨ p = 0xb2000

private theorem protected_ranges (g : Protected p) :
    (p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat) ∧
    (p.toNat < 0x80000 ∨ p.toNat = 0xb2000 ∨ 0xff6000 ≤ p.toNat) := by
  rcases g with (low|mid|high)|rfl
  · omega
  · omega
  · omega
  · decide

theorem protected_writes (g : Protected p) (lo : 2 ≤ j) (hi : j < 824) {k : Nat}
    (cap : k ≤ 2 * capacity j) : ¬ Writes j k p := by
  have r := protected_ranges g
  have low := lists_lo' hi
  have endp := allocation_end lo hi
  rw [out_eq j hi] at endp
  rintro (⟨_,_⟩|rfl|⟨_,_⟩)
  · omega
  · have := addr_nat' hi; omega
  · omega

theorem protected_away (g : Protected p) (lo : 2 ≤ j) (hi : j < 824) : Away j p := by
  have r := protected_ranges g
  have low := lists_lo' hi
  have endp := allocation_end lo hi
  have off := out_eq j hi
  exact ⟨protected_writes g lo hi le_rfl,by omega,by omega⟩

theorem protected_touch {S : Shape} (g : Protected p) (wf : Wf S) : ¬ Touch S p := by
  have r := protected_ranges g
  rintro (⟨_,_⟩|⟨i,mem,area⟩)
  · omega
  obtain ⟨lo,hi⟩ := wf_nodes S wf i mem
  rcases area with eq|rfl|range
  · exact protected_writes g lo hi (Nat.zero_le _) (.inr (.inl eq))
  · have := frame_nat (i := i) hi (show 24 < 64 by decide)
    omega
  · exact protected_writes g lo hi (k := capacity i) (by omega) (.inr (.inr range))

structure Kept (E s : MachineState) : Prop where
  saved : TopCall.Saved s 0x1010
  stack : s.getReg .x2 = 0x18d0
  caller : CallerFrame E s

theorem Kept.move (v : Kept E s) (x2 : t.getReg .x2 = s.getReg .x2)
    (x3 : t.getReg .x3 = s.getReg .x3)
    (mem : ∀ p, Protected p → t.getMem p = s.getMem p) : Kept E t :=
  ⟨⟨x3.trans v.saved.ctrl,(mem _ (.inr rfl)).trans v.saved.link⟩,
    x2.trans v.stack,fun p hp => (mem p (.inl hp)).trans (v.caller p hp)⟩

theorem Kept.fill (v : Kept E s) (regs : RegsPreserved visitRegs s t)
    (mem : ∀ p, ¬ Touch rootShapes.1 p → ¬ Touch rootShapes.2 p → p ≠ frameAt 1 24 →
      t.getMem p = s.getMem p) : Kept E t := by
  refine v.move (regs _ (by decide)) (regs _ (by decide)) fun p g =>
    mem p (protected_touch g root_kids.wl) (protected_touch g root_kids.wr) ?_
  rintro rfl
  have := protected_ranges g
  have pos := frame_nat (i := 1) (by decide) (show 24 < 64 by decide)
  omega

#print axioms allocation_end
#print axioms protected_writes
#print axioms protected_away
#print axioms protected_touch
#print axioms Kept.move
#print axioms Kept.fill
end Alias29.U2752.Top.Mem.SignerHeap
