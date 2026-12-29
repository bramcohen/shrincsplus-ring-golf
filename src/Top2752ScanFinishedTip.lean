import Top2752ScanFinished
import Top2752ScanTipBatch

/-! Publish a tip to the set of finished frames. The extra two words
are supplied by the tip finish, whose coarse memory guarantee alone
does not describe COMPLETE or the half of the word adjacent to USED. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

variable {s t : MachineState} {j : Nat} {H H' : Heap} {T : Leaves} {b : Word}

/-- All five slots belong to the completed prefix. The filtered output
may contain fewer than five pointers, including none. -/
theorem TipDone.finishedFrame (done : TipDone s T b j H t H') (lo : 412 ≤ j) (hi : j < 824)
    (complete : TopBatch.read t (0x92000 + 64 * j + 44) = (lists j).toNat + 32 * 5)
    (out : half t (frameAt j 48) 0 = outAt j) : FinishedFrame t j (H' j) := by
  obtain ⟨es, state, len, -, -, -, -, node, used, data, -, -⟩ := done
  have count : (loneB es (List.range 5)).length ≤ 5 := by
    unfold loneB
    exact (List.length_filter_le _ _).trans (by simp)
  have kid : Kid t j es tipLR 5 (loneB es (List.range 5)) := by
    refine ⟨node, by rw [cap_tip lo]; decide, out, ?_, data, ?_, by rw [cap_tip lo]; exact count⟩
    · exact (frame_read t hi (show 48 < 64 by decide) (by decide) 1 (by decide)
        (x := 0x92000 + 64 * j + 52) (by omega)).symm.trans used
    intro k hk
    rw [len]
    exact List.mem_range.mp (List.mem_filter.mp hk).1
  have comp : compOf t j = (lists j).toNat + 32 * 5 :=
    (frame_read t hi (show 40 < 64 by decide) (by decide) 1 (by decide)
      (x := 0x92000 + 64 * j + 44) (by omega)).symm.trans complete
  rw [state, setH, if_pos rfl]
  refine ⟨?_, comp, ?_, fun _ => rfl⟩
  · rw [if_pos lo, if_pos lo]
    exact kid
  · change 5 ≤ min (capacity j) es.length
    rw [len, cap_tip lo]
    decide

/-- Processing j changes neither the headers nor the record and
pointer arrays of any previously finished frame. -/
theorem TipDone.finished (done : TipDone s T b j H t H') (lo : 412 ≤ j) (hi : j < 824)
    (complete : TopBatch.read t (0x92000 + 64 * j + 44) = (lists j).toNat + 32 * 5)
    (out : half t (frameAt j 48) 0 = outAt j) (prev : FinishedFrames s H j) :
    FinishedFrames t H' (j - 1) := by
  have here := done.finishedFrame lo hi complete out
  obtain ⟨_, state, -, -, -, -, -, -, -, -, -, same⟩ := done
  have low := lists_lo' hi
  have before := (out_facts j hi).2.2.1
  rw [cap_tip lo] at before
  refine prev.advance here ?_ ?_ ?_
  · intro i lt _
    rw [state, setH, if_neg (by omega)]
  · intro i lt bound off room
    have pos := frame_nat bound (show off < 64 by omega)
    exact same _ (frame_not_writes bound hi (by omega) (.inl (by omega)))
      (.inr (by omega)) (.inl (by omega))
  intro p after
  rw [cap_tip lo] at after
  exact same p (far_not_writes hi (by omega)) (.inr (by omega)) (.inr (by omega))

#print axioms TipDone.finishedFrame
#print axioms TipDone.finished
end Alias29.U2752.Top.Mem
