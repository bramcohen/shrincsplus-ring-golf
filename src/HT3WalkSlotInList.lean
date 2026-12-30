import SignLogHT3WalkRecords2752
import Top2752ScanRep

/-! Statement and proofs; built by the lead before landing.

Every numbered slot of a represented frame is a whole record of its current list. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem slot_inList {s : MachineState} {j i c : Nat} {es : List Alias29.U2752.Top.Ent}
    {lr : Nat → Alias29.U2752.Top.Ent → Nat × Nat}
    (node : Alias29.U2752.Top.Mem.Node s j es lr c) (h : i < es.length) :
    InList s j (Alias29.U2752.Top.Mem.slotAt j i) := by
  have h0 : Alias29.U2752.Top.Mem.frameAt j 0 = frame j := by
    simp [Alias29.U2752.Top.Mem.frameAt, frame, Alias29.U2752.HT3.Frames.addr,
      Alias29.U2752.HT3.Frames.w]
  have hs : listStart s j = Alias29.U2752.Top.Mem.startOf s j := by
    simp only [listStart, Alias29.U2752.Top.Mem.startOf, Alias29.U2752.Top.Mem.half, h0]
  have he : listEnd s j = Alias29.U2752.Top.Mem.endOf s j := by
    simp only [listEnd, Alias29.U2752.Top.Mem.endOf, Alias29.U2752.Top.Mem.half, h0]
  have small : Alias29.U2752.Top.Mem.endOf s j < 2^32 := by
    unfold Alias29.U2752.Top.Mem.endOf Alias29.U2752.Top.Mem.half
    exact BitVec.isLt _
  have st := node.start
  have fi := node.finish
  refine ⟨i, ?_, ?_⟩
  · rw [Alias29.U2752.Top.Mem.slotAt, BitVec.toNat_ofNat, hs, st,
      Nat.mod_eq_of_lt (by omega)]
  · rw [hs, he]
    omega

#print axioms slot_inList
end Alias29.U2752.SignerLog.HT3Walk
