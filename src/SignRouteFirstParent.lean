import SignRouteTipMatched
import SignOwnerEmptyInsert

/-! Statement and proofs; built by the lead before landing.

At the first matched parent of a lower tree, the pair of the two ordered tips enters the insertion
into the empty list of the parent. Under the actual hash the insertion is one exact HASH block of
64 ordinary cycles, and it writes the record of the parent: its two child pointers are the head
slot and the right slot of the layer, and its label is the answer modulo the modulus of the
parent. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (addr cut lists seekPC)
open TopSeek (word first field loc)
open TopHash (slot)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r u s t z v y x m : MachineState} {h : Hash}

theorem PairEntry.insert (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y) :
    ∃ t, OwnerLoop.Run h m t 1 64 ∧
      OwnerMatched.Inserted (seekPC l) (matched l) m t (h (OwnerMatched.request m)) 0 (parentMod l) :=
  OwnerMatched.insert_empty h (site l) a.pc (a.ready d) (a.table d) a.ordered.mode

theorem PairEntry.parent_record (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y) :
    ∃ t, OwnerLoop.Run h m t 1 64 ∧
      extractWord32 (t.getMem (slot m + 16)) 0 = (headSlot l).truncate 32 ∧
      extractWord32 (t.getMem (slot m + 16)) 1 = (rightSlot l).truncate 32 ∧
      (extractWord32 (t.getMem (slot m + 24)) 0).toNat =
        (h (OwnerMatched.request m)).toNat % 2^120 % parentMod l := by
  obtain ⟨t, run, ins⟩ := a.insert d
  refine ⟨t, run, ?_, ?_, ins.record.label⟩
  · rw [ins.record.left, a.ordered.left]
  · rw [ins.record.right, a.ordered.right]

#print axioms PairEntry.insert
#print axioms PairEntry.parent_record
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
