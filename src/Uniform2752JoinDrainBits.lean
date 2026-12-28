import Uniform2752JoinCreditShort

/-! Decode STEP, the start fields and indirect labels in the same heap used to build the grid. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.UpperOffer (Entry Pair regs Snapshot)
open LowerFrames (seekPC)
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open TopCombine (Kept Valid Row Outer leftMore rightMore pointed)
open TopBatch (w read small)
open RingRows (Run)
open JoinSweep (Plan vector normalized rootTest remainingPairs stepAt)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {d s t u : MachineState} {l : Layer} {p : Place} {h : Hash} {a : Plan}
  {x y m i j : Nat} {xs ys : List Nat}

theorem round_eq (v : Column d s) : (OwnerBatch.rounds s).toNat = stepAt d 1 := by
  rw [OwnerBatch.rounds,v.root,TopSeek.word_eq_getWord32 (by decide)]
  change (TopCombine.read s (w (LowerFrames.base 1+24))).toNat = _
  rw [v.heap.read_eq (by decide),TopBatch.word_read,JoinAction.word_val]
  rfl

theorem start_left (v : Column d s) :
    (OwnerBatch.childStart s 0).toNat = read d (LowerFrames.base 2) := by
  rw [OwnerBatch.childStart,v.kids,TopSeek.word_eq_getWord32 (by decide)]
  change (TopCombine.read s (w (LowerFrames.base 2))).toNat = _
  rw [v.heap.read_eq (by decide),TopBatch.word_read,JoinAction.word_val]

theorem start_right (v : Column d s) :
    (OwnerBatch.childStart s 64).toNat = read d (LowerFrames.base 3) := by
  rw [OwnerBatch.childStart,v.kids,TopSeek.word_eq_getWord32 (by decide)]
  change (TopCombine.read s (w (LowerFrames.base 3))).toNat = _
  rw [v.heap.read_eq (by decide),TopBatch.word_read,JoinAction.word_val]

theorem ptr_eq {b : Word} (hb : 0xc0000 ≤ b.toNat) (mem : Heap d s)
    (eq : read d b.toNat = x) : TopCombine.read s b = w x := by
  rw [mem.read_eq (.inr hb),← eq]
  have hb' : w b.toNat = b := by simp [w]
  simpa only [hb'] using TopBatch.word_read d b.toNat

theorem label_eq {z : Reg} (mem : Heap d s)
    (e : Entry (w x)) (ptr : pointed s z = w x) :
    (TopCombine.label s z).toNat = read d (x+24) := by
  have hi := e.2.1
  have lo := e.1
  rw [TopCombine.label,ptr,mem.read_eq (.inr (by
    rw [BitVec.toNat_add_of_lt (by change (w x).toNat + 24 < 2^64; omega)]
    omega)),show w x + 24 = w (x+24) from bv_ofNat_add _ _,TopBatch.word_read,
    JoinAction.word_val]

#print axioms round_eq
#print axioms label_eq

end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
