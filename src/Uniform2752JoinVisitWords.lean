import Uniform2752JoinVisit

/-! The first two words of a lazy callback are fixed by the place
and layer. The remaining payload comes from the two selected slots. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer (Tree)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.Digest (Place)
open TopBatch (w read)
open JoinSweep (Plan Travel ModeZero AllSaved Covered RootData Offers AtSeek Issued cost)
open LowerFrames (seekPC base)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {s t u : MachineState} {l : Layer} {plan r : Plan} {out : List Pair}
  {q : Hash} {T : Tree} {f : Tree.Prepare} {n : Nat}
open JoinSweep (cursorAt stepAt prior)

open JoinSweep (CleanHeap LeafInputs producerLimit)
variable {A : Word → Prop} {old decoded : MachineState} {p : Place}
  {b leafPrice : Nat}


open Stores.UpperOffer (words)
variable {v start : MachineState} {m : Nat}

def coordinate (p : Place) : Layer → Word
  | .ht0 => BitVec.ofNat 64 p.2.1.val
  | .ht1 => BitVec.ofNat 64 p.2.2.1.val
  | .ht2 => BitVec.ofNat 64 p.2.2.2.val

def packedPlace (p : Place) : Word :=
  Stores.packCoords (BitVec.ofNat 64 p.1.val) (BitVec.ofNat 64 p.2.1.val)
    (BitVec.ofNat 64 p.2.2.1.val) (BitVec.ofNat 64 p.2.2.2.val)

theorem VisitInput.words_at (input : VisitInput p l v) (keep : Preserved v u) :
    words (parent l) u 0 = (coordinate p l <<< (12 : Nat)) ||| (parent l).tag ∧
    words (parent l) u 1 = packedPlace p >>> (parent l).shift := by
  obtain ⟨d,coords,fields⟩ := input.coords
  have eq : u.getMem (parent l).offset = coordinate p l := by
    rw [keep _ (by cases l <;> unfold Safe <;> decide),
      fields _ (by cases l <;> unfold Fields <;> decide)]
    cases l
    · exact coords.row
    · exact coords.slot
    · exact coords.column
  have idx : u.getMem 4320 = packedPlace p := by
    rw [keep _ (by unfold Safe;decide),fields _ (by unfold Fields;decide)]
    exact coords.packed
  simp only [words,eq,idx,and_self]

theorem Meter.words_at {init : Plan} (prev : Meter l q T f init start plan s out n)
    (path : Travel l q T f 1 plan r s u m) (ready : LowerFrames.Ready l v start)
    (input : VisitInput p l v) :
    words (parent l) u 0 = (coordinate p l <<< (12 : Nat)) ||| (parent l).tag ∧
    words (parent l) u 1 = packedPlace p >>> (parent l).shift := by
  obtain ⟨tr,_⟩ := Batch.retained_transfer path.run path.memory (path.regs _ (by decide))
  exact input.words_at ((prepared ready).trans (prev.frame.trans tr.frame))

#print axioms Meter.words_at
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
