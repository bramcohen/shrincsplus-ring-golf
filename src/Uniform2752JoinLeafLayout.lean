import Uniform2752JoinLeafFrame

/-! Frame and slot bounds at a resumed tip, including a full tip
which proceeds directly to output without allocating another slot. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap Uniform2752.JoinReplay
open Uniform2752.JoinPackets (Body Producer)
open TopHash (triple Span)
open LowerFrames (base count_le)
open TopHash (parent slot)
open HT3.Matched (Table)
open Uniform2752.JoinLabel (Fits divisor)
open JoinSweep (Cursor)
open HT3.Matched (old)
open JoinExtend (Records)
open Uniform2752.JoinClean (Value)
open Uniform2752.JoinStore
open JoinNode (Node)
open JoinSweep (Saved Move buffer)
open LowerFrames (capacity)
open LowerFrames (seekPC)
open TopBatch (w read small)
open TopHash (start)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {s t : MachineState} {l : Layer} {j n : Nat} {p : Producer} {x : Word}

theorem Metadata.layout (h : Metadata t l j n p x) (cur : Cursor l s j t)
    (lo : 2 ≤ j) (hi : j < LowerFrames.count l) (span : Span x 72) (early : x.toNat+72 ≤ base j) :
    Layout t (capacity l j) ∧ Buffer t (capacity l j) (buffer l j) := by
  obtain ⟨_,first,_,ptr⟩ := h.pointers cur hi
  have := count_le l
  have pos := cur.address hi
  have par : (TopHash.parent t).toNat = base (j/2) := (cur.field hi 20).trans h.parent
  have node : Span (t.getReg .x4) 64 := by
    refine ⟨?_,?_,?_⟩ <;> rw [pos] <;> simp only [base,MEMORY_BYTES] <;> omega
  have ancestor : (TopHash.parent t).toNat+64 ≤ (t.getReg .x4).toNat := by
    rw [par,pos];unfold base;omega
  have low : 0xc0000 ≤ JoinSweep.start l j := (LowerFrames.list_span hi.le).1
  have extent := JoinSweep.room hi
  have al := JoinSweep.start_align hi
  have buf := JoinSweep.buffer_align hi
  have room : (start t).toNat+32*capacity l j ≤ buffer l j := by unfold buffer;omega
  refine ⟨⟨⟨cur.ports,node,by rw [ptr];exact span⟩,by rw [ptr,pos];exact early,ancestor,
    by change _ ≤ 2^24;omega,?_,?_,?_⟩,
    ⟨?_,by omega,(cur.field hi 48).trans h.out,by omega,room,by omega⟩⟩
  · rw [first];exact (cur.field hi 8).trans h.limit
  · apply beq_eq_false_iff_ne.mpr
    intro eq
    rw [eq,cur.root] at pos
    change 0x92040 = base j at pos
    unfold base at pos
    omega
  · apply beq_iff_eq.mpr
    exact BitVec.eq_of_toNat_eq ((cur.field hi 16).trans h.kids)
  · rw [pos];unfold base;omega

theorem Metadata.table (h : Metadata t l j n p x) (cur : Cursor l s j t)
    (cut : LowerFrames.count l/2 ≤ j) (hi : j < LowerFrames.count l)
    (lay : Layout t (capacity l j)) (buf : Buffer t (capacity l j) (buffer l j))
    (lt : n < capacity l j) : Table t n 1 := by
  have par : (TopHash.parent t).toNat = base (j/2) := (cur.field hi 20).trans h.parent
  have pa : (TopHash.parent t).toNat%8 = 0 := by rw [par];unfold base;omega
  have bound := lay.ready.nodeFrame.hi
  have anc := lay.ancestor
  have space : Span (TopHash.parent t) 64 :=
    ⟨by rw [par];unfold base;omega,by omega,pa⟩
  have countEq := (h.pointers cur hi).2.2.1
  have al := buf.aligned
  have before := buf.before
  have extent := lay.extent
  have lo := lay.ready.nodeFrame.lo
  have dest : Span (slot t) 32 := ⟨by omega,by omega,by omega⟩
  refine ⟨⟨lay.ready.nodeFrame,space,dest,by omega,by omega⟩,before,al,countEq,
    by unfold Fits;decide,?_⟩
  apply BitVec.eq_of_toNat_eq
  change (TopSeek.word t (TopHash.parent t) 12).toNat = 1
  rw [← read_word t _ pa,par,h.label,JoinSweep.leaf_mod cut hi]

#print axioms Metadata.layout
#print axioms Metadata.table
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
