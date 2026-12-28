import Uniform2752JoinRowFrame

/-! Derive all tip execution bounds directly from the installed frame. -/

namespace Alias29.U2752.JoinSweep.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000


variable {l : Layer} {s t : MachineState} {j i n : Nat}


open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Focus read_word)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Layout Buffer)
open TopHash (Span)
open HT3.Matched (Table)
open Uniform2752.JoinLabel (Fits)

theorem RowFrame.pointers (h : RowFrame l j t) (cur : Focus t j) (hi : j < count l) :
    (TopHash.start t).toNat = start l j ∧
    (TopHash.start t).toNat+32*delivered t l j = (TopHash.slot t).toNat := by
  have pos := cur.address hi
  have al : (t.getReg .x4).toNat%8 = 0 := by rw [pos];unfold base;omega
  have first : (TopHash.start t).toNat = start l j := by
    rw [TopHash.start,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      ← JoinBand.low t _ al,pos,h.first]
  refine ⟨first,?_⟩
  rw [TopHash.slot,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
    ← JoinBand.high t _ al,pos,h.last,first]

theorem RowFrame.layout (h : RowFrame l j t) (cur : Focus t j)
    (lo : 2 ≤ j) (hi : j < count l) (cut : count l/2 ≤ j) :
    Layout t (capacity l j) ∧ Buffer t (capacity l j) (buffer l j) := by
  obtain ⟨first,_⟩ := h.pointers cur hi
  have range := h.ptr cut
  have ptr : (TopHash.triple t).toNat = read t (base j+40) := cur.field hi 40
  have span : Span (TopHash.triple t) 72 := by
    refine ⟨?_,?_,?_⟩ <;> rw [ptr] <;> first | omega | unfold MEMORY_BYTES;omega
  have early : (TopHash.triple t).toNat+72 ≤ base j := by unfold base;omega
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
  have room : (TopHash.start t).toNat+32*capacity l j ≤ buffer l j := by unfold buffer;omega
  refine ⟨⟨⟨cur.ports,node,span⟩,by rw [pos];exact early,ancestor,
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
    exact BitVec.eq_of_toNat_eq ((cur.field hi 16).trans (h.kids.trans (if_neg (by omega))))
  · rw [pos];unfold base;omega

theorem RowFrame.table (h : RowFrame l j t) (cur : Focus t j)
    (cut : LowerFrames.count l/2 ≤ j) (hi : j < LowerFrames.count l)
    (lay : Layout t (capacity l j)) (buf : Buffer t (capacity l j) (buffer l j))
    (lt : delivered t l j < capacity l j) : Table t (delivered t l j) 1 := by
  have par : (TopHash.parent t).toNat = base (j/2) := (cur.field hi 20).trans h.parent
  have pa : (TopHash.parent t).toNat%8 = 0 := by rw [par];unfold base;omega
  have bound := lay.ready.nodeFrame.hi
  have anc := lay.ancestor
  have space : Span (TopHash.parent t) 64 :=
    ⟨by rw [par];unfold base;omega,by omega,pa⟩
  have countEq := (h.pointers cur hi).2
  have al := buf.aligned
  have before := buf.before
  have extent := lay.extent
  have lo := lay.ready.nodeFrame.lo
  have dest : Span (TopHash.slot t) 32 := ⟨by omega,by omega,by omega⟩
  refine ⟨⟨lay.ready.nodeFrame,space,dest,by omega,by omega⟩,before,al,countEq,
    by unfold Fits;decide,?_⟩
  apply BitVec.eq_of_toNat_eq
  change (TopSeek.word t (TopHash.parent t) 12).toNat = 1
  rw [← read_word t _ pa,par,h.label,JoinSweep.leaf_mod cut hi]


#print axioms RowFrame.layout
#print axioms RowFrame.table
end
end Alias29.U2752.JoinSweep.Physical
