import Uniform2752JoinLeafRecords

/-! Saved tip metadata, addressed by heap index while x4 points elsewhere. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap Uniform2752.JoinReplay
open Uniform2752.JoinPackets (Body Producer)
open TopHash (triple Span)
open LowerFrames (base count_le modulus)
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

structure Metadata (s : MachineState) (l : Layer) (j n : Nat) (p : Producer) (x : Word) : Prop where
  first : read s (base j) = JoinSweep.start l j
  last : read s (base j+4) = JoinSweep.start l j+32*n
  limit : read s (base j+8) = JoinSweep.start l j+32*capacity l j
  kids : read s (base j+16) = 0
  parent : read s (base j+20) = base (j/2)
  label : read s (base (j/2)+12) = modulus l (j/2)
  header : (s.getMem (w (base j+32))).toNat = Uniform2752.JoinHeader.base p
  ptr : read s (base j+40) = x.toNat
  out : read s (base j+48) = buffer l j
  tree : s.getMem 0x2008 = p.tree

variable {s t : MachineState} {l : Layer} {j n : Nat} {p : Producer} {x : Word}

theorem Metadata.move (h : Metadata s l j n p x) (cur : Cursor l s j t)
    (hi : j < LowerFrames.count l) : Metadata t l j n p x := by
  have := count_le l
  have lim : base (j+1) ≤ 2^24 := by unfold base;omega
  have addr : (w (base j+32)).toNat = base j+32 := small (by unfold base at lim ⊢;omega)
  have hd := cur.frames.word lim (w (base j+32)) (by rw [addr];unfold base;omega)
    (by rw [addr];unfold base;omega) (by rw [addr];unfold base;omega)
  refine ⟨?_,?_,?_,?_,?_,?_,by rw [hd,h.header],?_,?_,cur.tree.trans h.tree⟩
  all_goals rw [cur.frames _ (by unfold base;omega) (by unfold base;omega)
    ⟨by unfold base;omega,by unfold base;omega⟩]
  all_goals first | exact h.first | exact h.last | exact h.limit | exact h.kids | exact h.parent | exact h.label | exact h.ptr | exact h.out

structure Focus (s : MachineState) (j : Nat) : Prop where
  frame : s.getReg .x4 = w (base j)
  root : s.getReg .x6 = 0x92040
  ports : TopHash.Ports s

theorem Focus.address (h : Focus t j) (hi : j < LowerFrames.count l) :
    (t.getReg .x4).toNat = base j := by
  have := count_le l
  rw [h.frame,small (by unfold base;omega)]

theorem Focus.field (h : Focus t j) (hi : j < LowerFrames.count l) (off : Nat) :
    (TopSeek.field t off).toNat = read t (base j+off) := by
  have al : (t.getReg .x4).toNat%8 = 0 := by rw [h.address hi];unfold base;omega
  rw [TopSeek.field,← read_word t _ al,h.address hi]

theorem Metadata.pointers (h : Metadata t l j n p x) (cur : Focus t j)
    (hi : j < LowerFrames.count l) :
    start t = w (JoinSweep.start l j) ∧
    (start t).toNat = JoinSweep.start l j ∧
    (start t).toNat+32*n = (TopHash.slot t).toNat ∧ triple t = x := by
  have pos := cur.address hi
  have al : (t.getReg .x4).toNat%8 = 0 := by rw [pos];unfold base;omega
  have lim := JoinSweep.room hi
  unfold buffer at lim
  have first : (start t).toNat = JoinSweep.start l j := by
    rw [start,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      ← JoinBand.low t _ al,pos,h.first]
  refine ⟨BitVec.eq_of_toNat_eq (first.trans (small (by omega)).symm),first,?_,?_⟩
  · rw [TopHash.slot,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      ← JoinBand.high t _ al,pos,h.last,first]
  · exact BitVec.eq_of_toNat_eq ((cur.field hi 40).trans h.ptr)

#print axioms Metadata.pointers
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
