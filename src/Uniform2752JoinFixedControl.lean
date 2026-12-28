import Uniform2752JoinFixed

/-! Read the suspended header, parent modulus and branch fields from
the unchanged prefix of the actual descending heap. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base lists count count_le list_step list_span capacity seekPC)
open JoinPick (Control)
open Uniform2752.JoinLabel (divisor)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
open TopBatch (read w small)
open LowerFrames (modulus cap_pos)
open TopBatch.Next (Layout)
open JoinRecover (Child)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {initial s : MachineState} {l : Layer} {j : Nat} {head tree : Word}

theorem Cursor.address (cur : Cursor l initial j s) (hi : j < count l) :
    (s.getReg .x4).toNat = base j := by
  have := count_le l
  rw [cur.frame,small (by unfold base;omega)]

theorem Cursor.field (cur : Cursor l initial j s) (hi : j < count l) (off : Nat) :
    (TopSeek.field s off).toNat = read s (base j+off) := by
  have al : (s.getReg .x4).toNat%8 = 0 := by rw [cur.address hi];unfold base;omega
  rw [TopSeek.field,← read_word s _ al,cur.address hi]

theorem Fixed.control (h : Fixed s l j head) (cur : Cursor l initial j s)
    (lo : 2 ≤ j) (hi : j < count l) (tr : initial.getMem 0x2008 = tree) :
    Control s (start l j) (capacity l j) (modulus l (j/2)) head tree := by
  have lim := count_le l
  have frame := cur.address hi
  have parent : (TopHash.parent s).toNat = base (j/2) :=
    (cur.field hi 20).trans h.parent
  have align : (s.getReg .x4).toNat%8 = 0 := by rw [frame];unfold base;omega
  have pa : (TopHash.parent s).toNat%8 = 0 := by rw [parent];unfold base;omega
  have startLo : 0xc0000 ≤ start l j := (list_span hi.le).1
  have bound := room hi
  unfold buffer at bound
  have fit := parent_fits hi
  refine ⟨⟨?_,?_,align⟩,⟨?_,?_,pa⟩,?_,?_,start_align hi,by omega,?_,
    (cur.field hi 8).trans h.limit,cur.ports,cur.mode (by omega),?_,?_,fit,?_,?_,
    cur.tree.trans tr⟩
  · rw [frame];unfold base;omega
  · rw [frame];change base j+64 ≤ 2^24;unfold base;omega
  · rw [parent];unfold base;omega
  · rw [parent];change base (j/2)+64 ≤ 2^24;unfold base;omega
  · rw [parent,frame];unfold base;omega
  · rw [frame];unfold base;omega
  · apply BitVec.eq_of_toNat_eq
    rw [TopHash.start,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      ← JoinBand.low s _ align,frame,h.first,small (by omega)]
  · intro e
    rw [e,cur.root] at frame
    change 0x92040 = base j at frame
    unfold base at frame
    omega
  · apply beq_eq_false_iff_ne.mpr
    intro e
    have val := (cur.field hi 16).trans h.kids
    rw [e] at val
    change 0 = base (2*j) at val
    unfold base at val
    omega
  · apply BitVec.eq_of_toNat_eq
    have := fit.2.1
    change (TopSeek.word s (TopHash.parent s) 12).toNat = (w (modulus l (j/2))).toNat
    rw [← read_word s _ pa,parent,h.label,small (by omega)]
  · rw [TopHash.header,cur.frame,show w (base j)+32 = w (base j+32) from bv_ofNat_add _ _]
    exact h.header

#print axioms Fixed.control
end
end Alias29.U2752.JoinSweep
