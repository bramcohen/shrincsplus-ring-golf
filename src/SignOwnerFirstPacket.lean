import SignOwnerFirstTable
import SignOwnerComparison
import OwnerMatched2752

/-! At the first hit the pair handler hashes header 0x600, the tree
position, and the root words of owner zero followed by owner one.
The parent list starts empty and has room for this insertion. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {h : Height} {s t u v w x y l r : MachineState} {q : Hash}

def packetWords (pos : Word) (a b : BitVec 256) : Nat → Word
  | 0 => 0x600
  | 1 => pos
  | 2 => Cached.low a
  | 3 => Cached.high a
  | 4 => Cached.low b
  | 5 => Cached.high b
  | _ => 0

def PairInputs (h : Height) (q : Hash) (pos : Word) (s : MachineState) :=
  ∃ x l w y r t, OwnerMenu.Result q x l w h.tip h.firstFrame h.firstList 0 ∧
    OwnerMenu.Result q y r t h.tip h.secondFrame h.secondList 0 ∧
    RightReturn h w t ∧ Compared h t s ∧
    TopSeek.label t h.leftRecord = TopSeek.label t h.rightRecord ∧
    OwnerMatched.request s = TopHash.packet (packetWords pos
      (OwnerMenu.reply q x l h.firstFrame h.firstList 0)
      (OwnerMenu.reply q y r h.secondFrame h.secondList 0))

theorem Compared.inputs (c : Compared h t s) (data : ParentData h s)
    (left : OwnerMenu.Result q x l w h.tip h.firstFrame h.firstList 0)
    (right : OwnerMenu.Result q y r t h.tip h.secondFrame h.secondList 0)
    (back : RightReturn h w t)
    (same : TopSeek.label t h.leftRecord = TopSeek.label t h.rightRecord)
    (lo : s.getReg .x17 = h.leftRecord)
    (hi : s.getReg .x18 = h.rightRecord) : PairInputs h q (y.getMem 4320) s := by
  refine ⟨x,l,w,y,r,t,left,right,back,c,same,?_⟩
  apply congrArg TopHash.packet
  funext i
  match i with
  | 0 =>
    rw [TopHash.pairWords,TopHash.header,c.parent]
    exact data.header
  | 1 =>
    rw [TopHash.pairWords,c.outside _ (by decide)]
    exact right.position
  | 2 =>
    rw [TopHash.pairWords,lo,c.outside _ (by cases h <;> decide),
      back.left _ (by cases h <;> decide) (by cases h <;> decide)]
    exact left.root.first
  | 3 =>
    rw [TopHash.pairWords,lo,c.outside _ (by cases h <;> decide),
      back.left _ (by cases h <;> decide) (by cases h <;> decide)]
    exact left.root.second
  | 4 =>
    rw [TopHash.pairWords,hi,c.outside _ (by cases h <;> decide)]
    exact right.root.first
  | 5 =>
    rw [TopHash.pairWords,hi,c.outside _ (by cases h <;> decide)]
    exact right.root.second
  | _+6 => rfl

structure PairCall (h : Height) (q : Hash) (pos : Word) (s : MachineState) : Prop where
  pc : s.pc = TopSeek.loc h.seek 90
  frame : s.getReg .x4 = h.parentPtr
  pass : s.getReg .x7 = 0
  twin : s.getReg .x26 = 0
  left : s.getReg .x17 = h.leftRecord
  right : s.getReg .x18 = h.rightRecord
  pair : TopHash.PairReady s
  data : ParentData h s
  inputs : PairInputs h q pos s

structure Joined (h : Height) (q : Hash) (s t : MachineState) : Prop where
  inserted : OwnerMatched.Inserted h.seek 90 s t (q (OwnerMatched.request s)) 0 h.modulus
  pc : t.pc = TopSeek.loc h.seek 18
  node : t.getReg .x4 = h.parentPtr
  pass : t.getReg .x7 = 0
  twin : t.getReg .x26 = 0
  dst : TopHash.slot s = h.parentRecord
  finish : (TopHash.slot t).toNat = h.parentRecord.toNat + 32
  fresh : extractWord32 (t.getMem (h.parentRecord+24)) 1 = 0
  label : (extractWord32 (t.getMem (h.parentRecord+24)) 0).toNat =
    (q (OwnerMatched.request s)).toNat % 2^120 % h.modulus
  left : extractWord32 (t.getMem (h.parentRecord+16)) 0 = h.leftRecord.truncate 32
  right : extractWord32 (t.getMem (h.parentRecord+16)) 1 = h.rightRecord.truncate 32

theorem PairCall.run {pos : Word} (a : PairCall h q pos s) :
    ∃ t k, k ≤ 65 ∧ FixedSegment image q (Eq t) s 1 k ∧ Joined h q s t := by
  obtain ⟨t,k,limit,path,out⟩ := OwnerMatched.fixed q (.owner h.site) a.pc a.pair
    (a.data.table a.frame)
  rw [a.pass,TopTwins.charge,if_pos rfl] at path
  have slot := a.data.slot a.frame
  obtain ⟨_,twin,fresh⟩ := out.twins.resolve_right (by rintro ⟨j,hj,_⟩; omega)
  refine ⟨t,60+(k+3),by omega,path,out,?_,(out.regs _ (by decide)).trans a.frame,
    (out.regs _ (by decide)).trans a.pass,twin.trans a.twin,slot,?_,?_,?_,?_,?_⟩
  · rw [out.pc,OwnerMatched.destination,a.pass,if_pos rfl]
  · rw [out.endEq,slot]
  · rw [← slot]; exact fresh
  · rw [← slot]; exact out.record.label
  · rw [← slot,out.record.left,a.left]
  · rw [← slot,out.record.right,a.right]

theorem Joined.keep (a : Joined h q s t) (x : Word)
    (range : x.toNat < 0x2000 ∨ (0x2060 ≤ x.toNat ∧ x.toNat < 0x101000) ∨ 0x800000 ≤ x.toNat) :
    t.getMem x = s.getMem x := by
  have ptr := (a.inserted.regs .x4 (by decide)).symm.trans a.node
  have bounds : 0x101000 ≤ h.parentPtr.toNat ∧ h.parentPtr.toNat < 0x800000 ∧
      0x101000 ≤ h.parentRecord.toNat ∧ h.parentRecord.toNat+32 ≤ 0x800000 := by
    cases h <;> decide
  exact a.inserted.mem _ (by omega) (by rw [ptr]; intro e; rw [e] at range; omega)
    (by rw [a.dst]; omega) (by intro i hi; omega)

end Alias29.U2752.Signer.Scan.Stores.Owner
