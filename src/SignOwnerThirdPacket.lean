import SignOwnerThirdRevisit
import SignOwnerEmptyInsert

/-! On a hit the input packet uses owner zero's second root, owner
one's first root, and the tree position saved by the decoder. The
parent list is still empty, so the pair can be inserted immediately. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores
open Owner (Height Target)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Height} {s t u : MachineState} {x : Word} {k f z len o : Nat}
open WordMem
variable {q : Hash} {pos : Word}

def ThirdInputs (h : Height) (q : Hash) (pos : Word) (s : MachineState) :=
  ∃ l a t r b u, OwnerMenu.Result q l a t h.tip h.firstFrame h.firstList 1 ∧
    OwnerMenu.Result q r b u h.tip h.secondFrame h.secondList 0 ∧
    let left := OwnerMenu.reply q l a h.firstFrame h.firstList 1
    let right := OwnerMenu.reply q r b h.secondFrame h.secondList 0
    Cached.low left &&& 255#64 = Cached.low right &&& 255#64 ∧
    OwnerMatched.request s = TopHash.packet (Owner.packetWords pos left right)

structure ThirdCall (h : Height) (q : Hash) (pos : Word) (s : MachineState) : Prop where
  pc : s.pc = loc h.seek 90
  frame : s.getReg .x4 = h.parentPtr
  pass : s.getReg .x7 = 0
  twin : s.getReg .x26 = 0
  left : s.getReg .x17 = thirdRecord h
  right : s.getReg .x18 = h.rightRecord
  pair : TopHash.PairReady s
  data : Owner.ParentData h s
  inputs : ThirdInputs h q pos s

theorem ThirdPair.call (p : ThirdPair h q s) (c : ThirdDecision h o s t)
    (r : ThirdReturn h f z len o s) (ports : Cached.Ports s)
    (position : s.getMem 0x2008 = pos) (again : o = 0)
    (same : label s (thirdRecord h) = label s h.rightRecord) :
    ThirdCall h q pos t := by
  rcases c.branch with ⟨other,_⟩|⟨_,ne,_⟩|⟨_,_,pc,lo,hi,_⟩
  · omega
  · exact False.elim (ne same)
  · have ptr : t.getReg .x4 = h.parentPtr := by rw [c.parent,thirdParent,if_pos again]
    have data := p.data.keep (t := t) (fun x hx =>
      c.mem x (by rw [thirdParent,if_pos again]; exact hx.2.2))
    obtain ⟨l,a,left,draw⟩ := p.left
    obtain ⟨y,b,u,right,peer⟩ := p.right
    refine ⟨pc,ptr,(c.regs _ (by decide)).trans r.pass,(c.regs _ (by decide)).trans (p.clean same),
      lo,hi,c.ready r ports again same,data,l,a,s,y,b,u,left,right,
      draw.key.symm.trans (same.trans peer.key),?_⟩
    apply congrArg TopHash.packet
    funext i
    match i with
    | 0 =>
      rw [TopHash.pairWords,TopHash.header,ptr]
      exact data.header
    | 1 =>
      rw [TopHash.pairWords,c.outside _ (by decide)]
      exact position
    | 2 =>
      rw [TopHash.pairWords,lo,c.outside _ (by cases h <;> decide)]
      exact draw.low
    | 3 =>
      rw [TopHash.pairWords,lo,c.outside _ (by cases h <;> decide)]
      exact draw.high
    | 4 =>
      rw [TopHash.pairWords,hi,c.outside _ (by cases h <;> decide)]
      exact peer.low
    | 5 =>
      rw [TopHash.pairWords,hi,c.outside _ (by cases h <;> decide)]
      exact peer.high
    | _+6 => rfl

structure ThirdJoined (h : Height) (q : Hash) (s t : MachineState) : Prop where
  inserted : OwnerMatched.Inserted h.seek 90 s t (q (OwnerMatched.request s)) 0 h.modulus
  pc : t.pc = loc h.seek 18
  node : t.getReg .x4 = h.parentPtr
  pass : t.getReg .x7 = 0
  twin : t.getReg .x26 = 0
  dst : TopHash.slot s = h.parentRecord
  finish : (TopHash.slot t).toNat = h.parentRecord.toNat + 32
  fresh : extractWord32 (t.getMem (h.parentRecord+24)) 1 = 0
  label : (extractWord32 (t.getMem (h.parentRecord+24)) 0).toNat =
    (q (OwnerMatched.request s)).toNat % 2^120 % h.modulus
  left : extractWord32 (t.getMem (h.parentRecord+16)) 0 = (thirdRecord h).truncate 32
  right : extractWord32 (t.getMem (h.parentRecord+16)) 1 = h.rightRecord.truncate 32

theorem ThirdCall.run (a : ThirdCall h q pos s) :
    ∃ t, OwnerLoop.Run q s t 1 64 ∧ ThirdJoined h q s t := by
  obtain ⟨t,path,out⟩ := OwnerMatched.insert_empty q (.owner h.site) a.pc a.pair
    (a.data.table a.frame) a.pass
  have slot := a.data.slot a.frame
  obtain ⟨_,twin,fresh⟩ := out.twins.resolve_right (by rintro ⟨j,hj,_⟩; omega)
  refine ⟨t,path,out,?_,(out.regs _ (by decide)).trans a.frame,
    (out.regs _ (by decide)).trans a.pass,twin.trans a.twin,slot,?_,?_,?_,?_,?_⟩
  · rw [out.pc,OwnerMatched.destination,a.pass,if_pos rfl]
  · rw [out.endEq,slot]
  · rw [← slot]; exact fresh
  · rw [← slot]; exact out.record.label
  · rw [← slot,out.record.left,a.left]
  · rw [← slot,out.record.right,a.right]

theorem ThirdJoined.keep (a : ThirdJoined h q s t) (x : Word)
    (range : x.toNat < 0x2000 ∨ (0x2060 ≤ x.toNat ∧ x.toNat < 0x101000) ∨ 0x800000 ≤ x.toNat) :
    t.getMem x = s.getMem x := by
  have ptr := (a.inserted.regs .x4 (by decide)).symm.trans a.node
  have bounds : 0x101000 ≤ h.parentPtr.toNat ∧ h.parentPtr.toNat < 0x800000 ∧
      0x101000 ≤ h.parentRecord.toNat ∧ h.parentRecord.toNat+32 ≤ 0x800000 := by
    cases h <;> decide
  exact a.inserted.mem _ (by omega) (by rw [ptr]; intro e; rw [e] at range; omega)
    (by rw [a.dst]; omega) (by intro i hi; omega)

end Alias29.U2752.Signer.Scan.Attached.Route
