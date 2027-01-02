import HT3RouteMarks2752
import Alias29TreeDouble

/-! The match continuation has reached an unused tip. Its packet is
already determined by the ideal endpoints of leaf eight. -/

namespace Alias29.U2752.HT3.Launch
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {h : Hash} {sk : SecretKey} {s v x z y : MachineState}
  {i j n f : Nat}

open Alias29.Images.FieldTree
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Alias29.U2752.HT3.Launch.Group (upperWrites)
open Frames (addr)

private theorem leaf_header (x y z : Node) (f : Nat) :
    packHdr0 0 1 3 f 0 0 0 ||| (BitVec.ofNat 64 (nodeHiBit x) <<< (40 : Nat)) |||
      (BitVec.ofNat 64 (nodeHiBit y) <<< (41 : Nat)) |||
      (BitVec.ofNat 64 (nodeHiBit z) <<< (42 : Nat)) =
      packHdr0 0 1 3 f 0 0 (hiMaskOf [x,y,z]) := by
  have pair : BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2^41) =
      (BitVec.ofNat 64 (nodeHiBit y) <<< (41 : Nat)) |||
        (BitVec.ofNat 64 (nodeHiBit z) <<< (42 : Nat)) := by
    unfold nodeHiBit
    split <;> split <;> rfl
  rw [← fold_hdr, BitVec.or_comm _ (packHdr0 _ _ _ _ _ _ _),
    BitVec.or_comm (BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2^41)) _, pair]
  simp only [BitVec.or_assoc]

/-- All eight words, including the three high bits in the header. -/
theorem fresh_packet {nodes : Node × Node × Node} (data : HT3Marks.Triple s f nodes)
    (tree : s.getMem 0x2008 = 0) (nonce : TopHash.nonce s = 0)
    (head : TopHash.header s = packHdr0 0 1 3 f 0 0 0)
    (pos : TopHash.triple s = LeafMark.triples f) :
    TopHash.packet (TopHash.tipWords s) = wireFoldLeaf 3 0 f [nodes.1,nodes.2.1,nodes.2.2] := by
  obtain ⟨a,b,d⟩ := nodes
  obtain ⟨⟨x0,x1,x2⟩,⟨y0,y1,y2⟩,⟨z0,z1,z2⟩⟩ := data
  rw [BitVec.add_assoc] at y1 y2 z1 z2
  change s.getMem (LeafMark.triples f + 16) = BitVec.ofNat 64 (nodeHiBit a) at x2
  change s.getMem (LeafMark.triples f + 40) = BitVec.ofNat 64 (nodeHiBit b) at y2
  change s.getMem (LeafMark.triples f + 64) = BitVec.ofNat 64 (nodeHiBit d) at z2
  unfold TopHash.packet wireFoldLeaf wireCircuit
  apply congrArg (mkQuery 1 le_rfl)
  funext i
  match i with
  | 0 =>
    change TopHash.tipHeader s = packHdr0 0 1 3 f 0 0 (hiMaskOf [a,b,d])
    rw [TopHash.tipHeader, head, nonce, pos, x2, y2, z2,
      show ((0 : Word) <<< (33 : Nat)) = 0#64 by rfl, BitVec.or_zero]
    exact leaf_header a b d f
  | 1 => exact tree
  | 2 => rw [TopHash.tipWords,pos]; exact x0
  | 3 => rw [TopHash.tipWords,pos]; exact x1
  | 4 => rw [TopHash.tipWords,pos]; exact y0
  | 5 => rw [TopHash.tipWords,pos]; exact y1
  | 6 => rw [TopHash.tipWords,pos]; exact z0
  | 7 => rw [TopHash.tipWords,pos]; exact z1
  | i+8 =>
    change 0 = nodesPayloadWord [a,b,d] (i+8-2)
    rw [nodesPayloadWord, List.getElem?_eq_none (by simp; omega)]

/-- The untouched frame gives leaf eight's header, equal list ends
and the address of its exported triple. -/
theorem Group.NextGroup.tip520 (next : Group.NextGroup .sign h s x z y) (r : First sk h s) :
    TopHash.nonce y = 0 ∧ TopHash.header y = 0x83100 ∧
    TopHash.triple y = LeafMark.triples 8 := by
  obtain ⟨_,_,_,_,_,_,heap,mem⟩ := next.live.installed r next.link
  have fields := heap.readback 520 (by decide) (by decide)
  have read (i : Nat) := live_word mem 520 i (by decide)
  have safe : untouched upperWrites (addr 520 + 0) := by unfold untouched; decide +kernel
  have start := (read 0 safe).trans (congrArg (BitVec.zeroExtend 64) fields.start)
  have finish := (read 4 safe).trans (congrArg (BitVec.zeroExtend 64) fields.finish)
  refine ⟨?_, ?_, ?_⟩
  · change (extractWord32 (y.getMem (addr 520 + 0#64)) 0).zeroExtend 64 = _ at start
    change (extractWord32 (y.getMem (addr 520 + 0#64)) 1).zeroExtend 64 = _ at finish
    rw [BitVec.add_zero] at start finish
    simp only [TopHash.nonce, next.frame, start, finish, BitVec.sub_self]
    rfl
  · rw [TopHash.header, next.frame, mem _ (by unfold untouched; decide +kernel), fields.header]
    decide +kernel
  · rw [TopHash.triple, next.frame]
    exact (read 40 (by unfold untouched; decide +kernel)).trans
      ((congrArg (BitVec.zeroExtend 64) (fields.triple (by decide))).trans (by decide))

/-- Identify the next query on the match path without taking any
steps of the next four-tip group. -/
theorem Signer64.next_tip {entry : MachineState} {p q : Nat}
    (r : Signer64 sk h entry s v x z y p q i j n) (hit : n = 1) :
    let nodes := (Top.triples (evalWithAnswerFn h (Top.leaves sk))).getD 8 (0,0,0)
    TopHash.packet (TopHash.tipWords y) =
      wireFoldLeaf 3 0 8 [nodes.1,nodes.2.1,nodes.2.2] := by
  obtain ⟨_,_,_,_,next⟩ := r.route.outcome.resolve_left (fun miss => by have := miss.2.2.2.1; omega)
  obtain ⟨nonce,head,pos⟩ := next.tip520 r.first
  exact fresh_packet (r.values.triples (f := 8) (by decide)) r.values.tree nonce head pos

#print axioms fresh_packet
#print axioms Group.NextGroup.tip520
#print axioms Signer64.next_tip
end Alias29.U2752.HT3.Launch
