import Top2752ScanFlags
import Alias29TreeDouble
import HT3Coeff2752
import HT3LaunchMatched2752
import HT3LaunchRetry2752
import HT3RootScan2752
import SignPathPads
import HT3FrameRead2752

/-!
# The HT3 packet words are the model's queries

Status: proves point 4 of KeygenTieRefinement.md for both HT3 HASH calls, given the words in
memory; not shown: that a run reaches them (that is the representation's job).

Statement.
* `header_tip`, `header_join`: the header word that the install writes for frame `j`
  (`Frames.header j (origin j) (level j)`, read back by `Frames.Fields.header`) is
  `packHdr0 0 1 3 (leafOf j) 0 0 0` at a tip and `packHdr0 0 2 3 (j - 2^d) (8 - d) 0 0` at a join,
  with `d = log2 j`.
* `tip_packet`: with that header, the tree word 0 at `0x2008`, the nonce `n < 128` (the list
  length) and the triple `t` stored at `LeafMark.triples f`, the eight words `tipWords` form
  `wireCircuit 1 _ 1 3 0 f 0 n [t]`; with `f = leafOf j` this is `tipQuery j n t`
  (`tip_query`).
* `pair_packet`: with a join header, the tree word 0, and the two slots at x17 and x18 holding the
  words `lo`, `TopHash.high` of replies `a` and `b`, the words `pairWords` form
  `wireCircuit 1 _ 2 3 0 i d 0 [merkleNodeOf a, merkleNodeOf b]`; with `i = j - 2^d`,
  `d = 8 - log2 j` this is `joinQuery j (merkleNodeOf a) (merkleNodeOf b)` (`pair_query`).
  A node from `merkleNodeOf` has bit 128 clear (`nodeHiBit_merkle`), so the join header carries
  no high-bit mask.
-/

namespace Alias29.U2752.Top.Packets
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Alias29.Images.FieldTree
open Alias29.U2752.HT3 (Frames.header Frames.origin Frames.level)
set_option autoImplicit false

/-! ### Installed headers -/

theorem header_tip : ∀ j, j < 824 → 412 ≤ j →
    Frames.header j (Frames.origin j) (Frames.level j) = packHdr0 0 1 3 (leafOf j) 0 0 0 := by
  decide +kernel

theorem header_join : ∀ j, j < 412 → 1 ≤ j →
    Frames.header j (Frames.origin j) (Frames.level j) =
      packHdr0 0 2 3 (j - 2 ^ Nat.log2 j) (8 - Nat.log2 j) 0 0 := by
  decide +kernel

/-! ### The tip packet -/

private theorem tip_header (x y z : Node) (f n : Nat) :
    packHdr0 0 1 3 f 0 n 0 ||| (BitVec.ofNat 64 (nodeHiBit x) <<< (40 : Nat)) |||
      (BitVec.ofNat 64 (nodeHiBit y) <<< (41 : Nat)) |||
      (BitVec.ofNat 64 (nodeHiBit z) <<< (42 : Nat)) =
      packHdr0 0 1 3 f 0 n (hiMaskOf [x,y,z]) := by
  have pair : BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2^41) =
      (BitVec.ofNat 64 (nodeHiBit y) <<< (41 : Nat)) |||
        (BitVec.ofNat 64 (nodeHiBit z) <<< (42 : Nat)) := by
    unfold nodeHiBit
    split <;> split <;> rfl
  rw [← fold_hdr, BitVec.or_comm _ (packHdr0 _ _ _ _ _ _ _),
    BitVec.or_comm (BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2^41)) _, pair]
  simp only [BitVec.or_assoc]

theorem tip_packet {s : MachineState} {f n : Nat} (hn : n < 128) {nodes : Node × Node × Node}
    (data : Signer.HT3Marks.Triple s f nodes) (tree : s.getMem 0x2008 = 0)
    (nonce : TopHash.nonce s = BitVec.ofNat 64 n)
    (head : TopHash.header s = packHdr0 0 1 3 f 0 0 0)
    (pos : TopHash.triple s = LeafMark.triples f) :
    TopHash.packet (TopHash.tipWords s) =
      wireCircuit 1 le_rfl 1 3 0 f 0 n [nodes.1, nodes.2.1, nodes.2.2] := by
  obtain ⟨a,b,d⟩ := nodes
  obtain ⟨⟨x0,x1,x2⟩,⟨y0,y1,y2⟩,⟨z0,z1,z2⟩⟩ := data
  rw [BitVec.add_assoc] at y1 y2 z1 z2
  change s.getMem (LeafMark.triples f + 16) = BitVec.ofNat 64 (nodeHiBit a) at x2
  change s.getMem (LeafMark.triples f + 40) = BitVec.ofNat 64 (nodeHiBit b) at y2
  change s.getMem (LeafMark.triples f + 64) = BitVec.ofNat 64 (nodeHiBit d) at z2
  unfold TopHash.packet wireCircuit
  apply congrArg (mkQuery 1 le_rfl)
  funext i
  match i with
  | 0 =>
    change TopHash.tipHeader s = packHdr0 0 1 3 f 0 n (hiMaskOf [a,b,d])
    rw [TopHash.tipHeader, head, nonce, pos, x2, y2, z2, packHdr0_or_step _ _ _ _ _ hn]
    exact tip_header a b d f n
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

theorem tip_query (j n : Nat) (t : Node × Node × Node) :
    Top.tipQuery j n t = wireCircuit 1 le_rfl 1 3 0 (Top.leafOf j) 0 n [t.1, t.2.1, t.2.2] := rfl

/-! ### The join packet -/

theorem nodeHiBit_merkle (a : BitVec 256) : nodeHiBit (merkleNodeOf a) = 0 := by
  have lt : (merkleNodeOf a).toNat < 2^128 :=
    lt_of_lt_of_le (inMerkle_merkleNodeOf a) (by decide)
  unfold nodeHiBit
  rw [if_neg]
  rw [BitVec.getLsbD, Nat.testBit_eq_false_of_lt lt]
  decide

theorem lo0_merkle (a : BitVec 256) : nodeLo0 (merkleNodeOf a) = a.extractLsb' 0 64 := by
  apply BitVec.eq_of_toNat_eq
  unfold nodeLo0
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_zero,
    Top.Flags.merkle_words, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have := (TopHash.high a).isLt
  omega

theorem lo1_merkle (a : BitVec 256) : nodeLo1 (merkleNodeOf a) = TopHash.high a := by
  apply BitVec.eq_of_toNat_eq
  unfold nodeLo1
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Top.Flags.merkle_words,
    BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have h1 := (TopHash.high a).isLt
  have h2 : a.toNat % 2^64 < 2^64 := Nat.mod_lt _ (by positivity)
  rw [show (a.toNat % 2^64 + 2^64 * (TopHash.high a).toNat) / 2^64 = (TopHash.high a).toNat by
    omega]
  exact Nat.mod_eq_of_lt h1

/-- The join packet for any two nodes whose words sit at x17 and x18. -/
theorem pair_packet_nodes {s : MachineState} {i d : Nat} {x y : Node}
    (tree : s.getMem 0x2008 = 0)
    (head : TopHash.header s = packHdr0 0 2 3 i d 0 (hiMaskOf [x, y]))
    (l0 : s.getMem (s.getReg .x17) = nodeLo0 x) (l1 : s.getMem (s.getReg .x17 + 8) = nodeLo1 x)
    (r0 : s.getMem (s.getReg .x18) = nodeLo0 y) (r1 : s.getMem (s.getReg .x18 + 8) = nodeLo1 y) :
    TopHash.packet (TopHash.pairWords s) = wireCircuit 1 le_rfl 2 3 0 i d 0 [x, y] := by
  unfold TopHash.packet wireCircuit
  apply congrArg (mkQuery 1 le_rfl)
  funext k
  match k with
  | 0 => exact head
  | 1 => exact tree
  | 2 => exact l0
  | 3 => exact l1
  | 4 => exact r0
  | 5 => exact r1
  | k+6 =>
    change 0 = nodesPayloadWord [x, y] (k+6-2)
    rw [nodesPayloadWord, List.getElem?_eq_none (by simp; omega)]

theorem hiMask_two (x y : Node) : hiMaskOf [x, y] = nodeHiBit x + nodeHiBit y * 2 := by
  simp [hiMaskOf, List.zipIdx]

theorem hiMask_merkle (a b : BitVec 256) : hiMaskOf [merkleNodeOf a, merkleNodeOf b] = 0 := by
  rw [hiMask_two, nodeHiBit_merkle, nodeHiBit_merkle]

theorem pair_packet {s : MachineState} {i d : Nat} {a b : BitVec 256}
    (tree : s.getMem 0x2008 = 0) (head : TopHash.header s = packHdr0 0 2 3 i d 0 0)
    (l0 : s.getMem (s.getReg .x17) = a.extractLsb' 0 64)
    (l1 : s.getMem (s.getReg .x17 + 8) = TopHash.high a)
    (r0 : s.getMem (s.getReg .x18) = b.extractLsb' 0 64)
    (r1 : s.getMem (s.getReg .x18 + 8) = TopHash.high b) :
    TopHash.packet (TopHash.pairWords s) =
      wireCircuit 1 le_rfl 2 3 0 i d 0 [merkleNodeOf a, merkleNodeOf b] := by
  have hm := hiMask_merkle a b
  have la := lo0_merkle a
  have ha := lo1_merkle a
  have lb := lo0_merkle b
  have hb := lo1_merkle b
  generalize merkleNodeOf a = x at hm la ha ⊢
  generalize merkleNodeOf b = y at hm lb hb ⊢
  exact pair_packet_nodes tree (by rw [hm]; exact head) (l0.trans la.symm) (l1.trans ha.symm)
    (r0.trans lb.symm) (r1.trans hb.symm)

theorem pair_query (j : Nat) (x y : Node) :
    Top.joinQuery j x y = wireCircuit 1 le_rfl 2 3 0 (j - 2 ^ Nat.log2 j) (8 - Nat.log2 j) 0 [x, y] :=
  rfl

#print axioms header_tip
#print axioms header_join
#print axioms tip_packet
#print axioms nodeHiBit_merkle
#print axioms pair_packet

end Alias29.U2752.Top.Packets
