import Alias29Query

/-! The packet constructors and query sequence used by the tree routines,
independent of the instruction tables. The original names are retained. -/

namespace Alias29.Images.FieldTree
open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795.Wire

abbrev Node := BitVec 129
def nodeLo0 (x : Node) : BitVec 64 := x.extractLsb' 0 64
def nodeLo1 (x : Node) : BitVec 64 := x.extractLsb' 64 64
def nodeHiBit (x : Node) : Nat := if x.getLsbD 128 then 1 else 0

abbrev TAG_PRF : Nat := 1
def packHdr0 (tag kind layer idx1 idx2 step hiMask : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (
    (tag % 256) +
    (kind % 16) * 2 ^ 8 +
    (layer % 16) * 2 ^ 12 +
    (idx1 % 4096) * 2 ^ 16 +
    (idx2 % 32) * 2 ^ 28 +
    (step % 128) * 2 ^ 33 +
    (hiMask % 2 ^ 24) * 2 ^ 40)
def wirePrf (isBgs : Bool) (layer word1 idx1 idx2 : Nat) (skSeed : BitVec 128) : Query :=
  mkQuery 1 (by decide) fun w =>
    if w = 0 then packHdr0 TAG_PRF (if isBgs then 1 else 0) layer idx1 idx2 0 0
    else if w = 1 then BitVec.ofNat 64 word1
    else if w = 2 then skSeed.extractLsb' 0 64
    else if w = 3 then skSeed.extractLsb' 64 64
    else 0
def wirePrfHt (layer tree grp call : Nat) (skSeed : BitVec 128) : Query :=
  wirePrf false layer tree grp call skSeed
def seqM {α : Type} (f : Nat → OracleComp HashSpec α) : Nat → Nat → OracleComp HashSpec (List α)
  | 0, _ => pure []
  | n + 1, i => do
      let a ← f i
      let as ← seqM f n (i + 1)
      pure (a :: as)

abbrev TAG_CIRCUIT : Nat := 0
def hiMaskOf (nodes : List Node) : Nat :=
  (nodes.zipIdx).foldl (fun acc (nd, i) => acc + nodeHiBit nd * 2 ^ i) 0
def nodesPayloadWord (nodes : List Node) (j : Nat) : BitVec 64 :=
  match nodes[j / 2]? with
  | none => 0
  | some nd => if j % 2 = 0 then nodeLo0 nd else nodeLo1 nd
def wireCircuit (blocks : Nat) (hb : 1 ≤ blocks)
    (kind layer word1 idx1 idx2 step : Nat) (nodes : List Node) : Query :=
  mkQuery blocks hb fun w =>
    if w = 0 then packHdr0 TAG_CIRCUIT kind layer idx1 idx2 step (hiMaskOf nodes)
    else if w = 1 then BitVec.ofNat 64 word1
    else nodesPayloadWord nodes (w - 2)

end Alias29.Images.FieldTree
