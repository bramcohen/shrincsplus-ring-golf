import Alias29SrShared
import Alias29Cycles
/- Adapted from 2756 Match search routines. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Tree (htHeight htDeep)
open Startup
def mTop (l : Nat) := [898520,1064219,1328199,1,722181].getD l 1
def mNonce (t : Nat) := Alias29.Cycles.nonce t
def mBitTip (t : Nat) := if t = 4 then 7 else 0
def mBit (t d : Nat) := (Alias29.Cycles.bits.getD t []).getD (d-1) 0
def mCap (t d : Nat) := (Alias29.Cycles.profiles.getD t []).getD (d-1) 1
abbrev KIND_H_HT := 2
abbrev KIND_BGS_NODE := 5
abbrev KIND_BGS_MERKLE := 6
def bgsWord1 (pos bkt owner : Nat) : Nat :=
  (pos % 2 ^ 40) + (bkt % 2 ^ 8) * 2 ^ 40 + (owner % 2 ^ 16) * 2 ^ 48
def wireBgsMerkle (pos height nodeIdx : Nat) (left right : Node) : Query :=
  wireCircuit 1 (by decide) KIND_BGS_MERKLE 0 (bgsWord1 pos 0 0) nodeIdx height 0 [left, right]
/-- Shape of a tree of kind `t` with `nd` deep nonce nodes. The node has depth `d` and index `i`, and deep nonce nodes lie `m` levels below it; shallow
ones lie `m - 1` levels below and follow the deep ones. Two nonce nodes never match, so a nonce node's sibling is sent whole. -/
def shape (t nd : Nat) : Nat → Nat → Nat → Tr
  | 0, _, _ => .tip (mNonce t)
  | m + 1, d, i =>
    if m = 0 ∧ nd ≤ 2 * i then .tip (mNonce t)
    else .join (if m = 0 ∨ m = 1 ∧ nd ≤ 4 * i then mBitTip t else mBit t (d + 1)) (if d = 0 then mTop t else mCap t d)
      (shape t nd m (d + 1) (2 * i)) (shape t nd m (d + 1) (2 * i + 1))
def wireHN (layer tree idx height nonce : Nat) (l r : Node) : Query := wireCircuit 1 (by decide) KIND_H_HT layer tree idx height nonce [l, r]
def wireRootN (pos owner nonce : Nat) (l r : Node) : Query := wireCircuit 1 (by decide) KIND_BGS_NODE 0 (bgsWord1 pos 0 owner) nonce 0 0 [l, r]
def ftsCtx (pos : Nat) (tops : List (Node × Node)) : Ctx where
  ask k i n a b := if k = 0 then wireRootN pos i n a b else wireBgsMerkle pos (k - 1) i a b
  lv _ i := tops.getD i 0
def ftsShape (uLog : Nat) : Tr := shape 4 (2 ^ uLog) uLog 0 0
/-- Node `i` at height `k` below the nonce nodes: a deep leaf at height 0, a shallow one at height 1. -/
def leafAtIdx (l k i : Nat) : Nat := if k = 0 then i else htDeep l + (i - htDeep l / 2)
def htCtx (l tree : Nat) (nds : List Node) : Ctx where
  ask k i n a b := wireHN l tree i (k - 1) n a b
  lv k i := (nds.getD (leafAtIdx l (k - 1) (2 * i)) 0, nds.getD (leafAtIdx l (k - 1) (2 * i + 1)) 0)
def htShape (l : Nat) : Tr := shape l (htDeep l / 2) (htHeight l - 1) 0 0
def msWords : List Word := [
256,10,0,1,0,0,0,0,
902272,368064,7668,63,5995520,9,1878917632,5995520,
2091712,70704,1473,255,5989376,11,1610351104,5997568,
2286400,46368,966,511,5981184,12,1341653504,6013952,
2718016,19392,404,127,6063104,10,1072693760,6079488,
3029824,9648,201,63,6095872,9,803209728,6112256,
3303232,5376,112,31,6128640,8,532677120,6145024,
3426112,4416,92,31,6145024,8,260047360,6177792,
4495168,240,10,0,6241280,3,18446744073692774912,6243328,
0,0,0,0,0,0,0,0,
496,9,0,1,0,0,0,0,
841792,398304,8298,63,5995520,9,2147357184,5995520,
2140480,73632,1534,255,5989376,11,1878790656,5997568,
2349376,47520,990,511,5981184,12,1610093056,6013952,
2792512,19824,413,127,6063104,10,1341133312,6079488,
3110464,9888,206,63,6095872,9,1071649280,6112256,
3386944,5568,116,31,6128640,8,801116672,6145024,
3657280,3456,72,15,6161408,7,528486912,6177792,
3767872,3024,63,15,6177792,7,251662848,6210560,
5205568,216,9,0,6272000,3,18446744073676001792,6275840,
256,10,0,1,0,0,0,0,
743872,447264,9318,63,5995520,9,1878925824,5995520,
2092480,110112,2294,511,5981184,12,1610359296,5997568,
2515264,57264,1193,511,5997568,12,1341661696,6030336,
3085888,21600,450,127,6079488,10,1072701952,6095872,
3445312,10368,216,63,6112256,9,803217920,6128640,
3740224,5760,120,31,6145024,8,532685312,6161408,
3869248,4752,99,31,6161408,8,260055552,6194176,
5024320,240,10,0,6257664,3,18446744073692783104,6259712,
0,0,0,0,0,0,0,0,
206,12,0,0,0,0,0,0,
948832,344784,7183,524287,18446744073707159552,22,1878929920,18446744073707159552,
2041504,71616,1492,255,14376960,11,1610363392,14385152,
2405920,26064,543,127,14393344,10,1341665792,14401536,
2612512,13152,274,63,14409728,9,1072706048,14417920,
2827552,6432,134,15,14430208,7,803222016,14434304,
2885920,5520,115,15,14434304,7,532689408,14442496,
2904352,5376,112,15,14442496,7,260059648,14458880,
4206880,288,12,0,14489600,3,18446744073692787200,14490848,
0,0,0,0,0,0,0,0,
16,422,127,1,0,0,0,0,
981856,328272,6839,63,5995520,9,536741376,5995520,
1917664,94320,1965,511,5981184,12,268174848,5997568,
2251360,52608,1096,511,5997568,12,18446744073709028864,6030336,
2931040,10128,422,127,6079488,10,1280,6095872,
0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0,
32,422,127,1,0,0,0,0,
981856,328272,6839,63,5995520,9,805176832,5995520,
1917664,94320,1965,511,5981184,12,536610304,5997568,
2251360,52608,1096,511,5997568,12,267912704,6030336,
2931040,10128,157,15,6093824,7,18446744073708504576,6095872,
2931040,10128,422,127,6067200,10,1280,6099968,
0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0,
64,422,127,1,0,0,0,0,
981856,328272,6839,63,5995520,9,1073612288,5995520,
1917664,94320,1965,511,5981184,12,805045760,5997568,
2251360,52608,1096,511,5997568,12,536348160,6030336,
2931040,10128,157,15,6093824,7,267388416,6095872,
2931040,10128,76,15,6095872,7,18446744073707456000,6099968,
2931040,10128,422,127,6042624,10,1280,6108160,
0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0,
0,0,0,0,0,0,0,0]
/-- `n` free bytes of stack above the memory of the search. -/
def StackMS (s : MachineState) (n : Nat) : Prop :=
  (s.getReg .x2).toNat % 8 = 0 ∧ MS_TAB_END + n ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat ≤ MEMORY_BYTES
theorem StackMS.ok {s : MachineState} {n : Nat} (h : StackMS s n) : StackOK s n := ⟨h.1, by have := h.2.1; simp only [MS_TAB_END] at this; omega, h.2.2⟩

/-- Search table `k` at `a`: layers 0 to 3, then the few-time top with `2 ^ k` owners (`k` = 4, 5, 6). -/
def MsTabAt (s : MachineState) (a : Word) (k : Nat) : Prop := ∀ i < 80, s.getMem (a + BitVec.ofNat 64 (8 * i)) = msWords.getD (80 * k + i) 0
/-! ### A chosen tree in memory -/

/-- The chosen tree `x` has the shape `t`, its nonces are in range, and all values are Merkle nodes. -/
def Fit : Tr → VT → Prop
  | .tip r, .low v n => InMerkle v ∧ n < r
  | .join _ _ a b, .up v x y => InMerkle v ∧ Fit a x ∧ Fit b y
  | _, _ => False
/-- The same for the two children of the root. -/
def FitPair : Tr → VT × VT → Prop
  | .join _ _ a b, p => Fit a p.1 ∧ Fit b p.2
  | _, _ => False

def VTAt (s : MachineState) (heap : Word) : VT → Nat → Prop
  | .low v n, i => NodeAt s (heap + BitVec.ofNat 64 (32 * i)) v ∧ s.getMem (heap + BitVec.ofNat 64 (32 * i + 24)) = BitVec.ofNat 64 n
  | .up v x y, i => NodeAt s (heap + BitVec.ofNat 64 (32 * i)) v ∧ VTAt s heap x (2 * i) ∧ VTAt s heap y (2 * i + 1)
structure PairAt (s : MachineState) (heap : Word) (t : Tr) (p : VT × VT) : Prop where
  fit : FitPair t p
  left : VTAt s heap p.1 2
  right : VTAt s heap p.2 3

/-! ### The search -/

/-- First nonce node of tree `k`. -/
def tip0 (k : Nat) : Nat := if k < 4 then 2 ^ (htHeight k - 2) + htDeep k / 4 else 2 ^ k
theorem tip0_tab : ∀ k < 7, msWords.getD (80 * k) 0 = BitVec.ofNat 64 (tip0 k) := by decide +kernel
def msCyc (k : Nat) := [78818400,96467182,94139314,66095278,48910041,56643737,69079641].getD k 0
def PC : Nat := 100

/-- The trees that are searched: hash context, shape, height, number of the table, second word of the hash blocks. -/
inductive MsCase : Ctx → Tr → Nat → Nat → Nat → Prop
  | ht (l tree : Nat) (nds : List Node) (hl : l < 4) (ht : tree < 2 ^ 64) : MsCase (htCtx l tree nds) (htShape l) (htHeight l) l tree
  | fts (pos : Nat) (tops : List (Node × Node)) (u : Nat) (h4 : 4 ≤ u) (h6 : u ≤ 6) (hp : pos < 2 ^ 40) : MsCase (ftsCtx pos tops) (ftsShape u) u u pos

/-- The two inputs of the nonce node `i` of the heap, for a tree of height `H`. -/
def msLv (c : Ctx) (H i : Nat) : Node × Node := c.lv (H - Nat.log2 i) (i - 2 ^ Nat.log2 i)

/-- `ms_search` for the table without offers, the top tree (table 3): a0 = table, a1 = heap, a2 = second word of the hash blocks. On the other tables the
program starts the joint search: see `MsUSpec` and `MsUFSpec` (2,760: the few-time top offers too). -/
def MsSpec3 (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (c : Ctx) (t : Tr) (H k w : Nat) (tab heap : Word), s.pc = pc → MsCase c t H k w → k = 3 →
    MsTabAt s tab k → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 k ≤ MS_STATE →
    (∀ i, tip0 k ≤ i → i < 2 * tip0 k → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv c H i).1 ∧ NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv c H i).2) →
    StackMS s 144 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 w →
    SimRun image s (searchP c t H) (msCyc k + t.hard) (fun u r cst =>
      Ret s u callerClob [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 k), (MS_STATE, MS_TAB_END), stk s 144] ∧ Cost cst (msCyc k) t.hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap t p)

end Alias29.Images.FieldTree.Sr

