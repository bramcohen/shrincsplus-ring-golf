import Alias29TreeChain
import Alias29TreeCoefRun
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
abbrev KIND_F_HT : Nat := 0
def CODE_run_fold := unpack 32 79 Sections.CODE_run_fold
def CODE_fold_buf := unpack 32 7 Sections.CODE_fold_buf
def htL : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def htW : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def foldA (l : Nat) : Nat := htL l - 3
def foldM (l : Nat) : Nat := (foldA l + 1) / 2
def wireF (layer tree leaf chain step : Nat) (nd : Node) : Query :=
 wireCircuit 1 (by decide) KIND_F_HT layer tree leaf chain step [nd]
def htChainM (l tree lf ch : Nat) : Nat → Nat → Node → OracleComp HashSpec Node
 | _, 0, nd => pure nd
 | st, steps + 1, nd => do
     let ans ← hQuery (wireF l tree lf ch st nd)
     htChainM l tree lf ch (st + 1) steps (chainNodeOf ans)
def foldIx (l c st : Nat) : Nat := (3 * (c - foldA l) + (htW l - 2 - st)) % foldM l
def pairOf (es : List Node) (p : Nat) : Node × Node := (es.getD (2 * p) 0, es.getD (2 * p + 1) 0)
def wireFold (l tree lf c st : Nat) (x : Node) (t : Node × Node) : Query := wireCircuit 1 (by decide) KIND_F_HT l tree lf c st [x, t.1, t.2]
def foldChainM (l tree lf c : Nat) (es : List Node) : Nat → Nat → Node → OracleComp HashSpec Node
 | _, 0, x => pure x
 | st, n + 1, x => do
     let ans ← hQuery (wireFold l tree lf c st x (pairOf es (foldIx l c st)))
     foldChainM l tree lf c es (st + 1) n (chainNodeOf ans)
def pairA (p : Nat) : Nat := 0x3600 + 72 * p
structure EndsIn (s : MachineState) (l : Nat) (es : List Node) : Prop where
 mem : ∀ i < 2 * foldM l, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)
 hi : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf es)
def PairBlk (s : MachineState) (l tree : Nat) (es : List Node) : Prop := ∀ p < foldM l,
 s.getMem (BitVec.ofNat 64 (pairA p)) = BitVec.ofNat 64 ((nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2) * 2 ^ 41) ∧
 s.getMem (BitVec.ofNat 64 (pairA p + 16)) = BitVec.ofNat 64 tree ∧
 s.getMem (BitVec.ofNat 64 (pairA p + 40)) = nodeLo0 (pairOf es p).1 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 48)) = nodeLo1 (pairOf es p).1 ∧
 s.getMem (BitVec.ofNat 64 (pairA p + 56)) = nodeLo0 (pairOf es p).2 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 64)) = nodeLo1 (pairOf es p).2
structure ChainArgs (s : MachineState) (l tree lf c st n : Nat) (x : Node) : Prop where
 node : NodeRegs s .x10 .x11 .x12 x
 hdr : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0
 tree : s.getReg .x14 = BitVec.ofNat 64 tree
 st : s.getReg .x15 = BitVec.ofNat 64 st
 n : s.getReg .x16 = BitVec.ofNat 64 n
 z : s.getReg .x17 = 0#64
def RunFoldLow (image : Image) (b : Word) : Prop :=
 ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node), s.pc = b → l < 4 → c < foldA l → st + n < 128 → ChainArgs s l tree lf c st n x →
   SimRun image s (htChainM l tree lf c st n x) (32 + 19 * n) fun t y k =>
    NodeRegs t .x10 .x11 .x12 y ∧ Ret s t leafClob [(0x1000, 0x1060)] ∧ Cost k (32 + 21 * n) n
def foldC (l c : Nat) : Nat := if c = foldA l then 220 else 44
def RunFoldHigh (image : Image) (b : Word) : Prop :=
 ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node), s.pc = b → l < 4 → foldA l ≤ c → c < htL l → st + n ≤ htW l - 1 → es.length = foldA l →
   ChainArgs s l tree lf c st n x → (if c = foldA l then EndsIn s l es else PairBlk s l tree es) →
   SimRun image s (foldChainM l tree lf c es st n x) (foldC l c + 23 * n) fun t y k =>
    NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (foldC l c + 25 * n) n
def FoldBuf (image : Image) (b : Word) : Prop :=
 ∀ (s : MachineState) (L : Nat), s.pc = b → 3 ≤ L → L ≤ 22 → s.getReg .x10 = BitVec.ofNat 64 L →
   ∃ t, Steps image s 7 7 t ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * L) ∧ t.getReg .x24 = s.getReg .x24 >>> (L - 3) ∧
     t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x10, .x24] s t ∧ ∀ a, t.getMem a = s.getMem a
def rfHead : List (BitVec 32) := CODE_run_fold.take 5
def rfSel : List (BitVec 32) := (CODE_run_fold.drop 5).take 1
def rfIni : List (BitVec 32) := (CODE_run_fold.drop 6).take 5
def rfPair : List (BitVec 32) := (CODE_run_fold.drop 11).take 17
def rfBeq : List (BitVec 32) := (CODE_run_fold.drop 28).take 1
def rfSet : List (BitVec 32) := (CODE_run_fold.drop 29).take 23
def rfPre : List (BitVec 32) := (CODE_run_fold.drop 52).take 7
def rfPost : List (BitVec 32) := (CODE_run_fold.drop 60).take 12
def rfAdd : List (BitVec 32) := (CODE_run_fold.drop 72).take 1
def rfEnd : List (BitVec 32) := (CODE_run_fold.drop 73).take 2
def rfFin : List (BitVec 32) := (CODE_run_fold.drop 75).take 3
shrincs_block rfHeadS := symRun {} rfHead 0x1000#64 8
shrincs_block rfSelS := symRun {} rfSel 0x1000#64 4
shrincs_block rfIniS := symRun {} rfIni 0x1000#64 8
shrincs_block rfPairS := symRun { noAlias := true } rfPair 0x1000#64 20
shrincs_block rfBeqS := symRun {} rfBeq 0x1000#64 4
shrincs_block rfSetS := symRun {} rfSet 0x1000#64 30
shrincs_block rfPreS := symRun {} rfPre 0x1000#64 10
shrincs_block rfPostS := symRun {} rfPost 0x1000#64 16
shrincs_block rfAddS := symRun {} rfAdd 0x1000#64 4
shrincs_block rfEndS := symRun {} rfEnd 0x1000#64 4
shrincs_block rfFinS := symRun {} rfFin 0x1000#64 6
def fbBody : List (BitVec 32) := CODE_fold_buf.take 6
shrincs_block fbS := symRun {} fbBody 0x1000#64 10
end Alias29.Images.FieldTree
