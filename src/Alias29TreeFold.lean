import Alias29SymIrAbbrev
import Alias29TreeChain
import Alias29TreeCoefRun
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.SymIr
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)
abbrev KIND_F_HT : Nat := 0
def CODE_run_fold := unpack 32 79 Sections.CODE_run_fold
def CODE_fold_buf := unpack 32 7 Sections.CODE_fold_buf
def htL : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def htW : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def foldA (l : Nat) : Nat := htL l - 3
/-- Number of folded pairs: 9 or 10. -/
def foldM (l : Nat) : Nat := (foldA l + 1) / 2
def wireF (layer tree leaf chain step : Nat) (nd : Node) : Query :=
  wireCircuit 1 (by decide) KIND_F_HT layer tree leaf chain step [nd]
def htChainM (l tree lf ch : Nat) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | st, steps + 1, nd => do
      let ans ← hQuery (wireF l tree lf ch st nd)
      htChainM l tree lf ch (st + 1) steps (chainNodeOf ans)
theorem chainIdeal_eq_htChainM (layer tree leaf ch : Nat) :
    ∀ steps start nd, chainIdeal KIND_F_HT layer leaf ch tree false start steps nd = htChainM layer tree leaf ch start steps nd := by
  intro steps
  induction steps with
  | zero => intro start nd; rfl
  | succ k ih =>
    intro start nd
    simp only [chainIdeal, htChainM, wireF]
    congr 1; funext ans
    simp [ih]
/-- The pair that the step from height `st` of absorbing chain `c` hashes (staggered cyclic offsets `0, 3, 6` mod `foldM l`). -/
def foldIx (l c st : Nat) : Nat := (3 * (c - foldA l) + (htW l - 2 - st)) % foldM l
/-- Pair `p` of the ends `es`; a missing end is 0. -/
def pairOf (es : List Node) (p : Nat) : Node × Node := (es.getD (2 * p) 0, es.getD (2 * p + 1) 0)

/-- Step of an absorbing chain: `wireF` with two more nodes in the same block. -/
def wireFold (l tree lf c st : Nat) (x : Node) (t : Node × Node) : Query := wireCircuit 1 (by decide) KIND_F_HT l tree lf c st [x, t.1, t.2]
def foldChainM (l tree lf c : Nat) (es : List Node) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, x => pure x
  | st, n + 1, x => do
      let ans ← hQuery (wireFold l tree lf c st x (pairOf es (foldIx l c st)))
      foldChainM l tree lf c es (st + 1) n (chainNodeOf ans)
theorem hiMaskOf_lt_pow (nodes : List Node) : hiMaskOf nodes < 2 ^ nodes.length := by
  have aux : ∀ (l : List Node) (base acc : Nat),
      acc < 2 ^ base →
      (l.zipIdx base).foldl (fun a (nd, i) => a + nodeHiBit nd * 2 ^ i) acc < 2 ^ (base + l.length) := by
    intro l
    induction l with
    | nil => intro base acc hacc; simpa using hacc
    | cons x xs ih =>
      intro base acc hacc
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
      have hb : nodeHiBit x < 2 := nodeHiBit_lt2 x
      have hmul : nodeHiBit x * 2 ^ base ≤ 2 ^ base := by
        rcases (show nodeHiBit x = 0 ∨ nodeHiBit x = 1 by omega) with h | h <;> simp [h]
      have hstep : acc + nodeHiBit x * 2 ^ base < 2 ^ (base + 1) := by rw [pow_succ]; omega
      have := ih (base + 1) (acc + nodeHiBit x * 2 ^ base) hstep
      rwa [show base + 1 + xs.length = base + (xs.length + 1) by omega] at this
  unfold hiMaskOf
  simpa using aux nodes 0 0 (by decide)

theorem hiMaskOf_bit (nodes : List Node) {i : Nat} (hi : i < nodes.length) :
    (hiMaskOf nodes / 2 ^ i) % 2 = nodeHiBit nodes[i] := by
  have aux : ∀ (l : List Node) (base acc : Nat),
      acc < 2 ^ base →
      ∀ (j : Nat) (hj : j < l.length),
        ((l.zipIdx base).foldl (fun a (nd, idx) => a + nodeHiBit nd * 2 ^ idx) acc / 2 ^ (base + j)) % 2
          = nodeHiBit l[j] := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hj; cases hj
    | cons x xs ih =>
      intro base acc hacc j hj
      simp only [List.zipIdx_cons, List.foldl_cons]
      have hb : nodeHiBit x * 2 ^ base ≤ 2 ^ base := by unfold nodeHiBit; split <;> simp
      have hstep : acc + nodeHiBit x * 2 ^ base < 2 ^ (base + 1) := by rw [pow_succ]; omega
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        have htail : ∀ (ys : List Node) (b a : Nat),
            ∃ q, (ys.zipIdx b).foldl (fun r (nd, idx) => r + nodeHiBit nd * 2 ^ idx) a = a + q * 2 ^ b := by
          intro ys
          induction ys with
          | nil => intro b a; exact ⟨0, by simp⟩
          | cons y ys' ihy =>
            intro b a
            simp only [List.zipIdx_cons, List.foldl_cons]
            obtain ⟨q, hq⟩ := ihy (b + 1) (a + nodeHiBit y * 2 ^ b)
            refine ⟨nodeHiBit y + 2 * q, ?_⟩
            rw [hq, pow_succ]; ring
        obtain ⟨q, hq⟩ := htail xs (base + 1) (acc + nodeHiBit x * 2 ^ base)
        rw [hq, pow_succ]
        have hcomb : acc + nodeHiBit x * 2 ^ base + q * (2 ^ base * 2) =
            acc + (nodeHiBit x + 2 * q) * 2 ^ base := by ring
        rw [hcomb, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ base),
            Nat.div_eq_of_lt hacc, Nat.zero_add, Nat.add_mul_mod_self_left]
        unfold nodeHiBit; split <;> decide
      | succ j' =>
        simp only [List.getElem_cons_succ]
        rw [show base + (j' + 1) = (base + 1) + j' by omega]
        exact ih (base + 1) (acc + nodeHiBit x * 2 ^ base) hstep j' (Nat.lt_of_succ_lt_succ hj)
  unfold hiMaskOf
  simpa using aux nodes 0 0 (by norm_num) i hi
/-- `run_fold` at `b`, with `fold_go` behind it (word 79), which jumps to `run_chain` at `rc`. -/
structure FoldAt (image : Image) (b rc : Word) : Prop where
  fold : CodeAt image b CODE_run_fold
  go : ∃ w off, CodeAt image (b + 0x13c#64) [w] ∧ decodeInstruction w = some (.base (.JAL .x0 off)) ∧ b + 0x13c#64 + signExtend21 off = rc
  chain : CodeAt image rc CODE_run_chain

/-! ### Memory -/

/-- Pair block `p`. -/
def pairA (p : Nat) : Nat := 0x3600 + 72 * p

/-- Ends of the ordinary chains, as the first absorbing chain takes them. `es.getD 19 0 = 0` is the missing end of layers 1 and 3. -/
structure EndsIn (s : MachineState) (l : Nat) (es : List Node) : Prop where
  mem : ∀ i < 2 * foldM l, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)
  hi : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf es)

/-- The pair blocks, without the words that every step writes (`pairA p + 8`, `+ 24`, `+ 32`). -/
def PairBlk (s : MachineState) (l tree : Nat) (es : List Node) : Prop := ∀ p < foldM l,
  s.getMem (BitVec.ofNat 64 (pairA p)) = BitVec.ofNat 64 ((nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2) * 2 ^ 41) ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 16)) = BitVec.ofNat 64 tree ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 40)) = nodeLo0 (pairOf es p).1 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 48)) = nodeLo1 (pairOf es p).1 ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 56)) = nodeLo0 (pairOf es p).2 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 64)) = nodeLo1 (pairOf es p).2

/-! ### Statements -/

/-- Arguments of `run_chain` and `run_fold`. -/
structure ChainArgs (s : MachineState) (l tree lf c st n : Nat) (x : Node) : Prop where
  node : NodeRegs s .x10 .x11 .x12 x
  hdr : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0
  tree : s.getReg .x14 = BitVec.ofNat 64 tree
  st : s.getReg .x15 = BitVec.ofNat 64 st
  n : s.getReg .x16 = BitVec.ofNat 64 n
  z : s.getReg .x17 = 0#64

/-- `fold_go`: one jump. -/
def FoldGo (image : Image) (b rc : Word) : Prop :=
  ∀ s : MachineState, s.pc = b + 0x13c#64 → ∃ t, Steps image s 1 1 t ∧ t.pc = rc ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a

/-- `run_fold` at an ordinary chain. -/
def RunFoldLow (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node), s.pc = b → l < 4 → c < foldA l → st + n < 128 → ChainArgs s l tree lf c st n x →
    SimRun image s (htChainM l tree lf c st n x) (32 + 19 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ Ret s t leafClob [(0x1000, 0x1060)] ∧ Cost k (32 + 21 * n) n

/-- Cycles of `run_fold` before and after the loop: the first absorbing chain copies 9 or 10 pairs. -/
def foldC (l c : Nat) : Nat := if c = foldA l then 220 else 44

/-- `run_fold` at an absorbing chain. -/
def RunFoldHigh (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node), s.pc = b → l < 4 → foldA l ≤ c → c < htL l → st + n ≤ htW l - 1 → es.length = foldA l →
    ChainArgs s l tree lf c st n x → (if c = foldA l then EndsIn s l es else PairBlk s l tree es) →
    SimRun image s (foldChainM l tree lf c es st n x) (foldC l c + 23 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (foldC l c + 25 * n) n

/-- `fold_buf`: address of the leaf hash block, and the top bits of the absorbing ends. -/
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

abbrev rfHeadS.res : Result :=
  let e0 := (bR (eR .x13) (eC 28))
  let e1 := (bR (eR .x13) (eC 12))
  let e2 := (bN e1 (eC 1))
  let e3 := (bA e2 (eC 18))
  ⟨⟨{ RegFile.init with r5 := e0, r6 := e2, r7 := e3 }, [], []⟩, (.ite .ltu e0 e3 (eC 0x113c) (eC 0x1014)), .branch, 5, 5⟩
theorem rfHeadS : (symRun {} rfHead 0x1000#64 8) = some rfHeadS.res := by rfl
abbrev rfSelS.res : Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (eR .x5) (eR .x7) (eC 0x105c) (eC 0x1004)), .branch, 1, 1⟩
theorem rfSelS : (symRun {} rfSel 0x1000#64 4) = some rfSelS.res := by rfl
abbrev rfIniS.res : Result :=
  ⟨⟨{ RegFile.init with r7 := (eC 0x3600), r28 := (eC 0x1000), r29 := (bA (eR .x6) (eC 9)), r30 := (eR .x24) }, [], []⟩, (eC 0x1014), .endOfCode, 5, 5⟩
theorem rfIniS : (symRun {} rfIni 0x1000#64 8) = some rfIniS.res := by rfl
abbrev rfPairS.res : Result :=
  let e0 := (bA (eR .x29) (eC 0xffffffffffffffff))
  let e1 := (bA (eR .x28) (eC 0x628))
  let e2 := (.ld e1)
  ⟨⟨{ RegFile.init with r7 := (bA (eR .x7) (eC 72)), r28 := (bA (eR .x28) (eC 32)), r29 := e0, r30 := (bR (eR .x30) (eC 2)), r31 := e2 }, [((mA .x7 64), e2), ((mA .x7 56), (.ld (bA (eR .x28) (eC 0x620)))), ((mA .x7 48), (.ld (bA (eR .x28) (eC 0x618)))), ((mA .x7 40), (.ld (bA (eR .x28) (eC 0x610)))), ((mA .x7 16), (eR .x14)), ((mA .x7 0), (bL (bN (eR .x30) (eC 3)) (eC 41)))], [.valid (mA .x7 64) 8, .ne (mA .x28 0x628) (mA .x7 0), .ne (mA .x28 0x628) (mA .x7 16), .ne (mA .x28 0x628) (mA .x7 40), .ne (mA .x28 0x628) (mA .x7 48), .ne (mA .x28 0x628) (mA .x7 56), .valid (mA .x28 0x628) 8, .valid (mA .x7 56) 8, .ne (mA .x28 0x620) (mA .x7 0), .ne (mA .x28 0x620) (mA .x7 16), .ne (mA .x28 0x620) (mA .x7 40), .ne (mA .x28 0x620) (mA .x7 48), .valid (mA .x28 0x620) 8, .valid (mA .x7 48) 8, .ne (mA .x28 0x618) (mA .x7 0), .ne (mA .x28 0x618) (mA .x7 16), .ne (mA .x28 0x618) (mA .x7 40), .valid (mA .x28 0x618) 8, .valid (mA .x7 40) 8, .ne (mA .x28 0x610) (mA .x7 0), .ne (mA .x28 0x610) (mA .x7 16), .valid (mA .x28 0x610) 8, .valid (mA .x7 16) 8, .valid (mA .x7 0) 8]⟩, (.ite .ne e0 (eC 0) (eC 0x1000) (eC 0x1044)), .branch, 17, 17⟩
theorem rfPairS : (symRun { noAlias := true } rfPair 0x1000#64 20) = some rfPairS.res := by rfl
abbrev rfBeqS.res : Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .eq (eR .x16) (eC 0) (eC 0x10c8) (eC 0x1004)), .branch, 1, 1⟩
theorem rfBeqS : (symRun {} rfBeq 0x1000#64 4) = some rfBeqS.res := by rfl
abbrev rfSetS.res : Result :=
  let e0 := (bL (eR .x5) (eC 1))
  let e1 := (bA e0 (eR .x5))
  let e2 := (bA e1 (eC 34))
  let e3 := (bS e2 (eR .x15))
  let e4 := (bA (eR .x6) (eC 9))
  let e5 := (bE e3 e4)
  ⟨⟨{ RegFile.init with r5 := (eC 0), r7 := (eC 0x200000000), r10 := (bA (bM e5 (eC 72)) (eC 0x3608)), r11 := (eC 64), r12 := (eC 0x1040), r13 := (bO (eR .x13) (bL (eR .x15) (eC 33))), r14 := (eC 131), r15 := (bM e4 (eC 72)), r17 := (eC 0x3608), r28 := (eR .x10), r29 := (eR .x11), r30 := (eR .x12), r31 := e5 }, [], []⟩, (eC 0x105c), .endOfCode, 23, 32⟩
theorem rfSetS : (symRun {} rfSet 0x1000#64 30) = some rfSetS.res := by rfl
abbrev rfPreS.res : Result :=
  let e0 := (bA (eR .x10) (eC 0xfffffffffffffff8))
  let e1 := (.ld e0)
  let e2 := (bL (eR .x30) (eC 40))
  let e3 := (bO e1 e2)
  let e4 := (bO e3 (eR .x13))
  ⟨⟨{ RegFile.init with r6 := e4, r31 := e2 }, [((mA .x10 24), (eR .x29)), ((mA .x10 16), (eR .x28)), ((mA .x10 0), e4)], [.valid (mA .x10 24) 8, .valid (mA .x10 16) 8, .valid (mA .x10 0) 8, .valid (mA .x10 0xfffffffffffffff8) 8]⟩, (eC 0x101c), .endOfCode, 7, 7⟩
theorem rfPreS : (symRun {} rfPre 0x1000#64 10) = some rfPreS.res := by rfl
abbrev rfPostS.res : Result :=
  let e0 := (bA (eR .x12) (eC 16))
  let e1 := (.ld e0)
  let e2 := (bE e1 (eR .x14))
  let e3 := (bL e2 (eC 57))
  ⟨⟨{ RegFile.init with r6 := e3, r13 := (bA (eR .x13) (eR .x7)), r16 := (bA (eR .x16) (eC 0xffffffffffffffff)), r28 := (.ld (eR .x12)), r29 := (bO (bR (bL (.ld (bA (eR .x12) (eC 8))) (eC 7)) (eC 7)) e3), r30 := (bR e2 (eC 7)) }, [], [.valid (mA .x12 16) 8, .valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (.ite .ne (eR .x10) (eR .x17) (eC 0x1034) (eC 0x1030)), .branch, 12, 15⟩
theorem rfPostS : (symRun {} rfPost 0x1000#64 16) = some rfPostS.res := by rfl
abbrev rfAddS.res : Result :=
  ⟨⟨{ RegFile.init with r10 := (bA (eR .x10) (eR .x15)) }, [], []⟩, (eC 0x1004), .endOfCode, 1, 1⟩
theorem rfAddS : (symRun {} rfAdd 0x1000#64 4) = some rfAddS.res := by rfl
abbrev rfEndS.res : Result :=
  ⟨⟨{ RegFile.init with r10 := (bA (eR .x10) (eC 0xffffffffffffffb8)) }, [], []⟩, (.ite .ne (eR .x16) (eC 0) (eC 0xfac) (eC 0x1008)), .branch, 2, 2⟩
theorem rfEndS : (symRun {} rfEnd 0x1000#64 4) = some rfEndS.res := by rfl
abbrev rfFinS.res : Result :=
  ⟨⟨{ RegFile.init with r10 := (eR .x28), r11 := (eR .x29), r12 := (eR .x30) }, [], []⟩, (eC 0x100c), .endOfCode, 3, 3⟩
theorem rfFinS : (symRun {} rfFin 0x1000#64 6) = some rfFinS.res := by rfl
def fbBody : List (BitVec 32) := CODE_fold_buf.take 6
abbrev fbS.res : Result :=
  let e0 := (bL (eR .x10) (eC 4))
  let e1 := (bA (eR .x10) (eC 0xfffffffffffffffd))
  ⟨⟨{ RegFile.init with r5 := (bA e0 (eC 0x1000)), r6 := e1, r10 := (bA e0 (eC 0x15d0)), r24 := (bR (eR .x24) e1) }, [], []⟩, (eC 0x1018), .endOfCode, 6, 6⟩
theorem fbS : (symRun {} fbBody 0x1000#64 10) = some fbS.res := by rfl
/-! ### `fold_go`, `fold_buf` -/

theorem foldGo_of {image : Image} {b rc : Word} (h : FoldAt image b rc) : FoldGo image b rc := by
  intro s hpc
  obtain ⟨w, off, hc, hd, hrc⟩ := h.go
  have hf : fetch image s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (by rw [hpc]; simp), hd]
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := rfl
  refine ⟨_, Steps.of_eq (Steps.step hf hs (Steps.refl _)) rfl rfl, ?_, fun r => MachineState.getReg_setPC .., fun a => MachineState.getMem_setPC ..⟩
  change s.pc + signExtend21 off = rc
  rw [hpc, hrc]

theorem foldBuf_of {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_buf) : FoldBuf image b := by
  intro s L hpc h7 h22 h10
  have hst := symRun_reloc fbS (by rfl) (show CodeAt image b fbBody by simpa [fbBody] using CodeAt.sub hc 0 6 (by decide)) s hpc (by simp [Result.obligs, fbS.res, Oblig.all])
  set u := fbS.res.st.toState s (fbS.res.pc.eval s + (b - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu, SymState.toState_pc, fbS.res, E.eval]; exact bv_reloc_eq b _ _ rfl
  have hreg : RegsPreserved [.x5, .x6, .x10, .x24] s u := SymState.regsPreserved rfl s _
  refine ⟨_, Steps.of_eq (hst.trans (Steps.of_ret hc 6 rfl u hupc)) rfl rfl, ?_, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbS.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> decide
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbS.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> rfl
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hreg .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hreg r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

theorem foNat (l : Nat) (hl : l < 4) : (htL l = 21 ∧ foldA l = 18 ∧ foldM l = 9 ∧ htW l = 54 ∧ l % 2 = 0) ∨ (htL l = 22 ∧ foldA l = 19 ∧ foldM l = 10 ∧ htW l = 43 ∧ l % 2 = 1) := by
  interval_cases l <;> decide

#print axioms foldBuf_of

end Alias29.Images.FieldTree
