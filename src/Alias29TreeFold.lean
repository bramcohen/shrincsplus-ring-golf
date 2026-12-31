import Alias29TreeChain
import Alias29TreeCoefRun
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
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

abbrev rfHeadS.res : Result := eval% ((symRun {} rfHead 0x1000#64 8).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem rfHeadS : (symRun {} rfHead 0x1000#64 8) = some rfHeadS.res := Eq.refl (some rfHeadS.res)
#print axioms rfHeadS
abbrev rfSelS.res : Result := eval% ((symRun {} rfSel 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem rfSelS : (symRun {} rfSel 0x1000#64 4) = some rfSelS.res := Eq.refl (some rfSelS.res)
#print axioms rfSelS
abbrev rfIniS.res : Result := eval% ((symRun {} rfIni 0x1000#64 8).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem rfIniS : (symRun {} rfIni 0x1000#64 8) = some rfIniS.res := Eq.refl (some rfIniS.res)
#print axioms rfIniS
abbrev rfPairS.res : Result := eval% ((symRun { noAlias := true } rfPair 0x1000#64 20).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem rfPairS : (symRun { noAlias := true } rfPair 0x1000#64 20) = some rfPairS.res := Eq.refl (some rfPairS.res)
#print axioms rfPairS
abbrev rfBeqS.res : Result := eval% ((symRun {} rfBeq 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem rfBeqS : (symRun {} rfBeq 0x1000#64 4) = some rfBeqS.res := Eq.refl (some rfBeqS.res)
#print axioms rfBeqS
abbrev rfSetS.res : Result := eval% ((symRun {} rfSet 0x1000#64 30).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem rfSetS : (symRun {} rfSet 0x1000#64 30) = some rfSetS.res := Eq.refl (some rfSetS.res)
#print axioms rfSetS
abbrev rfPreS.res : Result := eval% ((symRun {} rfPre 0x1000#64 10).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem rfPreS : (symRun {} rfPre 0x1000#64 10) = some rfPreS.res := Eq.refl (some rfPreS.res)
#print axioms rfPreS
abbrev rfPostS.res : Result := eval% ((symRun {} rfPost 0x1000#64 16).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem rfPostS : (symRun {} rfPost 0x1000#64 16) = some rfPostS.res := Eq.refl (some rfPostS.res)
#print axioms rfPostS
abbrev rfAddS.res : Result := eval% ((symRun {} rfAdd 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem rfAddS : (symRun {} rfAdd 0x1000#64 4) = some rfAddS.res := Eq.refl (some rfAddS.res)
#print axioms rfAddS
abbrev rfEndS.res : Result := eval% ((symRun {} rfEnd 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem rfEndS : (symRun {} rfEnd 0x1000#64 4) = some rfEndS.res := Eq.refl (some rfEndS.res)
#print axioms rfEndS
abbrev rfFinS.res : Result := eval% ((symRun {} rfFin 0x1000#64 6).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem rfFinS : (symRun {} rfFin 0x1000#64 6) = some rfFinS.res := Eq.refl (some rfFinS.res)
#print axioms rfFinS
def fbBody : List (BitVec 32) := CODE_fold_buf.take 6
abbrev fbS.res : Result := eval% ((symRun {} fbBody 0x1000#64 10).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem fbS : (symRun {} fbBody 0x1000#64 10) = some fbS.res := Eq.refl (some fbS.res)
#print axioms fbS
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
