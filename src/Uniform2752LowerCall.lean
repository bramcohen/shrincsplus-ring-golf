import Alias29JointContract

/-! Statement and proofs; built by the lead before landing.

The caller side of the lower-tree search: the entry state of the call for layer `l`, the run from it to the search entry, and its composition with
`MsUSpec`. Modelled on `Ring.Origin` (Alias29RingOrigin), `Ring.Call` and `Ring.Entered` (Alias29RingInvoke) and `Ring.searchWith` (Alias29RingJoint).
The image and every address are parameters: no layout is chosen.

* `MsUPre s l tree tr lf cr nds m tab heap`: exactly the premises of `MsUSpec` on the start state `s` (one field each, in the order of `MsUSpec`);
  `msU_of_pre : MsUSpec → MsUPre .. → MsURun ..` applies `MsUSpec` to them. `MsURun` is the conclusion of `MsUSpec` (a `SimRun` of `fullUP` with `MsUPost`).
* `LowerEntry pc0 ab k0 s l tree tr lf cr nds m tab heap`: the state at the first instruction `pc0` of the call stub (the analogue of `Origin`), with
  `ArgsAt s ab ..` (the seven words `tree, tr, lf, cr, m, tab, heap` at the address `ab`, 8 bytes each, a parameter), the bounds of the leaf, the
  metadata row and counting table (`UpAt`), the table `MsTabAt`, the heap in memory with the nodes `nds` already in it, and the stack `StackMS s k0`.
* `LowerCallSpec image pc0 ab k0 cyc fr clob`: from `LowerEntry`, a run of at most `cyc` cycles to a state that satisfies `MsUPre`, with
  registers outside `clob` and memory outside `fr` unchanged. `fr` has to contain the block written by the stub (`uMem`'s `ADDR_UB` range: the
  `UBAt` words), and `clob` the registers `x1`, `x2`, `x10`, `x11`, `x12` that the stub sets.
* `lower_search`: `LowerCallSpec` and `MsUSpec` give, from `LowerEntry`, the run to the search entry and the search run from there; `lower_search_run`
  combines them into one `SimRun` from the entry state by `SimRun.steps_then`.

Which premise of `MsUSpec` each field supplies:
* `s.pc = Sign.PC_CODE_ms_search`: by the run (`LowerCallSpec`); `x10 = tab`, `x11 = heap`, `x12 = tree` and `StackMS s 192`: by the run, from `ArgsAt`
  and `StackMS s k0`.
* `l < 3`, `tree < 2 ^ 64`, `tr < 2 ^ 64`, `lf < htN (l + 1)`, `cr < htCarryT (l + 1)`: fields of `LowerEntry` (bounds of the leaf).
* `UBAt s l tr lf cr m`: written by the run (the block at `ADDR_UB`: header, tree, the two zero words, carry, row, offers, refused, state) from `ArgsAt`.
* `UpAt s l m`, `MsTabAt s tab l`, the alignments and room of `tab` and `heap`, and the heap data (`NodeAt` for the nodes `nds`): fields of
  `LowerEntry`, kept by the run (`fr` does not contain them).
* `(s.getReg .x2).toNat ≤ tab.toNat`: the stack pointer of the entry is at most `tab` (field `tabLo`) and the run only lowers it. -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp Startup
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pre (htCarryT)

open Tree (htHeight htN)
open Pre (ADDR_UB ubA UBFAt)

/-- The premises of `MsUSpec` on the start state of the search, one field each, in the order of `MsUSpec`. -/
structure MsUPre (s : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word) : Prop where
  pc : s.pc = Sign.PC_CODE_ms_search
  layer : l < 3
  treeLt : tree < 2 ^ 64
  trLt : tr < 2 ^ 64
  lfLt : lf < htN (l + 1)
  crLt : cr < htCarryT (l + 1)
  ub : UBAt s l tr lf cr m
  up : UpAt s l m
  tabAt : MsTabAt s tab l
  tabAl : tab.toNat % 8 = 0
  tabLo : (s.getReg .x2).toNat ≤ tab.toNat
  tabHi : tab.toNat + 640 ≤ MEMORY_BYTES
  heapAl : heap.toNat % 32 = 0
  heapLo : 0x5000 ≤ heap.toNat
  heapHi : heap.toNat + 128 * tip0 l ≤ MS_STATE
  nodes : ∀ i, tip0 l ≤ i → i < 2 * tip0 l →
    NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv (htCtx l tree nds) (htHeight l) i).1 ∧
      NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx l tree nds) (htHeight l) i).2
  stack : StackMS s 192
  x10 : s.getReg .x10 = tab
  x11 : s.getReg .x11 = heap
  x12 : s.getReg .x12 = BitVec.ofNat 64 tree

/-- The postcondition of `MsUSpec`, on the start state `s`. -/
def MsUPost (s : MachineState) (l tree : Nat) (heap : Word) (u : MachineState)
    (r : Option ((VT × VT) × BitVec 256)) (cr : Nat) (cst : ExecCost) : Prop :=
  Ret s u callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk s 192]) ∧
    Cost cst (msCyc l + PC * mTop l) (mTop l + (htShape l).hard) ∧
    match r with
    | none => u.getReg .x10 = 0#64
    | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape l) p ∧ WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))

/-- The conclusion of `MsUSpec`: the search run from `s`. -/
def MsURun (s : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (heap : Word) : Prop :=
  SimRun Sign.image s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
    (msCyc l + PC * mTop l + (mTop l + (htShape l).hard)) (fun u r cst => MsUPost s l tree heap u r cr cst)

/-- `MsUSpec` applied to its premises. -/
theorem msU_of_pre (ms : MsUSpec) {s : MachineState} {l tree tr lf cr : Nat} {nds : List Node} {m tab heap : Word}
    (h : MsUPre s l tree tr lf cr nds m tab heap) : MsURun s l tree tr lf cr nds heap :=
  ms s l tree tr lf cr nds m tab heap h.pc h.layer h.treeLt h.trLt h.lfLt h.crLt h.ub h.up h.tabAt h.tabAl h.tabLo h.tabHi
    h.heapAl h.heapLo h.heapHi h.nodes h.stack h.x10 h.x11 h.x12

/-- The arguments of the call in memory at `ab` (a parameter): `tree, tr, lf, cr, m, tab, heap`, one word of 8 bytes each. -/
def ArgsAt (s : MachineState) (ab : Nat) (tree tr lf cr : Nat) (m tab heap : Word) : Prop :=
  s.getMem (BitVec.ofNat 64 ab) = BitVec.ofNat 64 tree ∧ s.getMem (BitVec.ofNat 64 (ab + 8)) = BitVec.ofNat 64 tr ∧
    s.getMem (BitVec.ofNat 64 (ab + 16)) = BitVec.ofNat 64 lf ∧ s.getMem (BitVec.ofNat 64 (ab + 24)) = BitVec.ofNat 64 cr ∧
    s.getMem (BitVec.ofNat 64 (ab + 32)) = m ∧ s.getMem (BitVec.ofNat 64 (ab + 40)) = tab ∧
    s.getMem (BitVec.ofNat 64 (ab + 48)) = heap

/-- **The entry state** of the call for layer `l`: at the first instruction `pc0` of the call stub, the arguments at `ab`, the leaf's bounds, the tables,
the heap with the nodes `nds` in it, and a stack of `k0` bytes. -/
structure LowerEntry (pc0 : Word) (ab k0 : Nat) (s : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word) : Prop where
  pcOk : s.pc = pc0
  args : ArgsAt s ab tree tr lf cr m tab heap
  layer : l < 3
  treeLt : tree < 2 ^ 64
  trLt : tr < 2 ^ 64
  lfLt : lf < htN (l + 1)
  crLt : cr < htCarryT (l + 1)
  up : UpAt s l m
  tabAt : MsTabAt s tab l
  tabAl : tab.toNat % 8 = 0
  tabLo : (s.getReg .x2).toNat ≤ tab.toNat
  tabHi : tab.toNat + 640 ≤ MEMORY_BYTES
  heapAl : heap.toNat % 32 = 0
  heapLo : 0x5000 ≤ heap.toNat
  heapHi : heap.toNat + 128 * tip0 l ≤ MS_STATE
  nodes : ∀ i, tip0 l ≤ i → i < 2 * tip0 l →
    NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv (htCtx l tree nds) (htHeight l) i).1 ∧
      NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx l tree nds) (htHeight l) i).2
  stack : StackMS s k0

/-- **The call**: from `LowerEntry`, a run of at most `cyc` cycles to a state that satisfies `MsUPre` (the premises of `MsUSpec`), registers outside
`clob` and memory outside `fr` unchanged. -/
def LowerCallSpec (image : Image) (pc0 : Word) (ab k0 cyc : Nat) (fr : List (Nat × Nat)) (clob : List Reg) : Prop :=
  ∀ (s : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word),
    LowerEntry pc0 ab k0 s l tree tr lf cr nds m tab heap →
    ∃ (t : MachineState) (n k : Nat), k ≤ cyc ∧ Steps image s n k t ∧ RegsPreserved clob s t ∧ MemEqOutside fr s t ∧
      MsUPre t l tree tr lf cr nds m tab heap

/-- The call, then the search: the run to the search entry (with the frame of the call) and the search run from there. -/
theorem lower_search {image : Image} {pc0 : Word} {ab k0 cyc : Nat} {fr : List (Nat × Nat)} {clob : List Reg}
    (call : LowerCallSpec image pc0 ab k0 cyc fr clob) (ms : MsUSpec)
    {s : MachineState} {l tree tr lf cr : Nat} {nds : List Node} {m tab heap : Word}
    (h : LowerEntry pc0 ab k0 s l tree tr lf cr nds m tab heap) :
    ∃ (t : MachineState) (n k : Nat), k ≤ cyc ∧ Steps image s n k t ∧ RegsPreserved clob s t ∧ MemEqOutside fr s t ∧
      MsUPre t l tree tr lf cr nds m tab heap ∧ MsURun t l tree tr lf cr nds heap := by
  obtain ⟨t, n, k, hk, hs, hr, hm, hp⟩ := call s l tree tr lf cr nds m tab heap h
  exact ⟨t, n, k, hk, hs, hr, hm, hp, msU_of_pre ms hp⟩

/-- The same as one `SimRun` from the entry state, by `SimRun.steps_then`. -/
theorem lower_search_run {image : Image} (himg : image = Sign.image) {pc0 : Word} {ab k0 cyc : Nat} {fr : List (Nat × Nat)} {clob : List Reg}
    (call : LowerCallSpec image pc0 ab k0 cyc fr clob) (ms : MsUSpec)
    {s : MachineState} {l tree tr lf cr : Nat} {nds : List Node} {m tab heap : Word}
    (h : LowerEntry pc0 ab k0 s l tree tr lf cr nds m tab heap) :
    ∃ (t : MachineState) (n k : Nat), k ≤ cyc ∧
      SimRun Sign.image s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
        (n + (msCyc l + PC * mTop l + (mTop l + (htShape l).hard)))
        (fun u r c => ∃ c', MsUPost t l tree heap u r cr c' ∧ c'.steps ≤ msCyc l + PC * mTop l + (mTop l + (htShape l).hard) ∧
          c = (ExecCost.mk n k 0 0).add c') := by
  subst himg
  obtain ⟨t, n, k, hk, hs, _, _, _, hrun⟩ := lower_search call ms h
  exact ⟨t, n, k, hk, SimRun.steps_then hs hrun⟩

#print axioms msU_of_pre
#print axioms lower_search
#print axioms lower_search_run

end Alias29.Images.FieldTree.Sr
