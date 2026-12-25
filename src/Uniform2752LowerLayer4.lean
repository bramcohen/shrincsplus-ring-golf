import Uniform2752LowerLayer3

/-! Statement and proofs; built by the lead before landing.

Two restatements from the read of `Uniform2752LowerLayer3` (landed, untouched).

**(1) Bit 0 of the return pc.** `LowerReturned.pcRet` asks `v.pc = retPc` exactly, and a `jalr` return gives `Saved s0 &&& ~~~1#64`; nothing makes the saved value even. This module states the target with the bit cleared:
`LowerReturnSpec4` concludes `LowerReturned l cr heap (Saved s0 &&& ~~~1#64) fr clob u v r`, and `lower_layer4` has `retPc := Saved s &&& ~~~1#64`. No premise is added, so the statement is true of every saved value, odd or even.
At the real call the saved value is the `ra` of a `jal` (an instruction address, even), so `Saved s0 &&& ~~~1 = Saved s0` there; the two forms agree and the cleared form is the one that needs no argument.

**Safe against all of the search's frame.** `searchFrame t l heap = uMem ++ [(heap + 64, heap + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk t 192]`, with `uMem = [(0x1000, 0x1060), (0x1260, 0x1310), (ADDR_UB, ADDR_UB + 0xb8)]`
(`ADDR_UB = 0x4900`, `MS_STATE = 0x110000`, `MS_TAB_END = 0xdd3000`) and `stk t 192 = [x2 - 192, x2)`. `safe_slot`: a slot at `sv` with `0xdd3000 ≤ sv < 2^64`, `x2 t ≤ sv` (`x2` of the search entry state `t`) and the heap bound of `MsUPre`
(`heap + 128 * tip0 l ≤ MS_STATE`) is outside all five ranges: `uMem` ends at `0x49b8`, the heap tail at `MS_STATE`, the table range at `0xdd3000`, the stack range at `x2 t`.
The check at the instance is the premise `x2 t ≤ sv`: the saved `ra` of `ht_tree` lies in `[F, F + 112)`; if the search is entered with `x2 t = F + 112` then `stk t 192` covers it and the slot is NOT safe, so the instance needs `x2 t ≤ F + 96`
(the search entered with a stack pointer at or below the slot), which the decode of the call site must show.

**(2) What the exit relations `X l` contain.** In `cascade''` a miss or a win ends with `pure` and zero further steps, so each layer's run (the `SimRun` of `runs l`) must include the epilogue, not only the search and the return of `lower_layer4`:
* on a miss at layer `l`: `ht_sign`'s miss exit (`x10 := l + 1`, the loop's layer number), restore, return to `5068`; the exit state `v` of `X l` is that state, with `pc = 5068`, so `TreeResult (.miss m)` can be read off it;
* on a hit at layer `l < 2`: the bookkeeping to the entry of layer `l + 1` (what makes `E (l + 1) v` hold: `LowerEntry` of the next layer at `v`);
* on a hit at the last layer: the exit to `5068` with `x10 = -1` and the pack facts (`pack (packEntry v) b`).
The mapping from the decode of `ht_sign` (not a Lean statement here): `missB 0 = .miss .branch`, `missB 1 = .miss .suffix`, `missB 2 = .miss .top` (codes 1, 2, 3 = the layer number at the miss exit). The outcome `.stop` (`x10 = 4`) has no producer in the tree by the same decode.

**Joint satisfiability.** `LowerReturnSpec4` has the premises of `LowerReturnSpec3` and a weaker conclusion shape (`retPc` cleared), satisfied by the same stub (`ld ra; jalr`). `safe_slot` has hypotheses that hold for a slot at or above the search's `sp`
(for example the caller's frame above the search's `x2`, at or above `0xdd3000` since the stack is at `16736256`). -/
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

/-- A slot at or above the search's `sp` and at or above the tables is outside every range of the search's frame. -/
theorem safe_slot {t : MachineState} {heap : Word} {l sv : Nat} (h1 : sv < 2 ^ 64) (h2 : 0xdd3000 ≤ sv)
    (h3 : (t.getReg .x2).toNat ≤ sv) (h4 : heap.toNat + 128 * tip0 l ≤ MS_STATE) :
    (SavedAt.slot sv).Safe (searchFrame t l heap) callerClob := by
  refine ⟨h1, ?_⟩
  intro rng hr
  have hA : ADDR_UB = 0x4900 := rfl
  have hS : MS_STATE = 0x110000 := rfl
  have hE : MS_TAB_END = 0xdd3000 := rfl
  simp only [searchFrame, uMem, stk, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> dsimp only <;> omega

/-- **The return**, with the target pc the saved value with bit 0 cleared. -/
def LowerReturnSpec4 (image : Image) (pc0 : Word) (ab k0 : Nat) (ret0 : Word) (cyc : Nat) (fr : List (Nat × Nat)) (clob : List Reg)
    (sa : SavedAt) (Saved : MachineState → Word) : Prop :=
  ∀ (s0 t u : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word)
    (r : Option ((VT × VT) × BitVec 256)) (cst : ExecCost),
    LowerEntry pc0 ab k0 s0 l tree tr lf cr nds m tab heap →
    MsUPre t l tree tr lf cr nds m tab heap → MsUPost t l tree heap u r cr cst → u.pc = ret0 → sa.Holds u (Saved s0) →
    ∃ (v : MachineState) (n k : Nat), 0 < n ∧ 0 < k ∧ k ≤ cyc ∧ Steps image u n k v ∧
      LowerReturned l cr heap (Saved s0 &&& ~~~1#64) fr clob u v r

/-- **One layer**, the return pc the saved value with bit 0 cleared. -/
theorem lower_layer4 {pc0 : Word} {ab k0 cycC cycR : Nat} {frC frR : List (Nat × Nat)} {clobC clobR : List Reg}
    {ret0 : Word} {sa : SavedAt} {Saved : MachineState → Word}
    (call : LowerCallSpec3 Sign.image pc0 ab k0 cycC frC clobC ret0 sa Saved) (ms : MsUSpec)
    (ret : LowerReturnSpec4 Sign.image pc0 ab k0 ret0 cycR frR clobR sa Saved)
    {s : MachineState} {l tree tr lf cr : Nat} {nds : List Node} {m tab heap : Word}
    (h : LowerEntry pc0 ab k0 s l tree tr lf cr nds m tab heap) :
    ∃ (t : MachineState) (n k : Nat), k ≤ cycC ∧
      SimRun Sign.image s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
        (n + (msCyc l + PC * mTop l + (mTop l + (htShape l).hard)) + cycR)
        (fun v r _ => ∃ (u : MachineState) (c' : ExecCost), MsUPost t l tree heap u r cr c' ∧
          LowerReturned l cr heap (Saved s &&& ~~~1#64) frR clobR u v r ∧
          RegsPreserved (clobC ++ (callerClob ++ clobR)) s v ∧
          MemEqOutside (frC ++ (searchFrame t l heap ++ frR)) s v) := by
  obtain ⟨t, n, k, hk, hs, hrC, hmC, hpre, hx1, hold, hsafe⟩ := call s l tree tr lf cr nds m tab heap h
  have hrun := msU_of_pre ms hpre
  have h1 := SimRun.steps_then hs hrun
  refine ⟨t, n, k, hk, ?_⟩
  refine SimRun.then_steps_var h1 (M := cycR) ?_
  intro u r c hP _
  obtain ⟨c', hpost, _, _⟩ := hP
  have hret0 : Ret t u callerClob (searchFrame t l heap) := hpost.1
  have hpcu : u.pc = t.getReg .x1 &&& ~~~1#64 := hret0.1
  have hregsS : RegsPreserved callerClob t u := hret0.2.1
  have hmemS : MemEqOutside (searchFrame t l heap) t u := hret0.2.2
  have hpc : u.pc = ret0 := by
    rw [hpcu]
    exact hx1
  have hu : sa.Holds u (Saved s) := SavedAt.keep hsafe hret0 hold
  obtain ⟨v, nr, kr, _, _, hkr, hsr, hret⟩ := ret s t u l tree tr lf cr nds m tab heap r c' h hpre hpost hpc hu
  refine ⟨nr, kr, v, le_trans (Steps.le_cycles hsr) hkr, hsr, u, c', hpost, hret, ?_, ?_⟩
  · exact lowerRp_app hrC (lowerRp_app hregsS hret.regs)
  · exact lowerMe_app hmC (lowerMe_app hmemS hret.mem)

#print axioms safe_slot
#print axioms lower_layer4

end Alias29.Images.FieldTree.Sr
