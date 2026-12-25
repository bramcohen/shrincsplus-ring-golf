import Uniform2752LowerReturn

/-! Statement and proofs; built by the lead before landing.

Repair of `Uniform2752LowerReturn`: the call and the return of a lower layer, restated so that their hypotheses are jointly satisfiable. The landed file is untouched.

**What was wrong.**
1. `lower_layer` takes `link : ∀ t, MsUPre t .. → t.x1 &&& ~1 = ret0`. `MsUPre` has no field on `x1`, so two states that differ only in `x1` both satisfy it: `link` is unsatisfiable.
2. `LowerReturnSpec image ret0 retPc cyc fr clob` is met by `retPc := ret0`, `cyc := 0` and `Steps.refl` (`v := u`, `n := 0`, `k := 0`).

**What is stated here** (the image and every address stay parameters).
* `LowerCallSpec' image pc0 ab k0 cyc fr clob ret0`: `LowerCallSpec` with one more conclusion on the exit state `t` of the call, the return register of the search: `t.getReg .x1 &&& ~~~1#64 = ret0`
  (the stub ends with the call of `ms_search`, which sets `x1` to the address after that instruction, `ret0`; `x1` is in `clob`). `lowerCall_of'` : it implies `LowerCallSpec`.
* `LowerReturnSpec' image ret0 retPc cyc fr clob`: the return code run from `u` (`u.pc = ret0`) takes at least one step (`0 < n`, `0 < k`) and at most `cyc` cycles to `LowerReturned` with the pc `retPc`,
  the pc that the caller fixes: it is not the empty run. `lowerReturn_of'` : it implies `LowerReturnSpec`.
* `lower_layer'`: `lower_layer` with `LowerCallSpec'` in place of `link`: the return address that the search sees is `ret0` because the call run gives it, the conclusion is the same.

**Joint satisfiability.** The premises of `LowerReturnSpec'` are `MsUPre s ..`, `MsUPost s .. u ..` and `u.pc = ret0`; `MsUPost` (through `Ret`) puts `u.pc = s.getReg .x1 &&& ~1`, so they hold exactly at the states `s` with `x1 &&& ~1 = ret0`
that `LowerCallSpec'` produces, and for any other `s` the premise is empty. The two specs describe the code of one stub (call: set the arguments, `jal ra, ms_search`; return: restore, `jalr`),
so a real image meets both with `ret0` the address after the `jal` and `retPc` the caller's continuation. The chain hypotheses `ChainHyps` (Uniform2752LowerChain) are generic in the entry set `E`, the exits `Exit`
and the result `Result`, and the layer runs `lower_layer'` give a state in `E (l+1)` from a hit by `LowerEntry`; the unsatisfiability found there is in how `second_of_three` instantiates them (repaired in
`Uniform2752LowerChain2`), not in `ChainHyps` itself. -/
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

/-- **The call**, with the return register of the search in the conclusion. -/
def LowerCallSpec' (image : Image) (pc0 : Word) (ab k0 cyc : Nat) (fr : List (Nat × Nat)) (clob : List Reg) (ret0 : Word) : Prop :=
  ∀ (s : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word),
    LowerEntry pc0 ab k0 s l tree tr lf cr nds m tab heap →
    ∃ (t : MachineState) (n k : Nat), k ≤ cyc ∧ Steps image s n k t ∧ RegsPreserved clob s t ∧ MemEqOutside fr s t ∧
      MsUPre t l tree tr lf cr nds m tab heap ∧ t.getReg .x1 &&& ~~~1#64 = ret0

theorem lowerCall_of' {image : Image} {pc0 : Word} {ab k0 cyc : Nat} {fr : List (Nat × Nat)} {clob : List Reg} {ret0 : Word}
    (h : LowerCallSpec' image pc0 ab k0 cyc fr clob ret0) : LowerCallSpec image pc0 ab k0 cyc fr clob := by
  intro s l tree tr lf cr nds m tab heap he
  obtain ⟨t, n, k, hk, hs, hr, hm, hp, _⟩ := h s l tree tr lf cr nds m tab heap he
  exact ⟨t, n, k, hk, hs, hr, hm, hp⟩

/-- **The return**: at least one step, at most `cyc` cycles, to the pc `retPc`. -/
def LowerReturnSpec' (image : Image) (ret0 retPc : Word) (cyc : Nat) (fr : List (Nat × Nat)) (clob : List Reg) : Prop :=
  ∀ (s u : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word)
    (r : Option ((VT × VT) × BitVec 256)) (cst : ExecCost),
    MsUPre s l tree tr lf cr nds m tab heap → MsUPost s l tree heap u r cr cst → u.pc = ret0 →
    ∃ (v : MachineState) (n k : Nat), 0 < n ∧ 0 < k ∧ k ≤ cyc ∧ Steps image u n k v ∧
      LowerReturned l cr heap retPc fr clob u v r

theorem lowerReturn_of' {image : Image} {ret0 retPc : Word} {cyc : Nat} {fr : List (Nat × Nat)} {clob : List Reg}
    (h : LowerReturnSpec' image ret0 retPc cyc fr clob) : LowerReturnSpec image ret0 retPc cyc fr clob := by
  intro s u l tree tr lf cr nds m tab heap r cst hpre hpost hpc
  obtain ⟨v, n, k, _, _, hk, hs, hr⟩ := h s u l tree tr lf cr nds m tab heap r cst hpre hpost hpc
  exact ⟨v, n, k, hk, hs, hr⟩

/-- **One layer**, the call, the search, the return, without the unsatisfiable `link`. -/
theorem lower_layer' {pc0 : Word} {ab k0 cycC cycR : Nat} {frC frR : List (Nat × Nat)} {clobC clobR : List Reg}
    {ret0 retPc : Word}
    (call : LowerCallSpec' Sign.image pc0 ab k0 cycC frC clobC ret0) (ms : MsUSpec)
    (ret : LowerReturnSpec' Sign.image ret0 retPc cycR frR clobR)
    {s : MachineState} {l tree tr lf cr : Nat} {nds : List Node} {m tab heap : Word}
    (h : LowerEntry pc0 ab k0 s l tree tr lf cr nds m tab heap) :
    ∃ (t : MachineState) (n k : Nat), k ≤ cycC ∧
      SimRun Sign.image s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
        (n + (msCyc l + PC * mTop l + (mTop l + (htShape l).hard)) + cycR)
        (fun v r _ => ∃ (u : MachineState) (c' : ExecCost), MsUPost t l tree heap u r cr c' ∧
          LowerReturned l cr heap retPc frR clobR u v r ∧
          RegsPreserved (clobC ++ (callerClob ++ clobR)) s v ∧
          MemEqOutside (frC ++ (searchFrame t l heap ++ frR)) s v) := by
  obtain ⟨t, n, k, hk, hs, hrC, hmC, hpre, hx1⟩ := call s l tree tr lf cr nds m tab heap h
  have hrun := msU_of_pre ms hpre
  have h1 := SimRun.steps_then hs hrun
  refine ⟨t, n, k, hk, ?_⟩
  refine SimRun.then_steps_var h1 (M := cycR) ?_
  intro u r c hP _
  obtain ⟨c', hpost, _, _⟩ := hP
  have hret0 : Ret t u callerClob (searchFrame t l heap) := hpost.1
  obtain ⟨hpcu, hregsS, hmemS⟩ := hret0
  have hpc : u.pc = ret0 := by
    rw [hpcu]
    exact hx1
  obtain ⟨v, nr, kr, _, _, hkr, hsr, hret⟩ := ret t u l tree tr lf cr nds m tab heap r c' hpre hpost hpc
  refine ⟨nr, kr, v, le_trans (Steps.le_cycles hsr) hkr, hsr, u, c', hpost, hret, ?_, ?_⟩
  · exact lowerRp_app hrC (lowerRp_app hregsS hret.regs)
  · exact lowerMe_app hmC (lowerMe_app hmemS hret.mem)

#print axioms lowerCall_of'
#print axioms lowerReturn_of'
#print axioms lower_layer'

end Alias29.Images.FieldTree.Sr
