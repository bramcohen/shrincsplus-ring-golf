import Uniform2752LowerLayer4
import Uniform2752TreeCostArith

/-! Statement and proofs; built by the lead before landing.

The layer of `Uniform2752LowerLayer4` with its cost kept (landed modules untouched).

**Naming fact.** `Alias29.Images.candidate` has `sizes.signature = 2755` and `Loop.Sig = Bytes 2755`; the `2754` in `P2754`, `contracts_2754`, `sign_2754` is the ring line, not the signature size. `sign_2754` is a theorem about the 2,755-byte submission.

**What is stated.** `lower_layer_cost` has the hypotheses of `lower_layer4` (`LowerCallSpec3`, `MsUSpec`, `LowerReturnSpec4`, `LowerEntry`) and the same run `SimRun ... (n + (msCyc l + PC * mTop l + (mTop l + (htShape l).hard)) + cycR)`, with the postcondition of
`lower_layer4` and, for the layer's cost `c`:
* `c = call.add (c'.add ret)`, where `c'` is the cost of the search (`MsUPost t l tree heap u r cr c'`, so `Cost c' (msCyc l + PC * mTop l) (mTop l + (htShape l).hard)`), `call = ⟨n, k, 0, 0⟩` is the call run (`call.blocks = 0`, `call.calls = 0`, `call.cycles ≤ cycC`) and `ret` the return run (`ret.blocks = 0`, `ret.calls = 0`, `ret.cycles ≤ cycR`);
* `LayerCost (Bl l) (Yl l + cycC + cycR) c`, by `layerCost_of_search` (for `c'`), `layerCost_add` (the return run) and `layerCost_add'` (the call run).
No new primed `LowerCallSpec` / `LowerReturnSpec` is needed: `LowerCallSpec3` already concludes `Steps image s n k t` with `k ≤ cycC`, and `LowerReturnSpec4` concludes `Steps image u n k v` with `k ≤ cycR`; a `Steps` record is the cost `⟨steps, cycles, 0, 0⟩` (`SimRun.steps_then`, `SimRun.then_steps_var`), so the call and the return have no blocks and no calls by construction.

`blocks_sum_eq : Bl 0 + Bl 1 + Bl 2 = 3716978` restates `blocks_sum` as an equality (`3716978 ≤ 5798309`, leaving `2081331` blocks for the code around the searches).

**The slot (instance premise).** `ht_tree` saves its own `ra` at `F + 0` (`treeSave`, `trP_spec`) and enters the search with `x2 = F`, so the search's stack range `[F - 192, F)` ends where the slot begins. The instance of `lower_layer_cost` (through `safe_slot`, inside `LowerCallSpec3`) therefore needs the premise `0xdd3000 ≤ F` besides `x2 t ≤ F`; `trP_spec` gives only `0x200000 ≤ F`, so the premise is added at the instance (the stack lies at `16736256` and below).

**Joint satisfiability.** The premises are those of `lower_layer4`, satisfiable by the stub described in `Uniform2752LowerLayer3` (`ld ra; jalr`). The cost conclusion adds only the bookkeeping `c = call.add (c'.add ret)` with the cycle bounds `cycC`, `cycR` the specs already give. -/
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

theorem blocks_sum_eq : Bl 0 + Bl 1 + Bl 2 = 3716978 := by
  unfold Bl
  decide +kernel

/-- **One layer with its cost**: the call run, the search, the return run. -/
theorem lower_layer_cost {pc0 : Word} {ab k0 cycC cycR : Nat} {frC frR : List (Nat × Nat)} {clobC clobR : List Reg}
    {ret0 : Word} {sa : SavedAt} {Saved : MachineState → Word}
    (call : LowerCallSpec3 Sign.image pc0 ab k0 cycC frC clobC ret0 sa Saved) (ms : MsUSpec)
    (ret : LowerReturnSpec4 Sign.image pc0 ab k0 ret0 cycR frR clobR sa Saved)
    {s : MachineState} {l tree tr lf cr : Nat} {nds : List Node} {m tab heap : Word}
    (h : LowerEntry pc0 ab k0 s l tree tr lf cr nds m tab heap) :
    ∃ (t : MachineState) (n k : Nat), k ≤ cycC ∧
      SimRun Sign.image s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
        (n + (msCyc l + PC * mTop l + (mTop l + (htShape l).hard)) + cycR)
        (fun v r c => ∃ (u : MachineState) (c' cl rt : ExecCost), MsUPost t l tree heap u r cr c' ∧
          LowerReturned l cr heap (Saved s &&& ~~~1#64) frR clobR u v r ∧
          RegsPreserved (clobC ++ (callerClob ++ clobR)) s v ∧
          MemEqOutside (frC ++ (searchFrame t l heap ++ frR)) s v ∧
          cl.blocks = 0 ∧ cl.calls = 0 ∧ cl.cycles ≤ cycC ∧
          rt.blocks = 0 ∧ rt.calls = 0 ∧ rt.cycles ≤ cycR ∧
          c = cl.add (c'.add rt) ∧ LayerCost (Bl l) (Yl l + cycC + cycR) c) := by
  obtain ⟨t, n, k, hk, hs, hrC, hmC, hpre, hx1, hold, hsafe⟩ := call s l tree tr lf cr nds m tab heap h
  have hrun := msU_of_pre ms hpre
  have h1 := SimRun.steps_then hs hrun
  refine ⟨t, n, k, hk, ?_⟩
  refine SimRun.then_steps_var h1 (M := cycR) ?_
  intro u r c hP _
  obtain ⟨c', hpost, _, hc⟩ := hP
  have hret0 : Ret t u callerClob (searchFrame t l heap) := hpost.1
  have hpcu : u.pc = t.getReg .x1 &&& ~~~1#64 := hret0.1
  have hregsS : RegsPreserved callerClob t u := hret0.2.1
  have hmemS : MemEqOutside (searchFrame t l heap) t u := hret0.2.2
  have hpc : u.pc = ret0 := by
    rw [hpcu]
    exact hx1
  have hu : sa.Holds u (Saved s) := SavedAt.keep hsafe hret0 hold
  obtain ⟨v, nr, kr, _, _, hkr, hsr, hretv⟩ := ret s t u l tree tr lf cr nds m tab heap r c' h hpre hpost hpc hu
  have hkrc : kr ≤ cycR := hkr
  have hrp : RegsPreserved (clobC ++ (callerClob ++ clobR)) s v := lowerRp_app hrC (lowerRp_app hregsS hretv.regs)
  have hme : MemEqOutside (frC ++ (searchFrame t l heap ++ frR)) s v := lowerMe_app hmC (lowerMe_app hmemS hretv.mem)
  obtain ⟨q1, q2, q3⟩ := hpost.2.1
  have hc' : LayerCost (Bl l) (Yl l) c' := by
    unfold LayerCost Bl Yl
    exact ⟨by omega, by omega, q1⟩
  have h2 : LayerCost (Bl l) (Yl l + cycR) (c'.add (⟨nr, kr, 0, 0⟩ : ExecCost)) :=
    layerCost_add hc' (d := (⟨nr, kr, 0, 0⟩ : ExecCost)) ⟨rfl, rfl⟩ hkrc
  have h3 : LayerCost (Bl l) (Yl l + cycR + cycC) ((⟨n, k, 0, 0⟩ : ExecCost).add (c'.add (⟨nr, kr, 0, 0⟩ : ExecCost))) :=
    layerCost_add' h2 (d := (⟨n, k, 0, 0⟩ : ExecCost)) ⟨rfl, rfl⟩ hk
  have e2 : Yl l + cycR + cycC = Yl l + cycC + cycR := by omega
  rw [e2] at h3
  have e : c.add (⟨nr, kr, 0, 0⟩ : ExecCost) = (⟨n, k, 0, 0⟩ : ExecCost).add (c'.add (⟨nr, kr, 0, 0⟩ : ExecCost)) := by
    rw [hc, ExecCost.add_assoc]
  refine ⟨nr, kr, v, le_trans (Steps.le_cycles hsr) hkr, hsr, u, c', ⟨n, k, 0, 0⟩, ⟨nr, kr, 0, 0⟩, hpost, hretv, hrp, hme,
    rfl, rfl, hk, rfl, rfl, hkrc, e, ?_⟩
  rw [e]
  exact h3

#print axioms blocks_sum_eq
#print axioms lower_layer_cost

end Alias29.Images.FieldTree.Sr
