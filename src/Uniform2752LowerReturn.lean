import Uniform2752LowerCall
import StepsVerificationPaths

/-! Statement and proofs; built by the lead before landing.

The return side of the lower-tree search, and the layer as a whole: rows 8 and 10 of the table in docs/SignerImage2752.md section 7.
The image and every address, cycle bound, frame and clobber set are parameters; no layout is chosen.

* `LowerReturned l cr heap retPc fr clob u v r`: the state `v` after the return code that starts at the state `u` where the search returned
  (modelled on `Ring.Returned`, `Ring.Restored`, `Ring.Selected`): `pc = retPc`, registers outside `clob` and memory outside `fr` equal to those of `u`,
  and the result word `x10` (0 on a miss; 1 on a hit, with the pair at the heap and the digits of the accepted word in memory, as in `MsUPost`).
* `LowerReturnSpec image ret0 retPc cyc fr clob`: from `MsUPost` (the postcondition of `MsUSpec` at the search entry state `s`) with `u.pc = ret0`,
  a run of at most `cyc` cycles to `LowerReturned`.
* `lower_layer`: `LowerCallSpec`, `MsUSpec` and `LowerReturnSpec` give, from `LowerEntry`, one `SimRun` of the search program with fuel
  `n + search + cycR` (`n` the steps of the call), whose postcondition has the search's `MsUPost`, `LowerReturned`, and the union of the three frames and
  clobber sets (`frC ++ searchFrame ++ frR`, `clobC ++ callerClob ++ clobR`, by `lowerMe_app` and `lowerRp_app`). The glue `link` is explicit:
  the return address that the search sees in `x1` is `ret0`.
* `ThreeLayers`: statement only. Three such runs, for `l = 0, 1, 2`, chain when each exit state satisfies `LowerEntry` of the next layer
  (`glue`, a named hypothesis); a miss at a layer and three hits are the outcomes (`missExit`, `wonExit`, named hypotheses); the conclusion is the shape
  of `Contracts.second` (Alias29Attempt 68-73): a `SimRun` of the tree program (`cascade` of the three layer programs) with a result predicate, which is
  `TreeResult` (Alias29Attempt 52) with `β := Status`, a miss of layer `l` giving a miss status and three hits the win.

Which fields of `Contracts.second` this would supply: its `SimRun Sign.image u (tree i x a) treeFuel` postcondition `TreeCost c ∧ TreeResult ..`, for the
three searches and the returns between them. What remains outside it: the labels of the path opening (`hs_path`, `hs_pad`, `hs_again`, `ht_open3`:
rows 9), the padding, the layer loop's own control (row 10 beyond the chaining here), the packing `pack_sig` (row 11), and the glue and exit
hypotheses themselves. -/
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

theorem lowerRp_app {a b : List Reg} {s t u : MachineState} (h1 : RegsPreserved a s t) (h2 : RegsPreserved b t u) :
    RegsPreserved (a ++ b) s u :=
  fun r hr => (h2 r (fun h => hr (List.mem_append_right _ h))).trans (h1 r (fun h => hr (List.mem_append_left _ h)))

theorem lowerMe_app {a b : List (Nat × Nat)} {s t u : MachineState} (h1 : MemEqOutside a s t) (h2 : MemEqOutside b t u) :
    MemEqOutside (a ++ b) s u :=
  fun z hz => (h2 z (fun rng hr => hz rng (List.mem_append_right _ hr))).trans
    (h1 z (fun rng hr => hz rng (List.mem_append_left _ hr)))

/-- The memory that the search leaves free, as in `MsUPost`. -/
def searchFrame (s : MachineState) (l : Nat) (heap : Word) : List (Nat × Nat) :=
  uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk s 192]

/-- **The returned state**: after the return code from `u`, where the search returned. -/
structure LowerReturned (l cr : Nat) (heap retPc : Word) (fr : List (Nat × Nat)) (clob : List Reg)
    (u v : MachineState) (r : Option ((VT × VT) × BitVec 256)) : Prop where
  pcRet : v.pc = retPc
  regs : RegsPreserved clob u v
  mem : MemEqOutside fr u v
  result : match r with
    | none => v.getReg .x10 = 0#64
    | some (p, a) => v.getReg .x10 = 1#64 ∧ PairAt v heap (htShape l) p ∧
        WDigs v ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))

/-- **The return**: from the postcondition of the search (at the search entry state `s`), with `u.pc = ret0`, a run of at most `cyc` cycles to `LowerReturned`. -/
def LowerReturnSpec (image : Image) (ret0 retPc : Word) (cyc : Nat) (fr : List (Nat × Nat)) (clob : List Reg) : Prop :=
  ∀ (s u : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word)
    (r : Option ((VT × VT) × BitVec 256)) (cst : ExecCost),
    MsUPre s l tree tr lf cr nds m tab heap → MsUPost s l tree heap u r cr cst → u.pc = ret0 →
    ∃ (v : MachineState) (n k : Nat), k ≤ cyc ∧ Steps image u n k v ∧ LowerReturned l cr heap retPc fr clob u v r

/-- **One layer**: the call, the search, the return. -/
theorem lower_layer {pc0 : Word} {ab k0 cycC cycR : Nat} {frC frR : List (Nat × Nat)} {clobC clobR : List Reg}
    {ret0 retPc : Word}
    (call : LowerCallSpec Sign.image pc0 ab k0 cycC frC clobC) (ms : MsUSpec)
    (ret : LowerReturnSpec Sign.image ret0 retPc cycR frR clobR)
    (link : ∀ (t : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word),
      MsUPre t l tree tr lf cr nds m tab heap → t.getReg .x1 &&& ~~~1#64 = ret0)
    {s : MachineState} {l tree tr lf cr : Nat} {nds : List Node} {m tab heap : Word}
    (h : LowerEntry pc0 ab k0 s l tree tr lf cr nds m tab heap) :
    ∃ (t : MachineState) (n k : Nat), k ≤ cycC ∧
      SimRun Sign.image s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
        (n + (msCyc l + PC * mTop l + (mTop l + (htShape l).hard)) + cycR)
        (fun v r _ => ∃ (u : MachineState) (c' : ExecCost), MsUPost t l tree heap u r cr c' ∧
          LowerReturned l cr heap retPc frR clobR u v r ∧
          RegsPreserved (clobC ++ (callerClob ++ clobR)) s v ∧
          MemEqOutside (frC ++ (searchFrame t l heap ++ frR)) s v) := by
  obtain ⟨t, n, k, hk, hs, hrC, hmC, hpre, hrun⟩ := lower_search call ms h
  refine ⟨t, n, k, hk, ?_⟩
  have h1 := SimRun.steps_then hs hrun
  refine SimRun.then_steps_var h1 (M := cycR) ?_
  intro u r c hP _
  obtain ⟨c', hpost, _, _⟩ := hP
  have hret0 : Ret t u callerClob (searchFrame t l heap) := hpost.1
  obtain ⟨hpcu, hregsS, hmemS⟩ := hret0
  have hpc : u.pc = ret0 := by
    rw [hpcu]
    exact link t l tree tr lf cr nds m tab heap hpre
  obtain ⟨v, nr, kr, hkr, hsr, hret⟩ := ret t u l tree tr lf cr nds m tab heap r c' hpre hpost hpc
  refine ⟨nr, kr, v, le_trans (Steps.le_cycles hsr) hkr, hsr, u, c', hpost, hret, ?_, ?_⟩
  · exact lowerRp_app hrC (lowerRp_app hregsS hret.regs)
  · exact lowerMe_app hmC (lowerMe_app hmemS hret.mem)

/-! ### Three layers -/

/-- The tree program as the three layer programs in sequence: a layer that finds nothing ends the tree with a miss at that layer; three finds give a win. -/
def cascade {β : Type} (prog : Nat → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))) (missB : Nat → β) (wonB : β) : OracleComp HashSpec β :=
  prog 0 >>= fun r0 => match r0 with
    | none => pure (missB 0)
    | some _ => prog 1 >>= fun r1 => match r1 with
      | none => pure (missB 1)
      | some _ => prog 2 >>= fun r2 => match r2 with
        | none => pure (missB 2)
        | some _ => pure wonB

/-- **Three layers** (statement only, unproved: a `Prop` that nothing uses yet). `E l s`: `s` is an entry state of layer `l` (some `LowerEntry`).
`Out l s v r`: `v` is the exit state of the layer run from `s`, with the layer's result `r` (a miss or a hit). Hypotheses, all named:
* `runs`: from an entry state of layer `l < 3`, the layer program `prog l` has a `SimRun` with `Out l s` as result (what `lower_layer` gives);
* `glue`: the exit state of a hit at layer `l < 2` is an entry state of layer `l + 1`;
* `missExit`: the exit of a miss at layer `l` gives the miss outcome `missB l`;
* `wonExit`: three hits in a row give the win `wonB`.
Conclusion: from an entry state of layer 0, the cascade of the three programs has a `SimRun` whose result predicate `Result` holds, in the three
outcomes (`Result v (missB l)` for the three layers, `Result v wonB`). With `β := Status`, `Result := TreeResult P q s n k i x pack` (Alias29Attempt 52). -/
def ThreeLayers {β : Type} (Result : MachineState → β → Prop)
    (prog : Nat → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))) (missB : Nat → β) (wonB : β)
    (E : Nat → MachineState → Prop)
    (Out : Nat → MachineState → MachineState → Option ((VT × VT) × BitVec 256) → Prop) : Prop :=
  (∀ l, l < 3 → ∀ s, E l s → ∃ m, SimRun Sign.image s (prog l) m (fun v r _ => Out l s v r)) →
  (∀ l, l < 2 → ∀ s v r, E l s → Out l s v (some r) → E (l + 1) v) →
  (∀ l, l < 3 → ∀ s v, E l s → Out l s v none → Result v (missB l)) →
  (∀ s₀ v₀ v₁ v₂ r₀ r₁ r₂, E 0 s₀ → Out 0 s₀ v₀ (some r₀) → Out 1 v₀ v₁ (some r₁) → Out 2 v₁ v₂ (some r₂) → Result v₂ wonB) →
  ∀ s₀, E 0 s₀ → ∃ m, SimRun Sign.image s₀ (cascade prog missB wonB) m (fun v b _ => Result v b)

#print axioms lowerRp_app
#print axioms lowerMe_app
#print axioms lower_layer

end Alias29.Images.FieldTree.Sr
