import Uniform2752LowerLayer2

/-! Statement and proofs; built by the lead before landing.

Repair of the return half of `Uniform2752LowerLayer2` (`LowerReturnSpec'`). The landed files are untouched.

**What was wrong.** `LowerReturnSpec' image ret0 retPc cyc fr clob` fixes `retPc` outside the quantifiers. `MsUPre` fixes only the pc, `x2`, `x10..x12` and the memory at `UB`, `Up`, the table and the heap, and `MsUPost`
lets the search change `x1` and `stk s 192`. So for a return stub that restores `ra` from the stack (or a saved register) and ends with `jalr`, two states that differ only in the saved slot meet the premises and
return to different pcs: the spec is false for such a stub. It holds only for a direct `jal`.

**What is stated here** (the image and every address stay parameters).
* `SavedAt`: where the caller's return value lives across the call, a stack slot `slot sv` (an address) or a saved register `reg r`. `SavedAt.Holds sa t w`: `t` holds `w` there. `SavedAt.Safe sa fr clob`: the slot lies outside the ranges `fr`,
  the register is outside `clob`. `SavedAt.keep`: `Ret t u clob fr` (what `MsUPost` gives with `fr := searchFrame t l heap` and `clob := callerClob`) and `Safe` and `Holds sa t w` give `Holds sa u w`.
  The frame of the search is `uMem ++ [heap tail, (MS_STATE, MS_TAB_END), stk t 192]`: it writes `stk t 192 = [x2 - 192, x2)`, so a slot at or above `x2` is untouched (the caller's frame), a slot below `x2 - 192` is too.
* `Saved : MachineState → Word`: the saved return value as a function of the layer's ENTRY state `s0`.
* `LowerCallSpec3 image pc0 ab k0 cyc fr clob ret0 sa Saved`: `LowerCallSpec'` with two more conclusions on the exit `t` of the call: `sa.Holds t (Saved s)` and `sa.Safe (searchFrame t l heap) callerClob`
  (the slot or register is outside what the search may write). `lowerCall_of3 : LowerCallSpec3 → LowerCallSpec'`.
* `LowerReturnSpec3 image pc0 ab k0 ret0 cyc fr clob sa Saved`: quantified over the entry state `s0` (`LowerEntry`), the call exit `t` (`MsUPre`) and the search exit `u` (`MsUPost`, `u.pc = ret0`, `sa.Holds u (Saved s0)`):
  at least one step, at most `cyc` cycles, to `LowerReturned l cr heap (Saved s0) fr clob u v r`: the return pc is `retPc := Saved s0` itself. For a `jalr` stub the value is stored with bit 0 clear (a return address is an instruction address).
* `lower_layer''`: `lower_layer'` with these specs; the conclusion has `retPc := Saved s`, the same frames and clobber sets.

**Joint satisfiability.** The premises of `LowerReturnSpec3` are `LowerEntry s0`, `MsUPre t`, `MsUPost t u`, `u.pc = ret0` and `Holds u (Saved s0)`. Take a stub that saves `ra` in the slot `sv` above `x2` at entry (`Saved s0 := s0.getMem sv`
or the `ra` of `s0`), calls `ms_search` by `jal` (so `x1 &&& ~1 = ret0`), and returns by `ld ra, sv(sp); jalr`. The call run produces `t` with the slot unchanged (the stub's own pushes are outside `[sv, sv + 8)`), so `Holds t (Saved s0)` and `Safe`
(`sv >= x2` while the search frame ends at `x2`); `MsUPost` gives `u` with the slot unchanged by `keep`, so the premises hold exactly at these states, and the return run exists with `v.pc = Saved s0`. Two states differing in the slot
now differ in `Saved s0` and in the conclusion, which is what the old statement could not express.
-/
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

/-- Where the caller's return value is kept across the call. -/
inductive SavedAt where
  | slot (sv : Nat) : SavedAt
  | reg (r : Reg) : SavedAt

/-- The state holds `w` there. -/
def SavedAt.Holds : SavedAt → MachineState → Word → Prop
  | .slot sv, t, w => t.getMem (BitVec.ofNat 64 sv) = w
  | .reg r, t, w => t.getReg r = w

/-- It is outside what the frame `fr` and the clobber set `clob` allow to change. -/
def SavedAt.Safe : SavedAt → List (Nat × Nat) → List Reg → Prop
  | .slot sv, fr, _ => sv < 2 ^ 64 ∧ ∀ rng ∈ fr, sv < rng.1 ∨ rng.2 ≤ sv
  | .reg r, _, clob => r ∉ clob

/-- A return through `Ret` keeps what is held, when it is safe. -/
theorem SavedAt.keep {sa : SavedAt} {t u : MachineState} {fr : List (Nat × Nat)} {clob : List Reg} {w : Word}
    (hs : sa.Safe fr clob) (hr : Ret t u clob fr) (h : sa.Holds t w) : sa.Holds u w := by
  cases sa with
  | slot sv =>
    obtain ⟨h1, h2⟩ := hs
    refine (hr.2.2 (BitVec.ofNat 64 sv) ?_).trans h
    intro rng hrng
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
    exact h2 rng hrng
  | reg r =>
    exact (hr.2.1 r hs).trans h

/-- **The call**, with the saved return value held at its exit and out of the search's reach. -/
def LowerCallSpec3 (image : Image) (pc0 : Word) (ab k0 cyc : Nat) (fr : List (Nat × Nat)) (clob : List Reg) (ret0 : Word)
    (sa : SavedAt) (Saved : MachineState → Word) : Prop :=
  ∀ (s : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word),
    LowerEntry pc0 ab k0 s l tree tr lf cr nds m tab heap →
    ∃ (t : MachineState) (n k : Nat), k ≤ cyc ∧ Steps image s n k t ∧ RegsPreserved clob s t ∧ MemEqOutside fr s t ∧
      MsUPre t l tree tr lf cr nds m tab heap ∧ t.getReg .x1 &&& ~~~1#64 = ret0 ∧
      sa.Holds t (Saved s) ∧ sa.Safe (searchFrame t l heap) callerClob

theorem lowerCall_of3 {image : Image} {pc0 : Word} {ab k0 cyc : Nat} {fr : List (Nat × Nat)} {clob : List Reg} {ret0 : Word}
    {sa : SavedAt} {Saved : MachineState → Word}
    (h : LowerCallSpec3 image pc0 ab k0 cyc fr clob ret0 sa Saved) : LowerCallSpec' image pc0 ab k0 cyc fr clob ret0 := by
  intro s l tree tr lf cr nds m tab heap he
  obtain ⟨t, n, k, hk, hs, hr, hm, hp, hx, _, _⟩ := h s l tree tr lf cr nds m tab heap he
  exact ⟨t, n, k, hk, hs, hr, hm, hp, hx⟩

/-- **The return**, over the entry state `s0`, the call exit `t` and the search exit `u`; the return pc is the saved value. -/
def LowerReturnSpec3 (image : Image) (pc0 : Word) (ab k0 : Nat) (ret0 : Word) (cyc : Nat) (fr : List (Nat × Nat)) (clob : List Reg)
    (sa : SavedAt) (Saved : MachineState → Word) : Prop :=
  ∀ (s0 t u : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word)
    (r : Option ((VT × VT) × BitVec 256)) (cst : ExecCost),
    LowerEntry pc0 ab k0 s0 l tree tr lf cr nds m tab heap →
    MsUPre t l tree tr lf cr nds m tab heap → MsUPost t l tree heap u r cr cst → u.pc = ret0 → sa.Holds u (Saved s0) →
    ∃ (v : MachineState) (n k : Nat), 0 < n ∧ 0 < k ∧ k ≤ cyc ∧ Steps image u n k v ∧
      LowerReturned l cr heap (Saved s0) fr clob u v r

/-- **One layer**, the return through the saved value. -/
theorem lower_layer'' {pc0 : Word} {ab k0 cycC cycR : Nat} {frC frR : List (Nat × Nat)} {clobC clobR : List Reg}
    {ret0 : Word} {sa : SavedAt} {Saved : MachineState → Word}
    (call : LowerCallSpec3 Sign.image pc0 ab k0 cycC frC clobC ret0 sa Saved) (ms : MsUSpec)
    (ret : LowerReturnSpec3 Sign.image pc0 ab k0 ret0 cycR frR clobR sa Saved)
    {s : MachineState} {l tree tr lf cr : Nat} {nds : List Node} {m tab heap : Word}
    (h : LowerEntry pc0 ab k0 s l tree tr lf cr nds m tab heap) :
    ∃ (t : MachineState) (n k : Nat), k ≤ cycC ∧
      SimRun Sign.image s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
        (n + (msCyc l + PC * mTop l + (mTop l + (htShape l).hard)) + cycR)
        (fun v r _ => ∃ (u : MachineState) (c' : ExecCost), MsUPost t l tree heap u r cr c' ∧
          LowerReturned l cr heap (Saved s) frR clobR u v r ∧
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

#print axioms SavedAt.keep
#print axioms lowerCall_of3
#print axioms lower_layer''

end Alias29.Images.FieldTree.Sr
