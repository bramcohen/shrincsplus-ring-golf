import Alias29RingRecover
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open FieldTree.Sr
def table (h : Nat) := Pre.RO_MS + 640*h
structure Call (s t : MachineState) (h : Nat) : Prop where
  pcOk : t.pc = Sign.PC_CODE_ms_search
  ret : t.getReg .x1 = pc 240
  tab : t.getReg .x10 = BitVec.ofNat 64 (table h)
  dst : t.getReg .x11 = BitVec.ofNat 64 (heap h)
  save : t.getReg .x23 = BitVec.ofNat 64 (heap h)
  arg : t.getReg .x12 = s.getMem 4320#64
  index : t.getReg .x18 = s.getMem 4368#64 + BitVec.ofNat 64 (2^h)
  sp : t.getReg .x2 = s.getReg .x2 + 18446744073709551536#64
  r25 : t.getReg .x25 = s.getReg .x25
  r26 : t.getReg .x26 = s.getReg .x26
  r27 : t.getReg .x27 = s.getReg .x27

variable {s t : MachineState} {key : BitVec 128} {h : Nat} {o : Origin s key h} {z : Plan.Output} {c : ExecCost}
theorem Reached.enter (e : Reached o t z c) :
    ∃ u, Steps Sign.image t 23 23 u ∧ Call s u h ∧ u.mem = t.mem := by
  obtain ⟨v,a,b,v8,v18,v21,sp,r1,r2,r3,m⟩ := e.leave
  have r := run 224 16 invoke (by decide) v b trivial
  have h0 : v.getMem 4376#64 = BitVec.ofNat 64 h := by
    rw [MachineState.getMem,m]
    exact (e.meta 4376 (by decide) (by decide)).trans o.word
  have p : v.getMem 4320#64 = s.getMem 4320#64 := by
    rw [MachineState.getMem,m];exact e.meta 4320 (by decide) (by decide)
  have hq : h=4 ∨ h=5 ∨ h=6 := by have := o.size;unfold Height at this;omega
  have diff : v.getReg .x8 - (v.getReg .x21 <<< (6:Nat)) = BitVec.ofNat 64 (heap h) := by
    rw [v8,v21]
    rcases hq with rfl|rfl|rfl <;> decide
  refine ⟨_,a.trans r,⟨rfl,rfl,?_,diff,diff,p,?_,sp,r1,r2,r3⟩,m⟩
  · simp only [Result.toState_getReg,invoke.res,RegFile.get,E.eval,BinOp.eval,Addr.eval,memEval]
    rw [h0];rcases hq with rfl|rfl|rfl <;> decide
  · change v.getReg .x18 + v.getReg .x21 = _
    rw [v18,v21]

structure Entered (o : Origin s key h) (u : MachineState) (z : Plan.Output) (c : ExecCost) : Prop where
  call : Call s u h
  heapData : ∀ pos i, tip0 h ≤ i → i < 2*tip0 h →
    NodeAt u (BitVec.ofNat 64 (heap h) + BitVec.ofNat 64 (64*i)) (msLv (ftsCtx pos (tops h z)) h i).1 ∧
    NodeAt u (BitVec.ofNat 64 (heap h) + BitVec.ofNat 64 (64*i+32)) (msLv (ftsCtx pos (tops h z)) h i).2
  reached : ∃ t d, Reached o t z d ∧ u.mem = t.mem
  frame : MemEqOutside (stk s 112::regions) s u
  cost : Cost c 32889433 810365

theorem toCall {u : MachineState} (e : Reached o t z c) (g : Call s u h) (m : u.mem = t.mem) :
    Entered o u z (c.add ⟨23,23,0,0⟩) := by
  refine ⟨g,heapReady o.size ?_,⟨t,c,e,m⟩,?_,?_⟩
  · intro i l
    exact moveHere (e.root.2.2.2.2 _ l) m
  · intro q h
    rw [MachineState.getMem,m];exact e.retain _ h
  · have := e.cost
    unfold Cost at *
    simp only [ExecCost.add,Nat.add_zero]
    omega

open Loop Retry
theorem reachSearch {f n k i x a q P} {y b} (start : Start P q f n k i x a) (g : ∀ u, P u → Pre.Inputs key u)
    (p : Pre.Prepared (st240 a) (Pre.position x) (Pre.first x) s y b) :
    SimRun Sign.image s (program key x) 32889433 (Entered (entryConditions start g p)) := by
  refine SimRun.then_steps_var (M:=23) (execution start g p) ?_
  intro t z c e _
  obtain ⟨u,r,h,m⟩ := e.enter
  exact ⟨_,_,_,le_rfl,r,toCall e h m⟩
#print axioms reachSearch
end Alias29.Images.Ring
