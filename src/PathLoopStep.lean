import PathLoopRead

/-! §3.4. One iteration including HASH, return, count decrement
and back edge. The zero count refers to the exit PC. No extra test
is required after the last merge. -/

namespace Alias29.U2752.PathLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open PathMerge
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

abbrev Answer := BitVec 256
def result (a : Answer) : Node := (parent a).setWidth 129
def target (pc : Word) (n : Nat) := if n = 0 then pc + 96 else pc

structure Position (pc ptr : Word) (j n : Nat) (x : Node) (s : MachineState) : Prop where
  here : s.pc = target pc n
  data : s.getReg .x18 = ptr
  index : s.getReg .x19 = BitVec.ofNat 64 j
  count : s.getReg .x20 = BitVec.ofNat 64 n
  node : Current s x

variable {s u v : MachineState} {pc ptr : Word} {r : Row} {j n : Nat} {x : Node}
  {im : Image} {a : Answer}

theorem current (out : Output u a v) : Current v (result a) := by
  have eq : result a = (v.getReg .x11 ++ v.getReg .x10).setWidth 129 := by
    rw [result, out.node]
  rw [Current, eq]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append, if_pos (by omega)]
    simp [hi, show i < 129 by omega]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
      if_neg (by omega)]
    simp [hi, show 64+i < 129 by omega]
  · rw [out.hi, high, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_of_ge _ 128 (by decide)]
    rfl

def decrement (v : MachineState) := execInstrBr v (.ADDI .x20 .x20 4095)

/-- Return to this same loop if the path still has another row. -/
theorem finish (hc : Layout im pc) (hp : u.pc = pc + 84)
    (next : Advanced s u ptr j n) (out : Output u a v) (small : n+1 < 2^64) :
    ∃ t, Steps im v 2 2 t ∧ Kept s t ∧
      Position pc (ptr+40) (j/2) n (result a) t := by
  let w := decrement v
  have vpc : v.pc = pc + 88 := by rw [out.pc, hp, BitVec.add_assoc]; rfl
  have wpc : w.pc = pc + 92 := by
    change v.pc + 4 = _
    rw [vpc, BitVec.add_assoc]
    rfl
  have count : w.getReg .x20 = BitVec.ofNat 64 n := by
    change v.getReg .x20 + 0xffffffffffffffff#64 = _
    rw [out.regs _ (by decide), next.count, bv_add_neg_one small]
  have dec : fetch im v = some (.base (.ADDI .x20 .x20 4095)) :=
    CodeAt.fetch_at hc.loop 22 0xfffa0a13 rfl _ vpc
  have branch : fetch im w = some (.base (.BNE .x20 .x0 8100)) :=
    CodeAt.fetch_at hc.loop 23 0xfa0a12e3 rfl _ wpc
  have take : (w.getReg .x20 != w.getReg .x0) = true ↔ n ≠ 0 := by
    rw [count, show w.getReg .x0 = 0#64 by rfl, bne_iff_ne, Ne, ← BitVec.toNat_inj,
      bv_ofNat_toNat_of_lt (by omega)]
    rfl
  have step : ordinaryStep w (.base (.BNE .x20 .x0 8100)) =
      some (w.setPC (target pc n)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, take,
      target, wpc, BitVec.add_assoc]
    by_cases hn : n = 0
    · rw [if_neg (by simp [hn]), if_pos hn]
      rfl
    · rw [if_pos hn, if_neg hn, show (92:Word) + signExtend13 8100 = 0#64 from rfl,
        BitVec.add_zero]
  refine ⟨_, .step dec rfl (.step branch step (.refl _)), ⟨?_, ?_⟩,
    ⟨rfl, ?_, ?_, count, ⟨(current out).1,(current out).2.1,(current out).2.2⟩⟩⟩
  · intro i hi
    have sub : ∀ z, z ∈ clobber → z ∈ scratch := by intro z; cases z <;> decide
    have keep : i ∉ clobber := fun h => hi (sub i h)
    have ne : Reg.x20 ≠ i := by rintro rfl; exact hi (by decide)
    rw [MachineState.getReg_setPC]
    change (v.setReg .x20 (v.getReg .x20 + signExtend12 4095)).getReg i = _
    rw [MachineState.getReg_setReg_ne _ _ _ _ ne, out.regs i keep, next.regs i hi]
  · exact fun p hp => (out.mem p hp).trans (next.mem p hp)
  · exact (out.regs _ (by decide)).trans next.ptr
  · exact (out.regs _ (by decide)).trans next.index

/-- 12 ordinary steps for setup, 30 steps including the merge call
and return, 2 for loop control. An exchange adds exactly 9 steps.
The three extra ordinary cycles come from REMU in the merge. -/
theorem Input.step (h : Input pc ptr j n r x s) (hc : Layout im pc) (small : n+1 < 2^64) :
    SimRun im s (hQuery (r.pair j x).query) (44 + extra j)
      (fun t a c => Kept s t ∧ Position pc (ptr+40) (j/2) n (result a) t ∧
        c = ⟨44 + extra j, 176 + extra j, 1, 1⟩) := by
  obtain ⟨u, pre, hp, next, site⟩ := h.prepare hc
  have call := SimRun.steps_then pre site.sim
  rw [show 44 + extra j = 12 + extra j + 30 + 2 by omega]
  refine SimRun.then_steps_var (M := 2) call ?_
  rintro v a _ ⟨_, ⟨out, rfl⟩, _, rfl⟩ _
  obtain ⟨t,run,f,p⟩ := finish hc hp next out small
  refine ⟨2,2,t,le_rfl,run,f,p,?_⟩
  simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, ExecCost.mk.injEq, true_and, and_true]
  omega

#print axioms current
#print axioms finish
#print axioms Input.step
end Alias29.U2752.PathLoop
