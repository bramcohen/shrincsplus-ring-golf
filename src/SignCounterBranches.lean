import SignCounterSteps

/-! Exact paths through a signing counter tail. A retry that takes the
last slot rejects before the index instruction, even on the final scan.
The rejection count includes the last ECALL. -/

namespace Alias29.U2752.SignLoop.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (execute_halt)
set_option autoImplicit false

structure HaltOne (im : Image) (s : MachineState) : Prop where
  call : fetch im s = some (.base .ECALL)
  mode : s.getReg .x5 = 1#64
  code : s.getReg .x10 = 1#64

structure Reject (im : Image) (pc : Word) : Prop where
  mode : At im pc (.ADDI .x5 .x0 1)
  code : At im (pc+4) (.ADDI .x10 .x0 1)
  call : At im (pc+8) .ECALL

/-- A skip starts at the index increment. A retry first tests the
remaining slot. The fuel fallthrough jumps to the same rejecting exit. -/
structure Code (im : Image) (pc back dest : Word) (tmp : Reg) (slots : Nat)
    (retry : Bool) : Prop where
  slot : retry = true → Slot im pc dest tmp slots
  index : Index im (if retry then pc+12 else pc) back
  jump : let here := (if retry then pc+12 else pc) + 8
         ∃ off, At im here (.JAL .x0 off) ∧ here+signExtend21 off = dest
  reject : Reject im dest

variable {im : Image} {pc back dest : Word} {s t : MachineState} {n k slots : Nat}
  {tmp : Reg} {retry : Bool}

theorem Reject.run (code : Reject im pc) (here : s.pc = pc) :
    ∃ t, Steps im s 2 2 t ∧ HaltOne im t := by
  let v := execInstrBr s (.ADDI .x5 .x0 1)
  let t := execInstrBr v (.ADDI .x10 .x0 1)
  have vpc : v.pc = pc+4 := congrArg (· + 4) here
  have tpc : t.pc = pc+8 := by change v.pc+4 = _; rw [vpc, BitVec.add_assoc]; rfl
  exact ⟨t, .step (code.mode.fetch_at here) rfl (.step (code.code.fetch_at vpc) rfl (.refl _)),
    code.call.fetch_at tpc, rfl, rfl⟩

theorem Code.fallthrough (code : Code im pc back dest tmp slots retry)
    (here : s.pc = (if retry then pc+12 else pc) + 8) :
    ∃ t, Steps im s 3 3 t ∧ HaltOne im t := by
  obtain ⟨off, op, dst⟩ := code.jump
  let v := execInstrBr s (.JAL .x0 off)
  have vpc : v.pc = dest := by change s.pc + signExtend21 off = _; rw [here, dst]
  obtain ⟨t, steps, halt⟩ := code.reject.run vpc
  exact ⟨t, .step (op.fetch_at here) rfl steps, halt⟩

/-- The return frame covers every register except the index, and
on a retry the rejection count and the threshold scratch register. -/
structure Return (s t : MachineState) (back : Word) (tmp : Reg) (slots n k : Nat)
    (retry : Bool) : Prop where
  pc : t.pc = back
  mem : t.mem = s.mem
  keep : ∀ r, r ≠ .x18 → (retry = true → r ≠ .x20 ∧ r ≠ tmp) → t.getReg r = s.getReg r
  advance : regs.advance s t retry
  left : regs.left slots n (if retry then k else k+1) t
  index : (t.getReg .x18).toNat = (s.getReg .x18).toNat + 1
  used : (t.getReg .x20).toNat = (s.getReg .x20).toNat + (if retry then 1 else 0)

abbrev empty (retry : Bool) (n k : Nat) := n = 0 ∨ (retry = true ∧ k = 0)

/-- Ordinary instructions before a return or the rejecting ECALL. -/
def steps (retry : Bool) (n k : Nat) :=
  if retry then if k = 0 then 5 else if n = 0 then 8 else 5
  else if n = 0 then 5 else 2

def cycles (retry : Bool) (n k : Nat) :=
  steps retry n k + if empty retry n k then 1 else 0

theorem Code.run (code : Code im pc back dest tmp slots retry)
    (here : s.pc = pc) (fits : slots < 2^64) (live : regs.left slots (n+1) (k+1) s) :
    ∃ t, Steps im s (steps retry n k) (steps retry n k) t ∧
      if empty retry n k then HaltOne im t else Return s t back tmp slots n k retry := by
  cases retry with
  | false =>
    obtain ⟨u, run, next⟩ := code.index.run here (n := n) live.1
    by_cases last : n = 0
    · obtain ⟨v, stop, halt⟩ := code.fallthrough
        (s := u) (by rw [next.target, if_pos last, here]; rfl)
      exact ⟨v, by simpa [steps, last] using run.trans stop, by simp [empty, last, halt]⟩
    · have advance : regs.advance s u false :=
        ⟨next.index, next.keep _ (by decide), next.keep _ (by decide)⟩
      refine ⟨u, by simpa [steps, last] using run, ?_⟩
      rw [if_neg (by simp [empty, last])]
      exact ⟨next.target.trans (if_neg last), next.mem, fun r hr _ => next.keep r hr,
        advance, Registers.decrease fits live advance, next.exactIndex,
        congrArg BitVec.toNat (next.keep _ (by decide : Reg.x20 ≠ .x18))⟩
  | true =>
    have slot := code.slot rfl
    obtain ⟨v, run, count⟩ := slot.run here fits (k := k) live.2
    by_cases out : k = 0
    · obtain ⟨t, stop, halt⟩ := code.reject.run (count.target.trans (if_pos out))
      exact ⟨t, by simpa [steps, out] using run.trans stop, by simp [empty, out, halt]⟩
    have loc : v.pc = pc+12 := by rw [count.target, if_neg out, here]
    have a := count.keep .x18 (by decide) slot.fresh.2.1.symm
    have b := count.keep .x19 (by decide) slot.fresh.2.2.1.symm
    obtain ⟨u, more, next⟩ := code.index.run loc (n := n) (by rw [a,b]; exact live.1)
    by_cases last : n = 0
    · obtain ⟨t, stop, halt⟩ := code.fallthrough
        (s := u) (by rw [next.target, if_pos last, loc]; rfl)
      exact ⟨t, by simpa [steps, out, last] using (run.trans more).trans stop,
        by simp [empty, last, halt]⟩
    · have used := next.keep .x20 (by decide)
      have advance : regs.advance s u true :=
        ⟨next.index.trans (congrArg (· + 1) a), (next.keep .x19 (by decide)).trans b,
          used.trans count.used⟩
      refine ⟨u, by simpa [steps, out, last] using run.trans more, ?_⟩
      rw [if_neg (by simp [empty, last, out])]
      exact ⟨next.target.trans (if_neg last), next.mem.trans count.mem,
        fun r hr hx => (next.keep r hr).trans (count.keep r (hx rfl).1 (hx rfl).2),
        advance, Registers.decrease fits live advance, by rw [next.exactIndex, a],
        (congrArg BitVec.toNat used).trans count.exactUsed⟩

/-- A rejecting branch includes the terminal instruction in the exact
cycle count. Extra instruction fuel has no effect. -/
theorem Code.rejects (code : Code im pc back dest tmp slots retry)
    (here : s.pc = pc) (fits : slots < 2^64) (live : regs.left slots (n+1) (k+1) s)
    (last : empty retry n k) (h : Hash) (fuel : Nat) :
    let e := evalWithAnswerFn h (execute im (fuel + cycles retry n k) s)
    e.exit = .failure ∧ e.compressions = 0 ∧ e.cycles = cycles retry n k := by
  obtain ⟨t, run, endAt⟩ := code.run here fits live
  rw [if_pos last] at endAt
  unfold cycles
  rw [if_pos last, Nat.add_comm _ 1, ← Nat.add_assoc, run.execute,
    execute_halt _ endAt.call endAt.mode, evalWithAnswerFn_map, evalWithAnswerFn_pure]
  simp [Execution.charge, endAt.code, Nat.add_comm]

#print axioms Code.run
#print axioms Code.rejects
end Alias29.U2752.SignLoop.Counter
