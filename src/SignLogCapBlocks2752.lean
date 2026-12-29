import SignLogCapCode2752

/-! See docs/reduction/SignLogCapSearch2752.md. Exact effects of the
blocks of the capped HT2 engine that build and close a record: the
record build, the twin scan, the finish and the full miss. -/
namespace Alias29.U2752.CapEngine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc out dest branch Span word Kept kept)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {im : Image} {base : Word} {s : MachineState}

/-- Word 169: close the new record (END += 32) and return to the parent. -/
theorem finish_run (c : CodeAt im base engine) (pc : s.pc = loc base 169)
    (frame : Span (s.getReg .x4) 64) (mode : s.getReg .x7 = 0) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = loc base 18 ∧
      t.getReg .x16 = s.getReg .x8 + 32 ∧
      (∀ r, r ≠ .x16 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = if a = s.getReg .x4 then
        replaceWord32 (s.getMem (s.getReg .x4)) 1 ((s.getReg .x8 + 32).truncate 32)
        else s.getMem a) := by
  have run := segment c rfl finish (by decide) (by decide) pc (by
    simp only [Result.obligs, finish.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨frame.1, frame.load 4 (by decide) (by decide)⟩)
  refine ⟨_, run, ?_, rfl, ?_, fun a => ?_⟩
  · have b := branch (r := finish.res) (s := s) (base := base) (i := 169) (j := 18) (k := 172)
      (test := s.getReg .x7 == 0) 0xda4 0x100c rfl (by decide) (by decide)
    rw [b, mode]
    rfl
  · intro r hr
    cases r <;> first | rfl | exact absurd rfl hr
  · simp only [out, SymState.toState_getMem, finish.res, memEval_cons, memEval_nil, Addr.eval,
      E.eval, BinOp.eval, StoreKind.merge, BitVec.add_zero]
    rfl

#print axioms finish_run
end Alias29.U2752.CapEngine
