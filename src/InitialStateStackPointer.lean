import ShrincsGolf.Programs

/-! UNTESTED. The stack pointer of the initial state is `dataBase`, for every program and input:
`setReg` is the outermost step of `initialState`, so no fold over the input writes is involved.
(Registers survive `writeBytesAsWords` by the model's own `getReg_writeBytesAsWords`.) -/

namespace ShrincsGolf
open RiscvZkvm.Rv64

theorem initialState_getReg_sp (submission : Submission) (program : Program)
    (input : Input submission.sizes program) :
    (initialState submission program input).getReg .x2 =
      BitVec.ofNat 64 (Riscv.dataBase (submission.image program)) := by
  unfold initialState
  exact MachineState.getReg_setReg_eq (by intro h; cases h)

#print axioms initialState_getReg_sp
end ShrincsGolf
