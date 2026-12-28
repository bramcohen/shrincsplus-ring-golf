import HT3LiveThirdReturnRegs

/-! Statement and proofs; built by the lead before landing.

After the third seek, the third entry and the third return, the stack register is as before the third seek. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.stack_origin {m : Mode} {h : Hash} {s v u w : MachineState} {j : Nat}
    (a : ThirdSeek m h s v) (e : ThirdEntry m h s v u) (b : ThirdReturn m u w j) :
    w.getReg .x2 = s.getReg .x2 :=
  (ThirdReturn.stack_regs e b .x2 (by decide)).trans a.stack

#print axioms ThirdReturn.stack_origin
end Alias29.U2752.HT3.Launch
