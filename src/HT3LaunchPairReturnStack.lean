import HT3LaunchRefill1282752

/-! Statement and proofs; built by the lead before landing.

After the 256 return and the 128 pair comparison, the stack pointer is where the 256 return began. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s t v u w : MachineState}

theorem Pair128.stack (r : Return256 m h s t v u) (p : Pair128 m s u w) :
    w.getReg .x2 = t.getReg .x2 :=
  (p.compared.regs .x2 (by decide)).trans (r.append.inserted.regs .x2 (by decide))

#print axioms Pair128.stack
end Alias29.U2752.HT3.Launch.Group
