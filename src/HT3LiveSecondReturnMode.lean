import HT3LaunchSecondInsert2752

/-! Statement and proofs; built by the lead before landing.

After the first parent insertion following the second pair, the mode register is zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.inserted_mode {m : Mode} {h : Hash} {s v t u : MachineState} {base : Word} {a : BitVec 256} (b : SecondPair m h s v t) (out : HT3.Matched.Inserted base t u a 0 1) :
    u.getReg .x7 = 0 :=
  (out.regs .x7 (by decide)).trans b.mode

#print axioms SecondPair.inserted_mode
end Alias29.U2752.HT3.Launch
