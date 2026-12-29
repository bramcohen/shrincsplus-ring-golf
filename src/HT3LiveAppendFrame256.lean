import HT3LaunchReturn2562752

/-! Statement and proofs; built by the lead before landing.

After the pair append at frame 256, the frame register is the frame 256 address. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem PairAppend.frame256 {m : Mode} {h : Hash} {t v u : MachineState}
    (a : Pair256 m t) (out : PairAppend m h t v u 1 1) : u.getReg .x4 = Frames.addr 256 :=
  (out.inserted.regs .x4 (by decide)).trans a.frame

#print axioms PairAppend.frame256
end Alias29.U2752.HT3.Launch.Group
