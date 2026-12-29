import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

After a kept seek step from the rise state, the frame 64 list start is still 0x321030. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Rise.kept_start {m : Mode} {h : Hash} {s x z p y : MachineState}
    (r : Rise m h s x z p) (kept : TopSeek.Kept p y) :
    TopSeek.word y (Frames.addr 64) 0 = 0x321030 := by
  have read (q : Word) : y.getMem q = p.getMem q := congrFun kept.mem q
  rw [word, read]
  exact r.start

#print axioms Rise.kept_start
end Alias29.U2752.HT3.Launch.Group
