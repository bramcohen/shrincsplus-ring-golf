import HT3LaunchThird2752

/-! Statement and proofs; built by the lead before landing.

After the insertion keep, the zeroing step and a kept step, the tree word is that of the starting state. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem InsertKeep.third_tree {s t u v : MachineState} (b : InsertKeep s t)
    (a : TopSeek.AfterZero (Frames.addr 128) t u) (k : TopSeek.Kept u v) :
    v.getMem 0x2008 = s.getMem 0x2008 := by
  have move : v.getMem 0x2008 = u.getMem 0x2008 := congrFun k.mem _
  exact move.trans ((a.keep _ (by decide)).trans b.tree)

#print axioms InsertKeep.third_tree
end Alias29.U2752.HT3.Launch
