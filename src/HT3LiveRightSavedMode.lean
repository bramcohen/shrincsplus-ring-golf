import HT3LaunchRightStore2752

/-! Statement and proofs; built by the lead before landing.

After a saved hash entry that follows a right tip whose source has register 7 equal to zero, register 7 is
still zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightTip.saved_mode {m : Mode} {s t u : MachineState} {a : BitVec 256}
    (r : RightTip m s t) (saved : TopHash.Saved t u a 0 0 1) (zero : s.getReg .x7 = 0) :
    u.getReg .x7 = 0 := by
  obtain ⟨w,parsed,_,entry⟩ := saved
  exact (entry.kept _ (by decide)).trans ((parsed.regs _ (by decide)).trans
    ((r.kept.regs _ (by decide)).trans zero))

#print axioms RightTip.saved_mode
end Alias29.U2752.HT3.Launch
