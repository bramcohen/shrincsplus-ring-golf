import HT3LaunchThirdStore2752

/-! Statement and proofs; built by the lead before landing.

A third record moves to any state that agrees with it at the four words of the record. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem ThirdRecord.move {u w : MachineState} {a : BitVec 256} (r : ThirdRecord u a)
    (h0 : w.getMem 0x4bbe20 = u.getMem 0x4bbe20) (h1 : w.getMem 0x4bbe28 = u.getMem 0x4bbe28)
    (h2 : w.getMem 0x4bbe30 = u.getMem 0x4bbe30)
    (h3 : w.getMem 0x4bbe38 = u.getMem 0x4bbe38) : ThirdRecord w a := by
  obtain ⟨value,left,right,label,twin⟩ := r
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [h0,h1]; exact value
  · rw [h2]; exact left
  · rw [h2]; exact right
  · rw [h3]; exact label
  · rw [h3]; exact twin

#print axioms ThirdRecord.move
end Alias29.U2752.HT3.Launch
