import HT3LaunchFourthStore2752

/-! Statement and proofs; built by the lead before landing.

A tip record moves to any state that agrees with it at the four words of the record. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem TipRecord.move {u w : MachineState} {dest : Word} {a : BitVec 256} (r : TipRecord u dest a)
    (h0 : w.getMem dest = u.getMem dest) (h1 : w.getMem (dest + 8) = u.getMem (dest + 8))
    (h2 : w.getMem (dest + 16) = u.getMem (dest + 16))
    (h3 : w.getMem (dest + 24) = u.getMem (dest + 24)) : TipRecord w dest a := by
  obtain ⟨lo,hi,value,left,right,label,twin⟩ := r
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h0]; exact lo
  · rw [h1]; exact hi
  · rw [h0,h1]; exact value
  · rw [h2]; exact left
  · rw [h2]; exact right
  · rw [h3]; exact label
  · rw [h3]; exact twin

#print axioms TipRecord.move
end Alias29.U2752.HT3.Launch
