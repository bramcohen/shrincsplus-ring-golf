import HT3LaunchSecondInsert2752
import TopSeekRows

/-! Statement and proofs; built by the lead before landing.

After the first parent insertion, the start word of the frame is 0x48f7f8. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondTable.inserted_start {t u : MachineState} {base : Word} {a : BitVec 256} (tab : SecondTable t) (out : HT3.Matched.Inserted base t u a 0 1) :
    TopSeek.word u (u.getReg .x4) 0 = 0x48f7f8 := by
  have e : TopSeek.first u (u.getReg .x4) = TopHash.start u := by
    unfold TopSeek.first TopHash.start
    rfl
  rw [← TopSeek.first_eq, e]
  exact out.startEq.trans tab.start

#print axioms SecondTable.inserted_start
end Alias29.U2752.HT3.Launch
