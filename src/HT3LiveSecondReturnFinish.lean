import HT3LaunchSecondInsert2752

/-! Statement and proofs; built by the lead before landing.

After the first parent insertion, the slot ends at 0x48f818. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondTable.inserted_finish {t u : MachineState} {base : Word} {a : BitVec 256} (tab : SecondTable t) (out : HT3.Matched.Inserted base t u a 0 1) :
    (TopHash.slot u).toNat = 0x48f818 := by
  rw [out.endEq, tab.slot]
  first | rfl | decide

#print axioms SecondTable.inserted_finish
end Alias29.U2752.HT3.Launch
