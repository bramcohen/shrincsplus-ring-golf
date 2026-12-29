import HT3LiveSecondInsertedValue
import HT3LiveSecondRecordOfJoined
import HT3LaunchEmptyRead2752

/-! Statement and proofs; built by the lead before landing.

After the first parent insertion following the second pair, the new record is the second record. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.inserted_record {m : Mode} {h : Hash} {s v t u : MachineState} {base : Word}
    {a : BitVec 256} (b : SecondPair m h s v t) (tab : SecondTable t)
    (out : Matched.Inserted base t u a 0 1) : SecondRecord u a :=
  (read_empty out tab.slot b.left b.right tab.ready.nodeFrame.lo).record.second
    (b.inserted_value tab out)

#print axioms SecondPair.inserted_record
end Alias29.U2752.HT3.Launch
