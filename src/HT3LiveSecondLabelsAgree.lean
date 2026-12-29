import HT3LiveSecondInsertedLabel
import HT3LiveSecondPendingLabel

/-! Statement and proofs; built by the lead before landing.

After the first parent insertion following the second pair, the label of the new record equals the pending label of frame 128. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.labels_agree {m : Mode} {h : Hash} {s v t u : MachineState} {base : Word}
    {a : BitVec 256} (b : SecondPair m h s v t) (tab : SecondTable t)
    (out : HT3.Matched.Inserted base t u a 0 1) (pending : Pending128 m h s u) :
    TopSeek.label u 0x48f7f8 = TopSeek.label u 0x48f450 :=
  (b.inserted_label tab out).trans pending.zero_label.symm

#print axioms SecondPair.labels_agree
end Alias29.U2752.HT3.Launch
