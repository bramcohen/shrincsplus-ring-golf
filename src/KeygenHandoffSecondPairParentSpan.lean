import KeygenHandoffSecondPairParent
import TopHashStore

/-! Statement and proofs; built by the lead before landing.

After the keygen handoff, the parent frame of the second pair after the fourth seek spans 64 bytes. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.second_pair_parent_span {sk : SecretKey} {h : Hash} {s v t : MachineState} {k : Nat}
    (a : Handoff0 sk s) (f : FourthSeek .keygen h s v k) (b : SecondPair .keygen h s v t) :
    TopHash.Span (TopHash.parent t) 64 := by
  rw [a.second_pair_parent f b]
  constructor <;> decide +kernel

#print axioms Handoff0.second_pair_parent_span
end Alias29.U2752.KeygenPath
