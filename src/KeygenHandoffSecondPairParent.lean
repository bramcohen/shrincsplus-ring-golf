import KeygenHandoffParent257
import HT3LiveFourthParent257Word
import HT3LiveSecondPairParent

/-! Statement and proofs; built by the lead before landing.

After the keygen handoff, the second pair after the fourth seek has the frame 128 address as parent. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.second_pair_parent {sk : SecretKey} {h : Hash} {s v t : MachineState} {k : Nat}
    (a : Handoff0 sk s) (f : FourthSeek .keygen h s v k) (b : SecondPair .keygen h s v t) :
    TopHash.parent t = HT3.Frames.addr 128 :=
  b.parent_of_word (f.parent257_word a.parent257)

#print axioms Handoff0.second_pair_parent
end Alias29.U2752.KeygenPath
