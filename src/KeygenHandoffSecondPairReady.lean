import KeygenHandoffSecondPairPorts
import HT3LiveSecondPairNonroot
import HT3LiveSecondPairReady

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the second pair state is ready for the pair table. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.second_pair_ready {sk : SecretKey} {h : Hash} {s v t : MachineState} {k : Nat}
    (a : Handoff0 sk s) (f : FourthSeek .keygen h s v k) (b : SecondPair .keygen h s v t) :
    TopHash.PairReady t :=
  b.ready_of_ports (a.second_pair_ports f b) (SecondPair.nonroot f b)

#print axioms Handoff0.second_pair_ready
end Alias29.U2752.KeygenPath
